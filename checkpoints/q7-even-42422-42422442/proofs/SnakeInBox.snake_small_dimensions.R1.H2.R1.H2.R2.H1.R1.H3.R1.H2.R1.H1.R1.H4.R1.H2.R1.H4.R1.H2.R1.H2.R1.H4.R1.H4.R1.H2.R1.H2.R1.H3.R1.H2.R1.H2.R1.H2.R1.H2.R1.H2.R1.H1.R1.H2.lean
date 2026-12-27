import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711497837576208) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 138001863180296) (lf 131403519221927) (lf 131403519221927)) (node (lf 2056415) (lf 127557308317704) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 140751448621126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476787339) (lf 138546787581968) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 16845766678) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 936838891976294414) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 10256777044238822162438) (lf 9371909846634584522782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5839069255) (lf 17181925552) (lf 5839069255) (lf 5839069255)) (node (lf 1049465172316979368) (lf 134152230699030) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 138546787147792)) (node (node (lf 57727112241189) (lf 1008901982096457774) (lf 57727112241189) (lf 57727112241189)) (node (lf 60478106157070) (lf 1108015261108060268) (lf 60478106157070) (lf 60478106157070)) (node (lf 68727329415221) (lf 1044949473900167206) (lf 68727329415221) (lf 68727329415221)) (lf 98966986227764))) (node (node (node (lf 1597579) (lf 94566053412880) (lf 1597579) (lf 1597579)) (node (lf 11879694504) (lf 85221546557452) (lf 11879694504) (lf 11879694504)) (node (lf 1024093) (lf 140753863868424) (lf 1024093) (lf 1024093)) (node (lf 9445881521099733975230) (lf 1108013065641574504) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 112711552835717) (lf 7895981169550786134046) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091061) (lf 882795697320525860) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1098992667818098702) (lf 7315693637) (lf 7315693637)) (lf 3342691)) (node (node (lf 1335331) (lf 7822320299542938452008) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 140754334285892) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824868412175078228012) (lf 1108019656671526934) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 954852741804097566)) (node (node (lf 1400875) (lf 8265060179407863906358) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 114358604627976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 1107993272284790852) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954875276826345539))) (node (node (node (lf 13221601413) (lf 963869282075574288) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 85221680775182) (lf 64324987297813) (lf 64324987297813)) (node (lf 778271) (lf 1044931879969292300) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 9076861061328427384936) (lf 3326211) (lf 3326211))) (node (node (lf 96217938911371) (lf 8264952079822667284510) (lf 96217938911371) (lf 96217938911371)) (node (lf 17114325175) (lf 114360350629926) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 17181310996) (lf 7449944167) (lf 7449944167)) (lf 89620801110032)) (node (node (lf 99517413531813) (lf 9298167911833444024360) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 138004280246376) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 1107982276363206692) (lf 7449960495) (lf 7449960495)) (lf 918841537642201128)) (node (node (lf 59376648142884) (lf 9371954905720602493000) (lf 59376648142884) (lf 59376648142884)) (node (lf 65426915254343) (lf 114360215437320) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 127555160834136) (lf 140204310323383) (lf 140204310323383)) (lf 1008922871206674467))) (node (node (node (lf 22541129293831) (lf 954875276826345488) (lf 22541129293831) (lf 22541129293831)) (node (lf 16577388723) (lf 16845766676) (lf 16577388723) (lf 16577388723)) (node (lf 15101305041) (lf 1153049057351761932) (lf 15101305041) (lf 15101305041)) (lf 3293463)) (node (node (lf 14161436819) (lf 9298059819944828796958) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115941660810297348) (lf 13960085659) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 891803990382395414) (lf 16040911015) (lf 16040911015)) (lf 112155286855696)) (node (node (lf 88859811084653856798556166) (lf 7896161321232462676012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 135250333057112) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 1107975676206186532) (lf 7449976937) (lf 7449976937)) (lf 1008913530458210348)) (node (node (lf 8707655931444491223180) (lf 1008923972329013334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691792317210438565960) (lf 129754184122376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528238960728) (lf 1153030369411907652) (lf 66528238960728) (lf 66528238960728)) (lf 1144037459110920227)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954855485616750608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 10402594824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728667) (lf 135253889826824) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 1153049061244076102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1140957195) (lf 6641584558137745408030) (lf 1140957195) (lf 1140957195)) (node (lf 1564851) (lf 127553751547926) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 114361021612046) (lf 1925315) (lf 1925315)) (lf 3211591)) (node (node (lf 163852) (lf 1134993975838441502) (lf 163852) (lf 163852)) (node (lf 127007083520135) (lf 107762542116932) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 114362497417238) (lf 16040960235) (lf 16040960235)) (lf 139646432993296)) (node (node (lf 57177356419080) (lf 8265042163909842763828) (lf 57177356419080) (lf 57177356419080)) (node (lf 123159329734856) (lf 140754334613612) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 8707908129171172032550) (lf 66528305913909) (lf 66528305913909)) (lf 1008906378532118582))) (node (node (node (lf 1089541) (lf 819750793317302288) (lf 1089541) (lf 1089541)) (node (lf 7717953587) (lf 96767426265100) (lf 7717953587) (lf 7717953587)) (node (lf 14832804045) (lf 114358604693516) (lf 14832804045) (lf 14832804045)) (node (lf 141304291885280) (lf 140753461969006) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 112161729912970) (lf 7379481342685233922078) (lf 112161729912970) (lf 112161729912970)) (node (lf 516151) (lf 138002669273124) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 140747018534926) (lf 6778560549) (lf 6778560549)) (lf 3342697)) (node (node (lf 417827) (lf 9298059825442386935848) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 138001997561926) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 936839992964333604) (lf 139104127590605) (lf 139104127590605)) (lf 1008893184392585246)) (node (node (lf 7181033515) (lf 9371954895824997842998) (lf 7181033515) (lf 7181033515)) (node (lf 64327403610133) (lf 11811323912) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1062958375522631750) (lf 2023543) (lf 2023543)) (lf 1008918477656555596))) (node (node (node (lf 1006706695) (lf 1144013269854748688) (lf 1006706695) (lf 1006706695)) (node (lf 63775231475732) (lf 114359612325902) (lf 63775231475732) (lf 63775231475732)) (node (lf 15101321375) (lf 140749300662284) (lf 15101321375) (lf 15101321375)) (node (lf 3260681) (lf 9076897092324469669996) (lf 3260681) (lf 3260681))) (node (node (lf 95667109314694) (lf 7379517371482252951582) (lf 95667109314694) (lf 95667109314694)) (node (lf 1144019320927797406) (lf 1130531060959739942) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7986864231) (lf 140753058463764) (lf 7986864231) (lf 7986864231)) (lf 107213658325008)) (node (node (lf 125906229502117) (lf 8264925065921484406828) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772246155) (lf 138004682899566) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 891802892078989348) (lf 8523735087) (lf 8523735087)) (lf 1134999476013858856)) (node (node (lf 130304007577771) (lf 8265105227498765598796) (lf 130304007577771) (lf 130304007577771)) (node (lf 65426780905495) (lf 140748494503944) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365750) (lf 1062977067220303976) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 116559172272212))) (node (node (node (lf 40134926016521) (lf 1144026463994478608) (lf 40134926016521) (lf 40134926016521)) (node (lf 135801968418983) (lf 10402594836) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 738668406630432782) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 3556941829) (lf 8265060166213724373022) (lf 3556941829) (lf 3556941829)) (node (lf 112713432342661) (lf 127555161251944) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 1062940778772611094) (lf 1908841) (lf 1908841)) (lf 116561319460880)) (node (node (lf 96218610196615) (lf 9298167914032467279916) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793800333) (lf 1062977063663534184) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 1153049058962374692) (lf 1990771) (lf 1990771)) (lf 918829992434565166)) (node (node (lf 1433647) (lf 1144037459111116896) (lf 1433647) (lf 1433647)) (node (lf 778333) (lf 17181310984) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 1107999870696734788) (lf 2072827) (lf 2072827)) (lf 138549404860536)))) (node (node (node (node (lf 1335429) (lf 1144006672784883728) (lf 1335429) (lf 1335429)) (node (lf 8781442908838841073806) (lf 138004547862536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810525) (lf 17180590088) (lf 1810525) (lf 1810525)) (node (lf 572024230805094462) (lf 1153056757825585222) (lf 572024230805094462) (lf 572024230805094462))) (node (node (lf 1140957189) (lf 7895963155152276619294) (lf 1140957189) (lf 1140957189)) (node (lf 1466539) (lf 134150821412886) (lf 1466539) (lf 1466539)) (node (lf 1597603) (lf 1071953477867782158) (lf 1597603) (lf 1597603)) (lf 3178841)) (node (node (lf 34636696838159) (lf 8264916056523206393896) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035937878814244998) (lf 1130533261996294212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 135253889826838) (lf 16040943787) (lf 16040943787)) (lf 783713201077731358)) (node (node (lf 11879653543) (lf 9298113875234985246772) (lf 11879653543) (lf 11879653543)) (node (lf 123159329734856) (lf 1130538762373087342) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1153056755678101542) (lf 139104664576213) (lf 139104664576213)) (lf 954873085252239432))) (node (node (node (lf 4630585349) (lf 963865983540641808) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 114359612309516) (lf 16308936883) (lf 16308936883)) (node (lf 6510338135) (lf 114358604709900) (lf 6510338135) (lf 6510338135)) (node (lf 17249042656) (lf 1071984262045827160) (lf 17249042656) (lf 17249042656))) (node (node (lf 25840603766799) (lf 8264925058224903012382) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228309039) (lf 1107975678689460260) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 91262015422484) (lf 15638241445) (lf 15638241445)) (lf 3277173)) (node (node (lf 1466531) (lf 9298077839840896450600) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 1130534361642156102) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 882802294994272292) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1134993975838007326)) (node (node (lf 15772000427) (lf 8265096218100487585864) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 90162369576968) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511223) (lf 140750777352262) (lf 69827109511223) (lf 69827109511223)) (lf 112158239719491))) (node (node (node (lf 1543626759) (lf 100063611633680) (lf 1543626759) (lf 1543626759)) (node (lf 16443220149) (lf 1130534357884059662) (lf 16443220149) (lf 16443220149)) (node (lf 1843297) (lf 1044949472155336716) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 9346855575561) (lf 819742001653530654) (lf 9346855575561) (lf 9346855575561)) (node (lf 680003) (lf 1130537658029604902) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 891802890870751254) (lf 7986798631) (lf 7986798631)) (lf 95662008287248)) (node (node (lf 8412490009117514285188) (lf 8264961094718503436332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 17181573275) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 1044949473765949476) (lf 140203773485231) (lf 140203773485231)) (lf 918828892922937388)) (node (node (lf 130304007577765) (lf 9371954907919625748556) (lf 130304007577765) (lf 130304007577765)) (node (lf 122060220809414) (lf 1062940778772611080) (lf 122060220809414) (lf 122060220809414)) (node (lf 9372058511608756486326) (lf 140753327489132) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1144031961552699427))) (node (node (node (lf 9740205152082650513412) (lf 1135023662652096528) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499317) (lf 138004682096660) (lf 1499317) (lf 1499317)) (node (lf 843811) (lf 891790796242731022) (lf 843811) (lf 843811)) (lf 3211559)) (node (node (lf 47830836371475) (lf 7896161313535881281566) (lf 47830836371475) (lf 47830836371475)) (node (lf 117111747289221) (lf 130853696135278) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032745) (lf 140748628738070) (lf 8121032745) (lf 8121032745)) (lf 123156241842192)) (node (node (lf 100617059360903) (lf 8264952088618760306734) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707800064226900869260) (lf 1099005862830047336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 114361021808678) (lf 16443662515) (lf 16443662515)) (lf 1008913530592428078)) (node (node (lf 495430047025676326) (lf 85221680726024) (lf 495430047025676326) (lf 495430047025676326)) (node (lf 549490837760393290) (lf 1044942872669356040) (lf 549490837760393290) (lf 549490837760393290)) (node (lf 2072701) (lf 140750642413636) (lf 2072701) (lf 2072701)) (lf 783713199668314128)))) (node (node (node (node (lf 1335431) (lf 918828887084204048) (lf 1335431) (lf 1335431)) (node (lf 97318524526761) (lf 138005219033096) (lf 97318524526761) (lf 97318524526761)) (node (lf 8389369941) (lf 1099008059235991560) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953151) (lf 135253889826904) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5167489029) (lf 9371702681051725103134) (lf 5167489029) (lf 5167489029)) (node (lf 2056363) (lf 17181925398) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 936857583674245134) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 14966579343) (lf 8264952085320225423400) (lf 14966579343) (lf 14966579343)) (node (lf 48933166964805) (lf 1130537660042870852) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 17180590102) (lf 7315742765) (lf 7315742765)) (lf 900827138461597726)) (node (node (lf 128104984289445) (lf 9371954894725486215220) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916691) (lf 140754334679156) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 1044942877501489220) (lf 139104664461493) (lf 139104664461493)) (lf 1008916280780783688))) (node (node (node (lf 2483200005) (lf 1144009971319816208) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 1044920335097200652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778327) (lf 882802293383659532) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1108019656671527000) (lf 3219847) (lf 3219847))) (node (node (lf 25840603750407) (lf 7379508364282998194206) (lf 25840603750407) (lf 25840603750407)) (node (lf 8523341871) (lf 138000521805862) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 114360215437332) (lf 16443547845) (lf 16443547845)) (lf 3342711)) (node (node (lf 55528894341157) (lf 9298113868637915480104) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792580) (lf 140754334302278) (lf 114362699792580) (lf 114362699792580)) (node (lf 9298226494919463764140) (lf 1044931881579905060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 774711505823563816)) (node (node (lf 1417261) (lf 963880279473832008) (lf 1417261) (lf 1417261)) (node (lf 134154714497220) (lf 127550328324104) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204310421719) (lf 130855843790958) (lf 140204310421719) (lf 140204310421719)) (lf 1144026463994478659))) (node (node (node (lf 4765048839) (lf 1008916274136809488) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 10402054164) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510313560) (lf 140751448145932) (lf 6510313560) (lf 6510313560)) (lf 3277077)) (node (node (lf 1140949000) (lf 7822320294045380313118) (lf 1140949000) (lf 1140949000)) (node (lf 1728707) (lf 107763951951940) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1107975676205760534) (lf 15638257863) (lf 15638257863)) (lf 109962102112272)) (node (node (lf 30239724216359) (lf 7822338316140471222316) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 130852286480472) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 1107999868549251108) (lf 131407344877742) (lf 131407344877742)) (lf 963864889196724268)) (node (node (lf 103915460010125) (lf 9298167936022699835476) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 108863462883336) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 140753998577782) (lf 66528306077785) (lf 66528306077785)) (lf 1135030259721961507))) (node (node (node (lf 1006739467) (lf 1144031961552699408) (lf 1006739467) (lf 1006739467)) (node (lf 516139) (lf 90170355646486) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 1071934784021905422) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 47832447049751) (lf 9371900839435329765406) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412634141899923931268) (lf 135251742646390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474212521) (lf 11811880982) (lf 128108474212521) (lf 128108474212521)) (lf 8053612560)) (node (node (lf 8486322021408760414342) (lf 9371846805035894243374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449698375) (lf 140753058881640) (lf 7449698375) (lf 7449698375)) (node (lf 9224480056519836713138) (lf 1098975077242667046) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 963869287243235380)) (node (node (lf 97318524510375) (lf 91269867290632) (lf 97318524510375) (lf 97318524510375)) (node (lf 2056413) (lf 108857557303304) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 114362497564742) (lf 141304224719085) (lf 141304224719085)) (lf 963857187447488528))))) (node (node (node (node (node (lf 155653) (lf 783718697226534928) (lf 155653) (lf 155653)) (node (lf 105015240155279) (lf 138001997414408) (lf 105015240155279) (lf 105015240155279)) (node (lf 1826971) (lf 129756331606024) (lf 1826971) (lf 1826971)) (node (lf 141304224522429) (lf 1044943972181147718) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13624270987) (lf 139646433427472) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 107762541953046) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 792724803412082702) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 1302683) (lf 1008893186003435550) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 1130512371275055172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 135251742343190) (lf 128108541313192) (lf 128108541313192)) (lf 138551552344080)) (node (node (lf 57727112241161) (lf 9298167915131978907694) (lf 57727112241161) (lf 57727112241161)) (node (lf 60479448367118) (lf 1108015258960576620) (lf 60479448367118) (lf 60479448367118)) (node (lf 68727597867093) (lf 1044926379995103270) (lf 68727597867093) (lf 68727597867093)) (lf 1135006073083625524))) (node (node (node (lf 1335443) (lf 1135001672419213328) (lf 1335443) (lf 1335443)) (node (lf 11879678120) (lf 137998104690700) (lf 11879678120) (lf 11879678120)) (node (lf 15101305045) (lf 140753998102536) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 140753059315816) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 94567463469188) (lf 774706005379743774) (lf 94567463469188) (lf 94567463469188)) (node (lf 16980091053) (lf 891802896575283236) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 1107999867072856078) (lf 7315693605) (lf 7315693605)) (lf 3178857)) (node (node (lf 303139) (lf 7896107275837910876200) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 114362498113606) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 140753863868438) (lf 139104127639757) (lf 139104127639757)) (lf 954849988058832926)) (node (node (lf 3154485291) (lf 8265096208204882935862) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 140746883694600) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 140750643134532) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 954875284275494988))) (node (node (node (lf 13221798021) (lf 1008905279020367888) (lf 13221798021) (lf 13221798021)) (node (lf 29140413874196) (lf 738675560569667598) (lf 29140413874196) (lf 29140413874196)) (node (lf 8523603999) (lf 1062946278478807052) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 1153055660595642472) (lf 3350935) (lf 3350935))) (node (node (lf 96217938911367) (lf 810734802398773278) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819226783) (lf 138002669289510) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 135253889826836) (lf 7986815079) (lf 7986815079)) (lf 86865915133968)) (node (node (lf 95119098552453) (lf 9371954888128416448552) (lf 95119098552453) (lf 95119098552453)) (node (lf 630859) (lf 129756331991148) (lf 630859) (lf 630859)) (node (lf 909415) (lf 140749300858916) (lf 909415) (lf 909415)) (lf 1008898686447255592)) (node (node (lf 59376648142860) (lf 9372081006510169096264) (lf 59376648142860) (lf 59376648142860)) (node (lf 48934106488855) (lf 90165859352584) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 130853695766616) (lf 140204310192311) (lf 140204310192311)) (lf 1008922875703066708))) (node (node (node (lf 40133315338247) (lf 1008918473160097808) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819292327) (lf 107762541953044) (lf 12819292327) (lf 12819292327)) (node (lf 17248821469) (lf 9076861010750892507148) (lf 17248821469) (lf 17248821469)) (lf 3326231)) (node (node (lf 115460667555987) (lf 9371846796239801221150) (lf 115460667555987) (lf 115460667555987)) (node (lf 97926681115943859833552900) (lf 16846028976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 114360349671446) (lf 16577781959) (lf 16577781959)) (lf 112163272884240)) (node (node (lf 88859811120682653817520134) (lf 8265096202707324796972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 17181139032) (lf 114912724033677) (lf 114912724033677)) (node (lf 901228) (lf 140748494929956) (lf 901228) (lf 901228)) (lf 94568939716652)) (node (node (lf 8707709976289488486540) (lf 9298167937122211463254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900407449987498068) (lf 130853695766536) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1024123) (lf 114362363347012) (lf 1024123) (lf 1024123)) (lf 1144037461594194016)))) (node (node (node (node (lf 1106053) (lf 1008898681950502928) (lf 1106053) (lf 1106053)) (node (lf 131404458745999) (lf 16845045768) (lf 131404458745999) (lf 131404458745999)) (node (lf 2056395) (lf 17181573128) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 9076861042636729712710) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3020005387) (lf 7379454321087469649950) (lf 3020005387) (lf 3020005387)) (node (lf 1564843) (lf 138004279394326) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 96766553423886) (lf 1925283) (lf 1925283)) (lf 3260743)) (node (node (lf 753684) (lf 1144001175227400222) (lf 753684) (lf 753684)) (node (lf 127008023044231) (lf 138001863344196) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 1098987168514752534) (lf 15906726091) (lf 15906726091)) (lf 139651063988240)) (node (node (lf 57177356402696) (lf 7822338320538517733428) (lf 57177356402696) (lf 57177356402696)) (node (lf 14027423944) (lf 1099009161364930670) (lf 14027423944) (lf 14027423944)) (node (lf 68727329300533) (lf 9076843010646034153510) (lf 68727329300533) (lf 68727329300533)) (lf 100066497855542))) (node (node (node (lf 872488965) (lf 900815587817930768) (lf 872488965) (lf 872488965)) (node (lf 7717969971) (lf 96766419492876) (lf 7717969971) (lf 7717969971)) (node (lf 16980353237) (lf 1044912086343385100) (lf 16980353237) (lf 16980353237)) (node (lf 17249059068) (lf 1108019662711341172) (lf 17249059068) (lf 17249059068))) (node (node (lf 918828891447050372) (lf 7527055295275178770462) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516143) (lf 90170356072484) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 1351843) (lf 9371846801737359360040) (lf 1351843) (lf 1351843)) (node (lf 57730333745161) (lf 1044943975603830854) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 747687704002871332) (lf 139104127590573) (lf 139104127590573)) (lf 89620801847326)) (node (node (lf 90068884478223274941366282) (lf 7822338331533634011208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 13958807560) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511283) (lf 1071965574777389126) (lf 69827109511283) (lf 69827109511283)) (lf 1008918473160097859))) (node (node (node (lf 1543577607) (lf 900819985864507408) (lf 1543577607) (lf 1543577607)) (node (lf 12148170917) (lf 85221681332238) (lf 12148170917) (lf 12148170917)) (node (lf 17114587351) (lf 1153029266142167052) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 1153056760912593012) (lf 3293449) (lf 3293449))) (node (node (lf 95668115988618) (lf 7527091324072197799966) (lf 95668115988618) (lf 95668115988618)) (node (lf 565315) (lf 1130533259983028262) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1108015258624950292) (lf 7449927751) (lf 7449927751)) (lf 94568939094032)) (node (node (lf 125905692565637) (lf 7527082324569524437036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053954476615417994) (lf 138005085552756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 9076689887159191650340) (lf 909359) (lf 909359)) (lf 810742501865848876)) (node (node (lf 130303739125925) (lf 963882478497087564) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116164807) (lf 96768163627016) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280234678) (lf 1099005864239333480) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1135023665269669972))) (node (node (node (lf 9740061023700435124228) (lf 963886874261880848) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135802505322663) (lf 127553751547924) (lf 135802505322663) (lf 135802505322663)) (node (lf 942181) (lf 747675606019391502) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 5704687637) (lf 918821193455861790) (lf 5704687637) (lf 5704687637)) (node (lf 125908377215173) (lf 138004279984232) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 1071947978161569814) (lf 8121032807) (lf 8121032807)) (lf 117653515821072)) (node (node (lf 127005338443943) (lf 9371954890327439704108) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 9076861023945032040484) (lf 7986913395) (lf 7986913395)) (lf 1008901980485435427)) (node (node (lf 61026049810471) (lf 9372081019704308629600) (lf 61026049810471) (lf 61026049810471)) (node (lf 761931) (lf 891820483057057800) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 140751448604740) (lf 2089211) (lf 2089211)) (lf 1144052856904466556)))) (node (node (node (node (lf 1597573) (lf 810742494416699408) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651726) (lf 138004682096648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510321741) (lf 1062977062656868360) (lf 6510321741) (lf 6510321741)) (node (lf 572024230804963390) (lf 127557308317784) (lf 572024230804963390) (lf 572024230804963390))) (node (node (lf 3020038157) (lf 8264898036627138740254) (lf 3020038157) (lf 3020038157)) (node (lf 1466523) (lf 135250333057046) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1098975075632054286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211609)) (node (node (lf 51681207509014) (lf 7379481348182792060968) (lf 51681207509014) (lf 51681207509014)) (node (lf 8486466154191170060422) (lf 1071964473856475204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 17181573142) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 819744752982736926)) (node (node (lf 128104984289447) (lf 8265105214304626065460) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728595) (lf 140754334629998) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 891820490170613828) (lf 139104664576181) (lf 139104664576181)) (lf 963880282359513160))) (node (node (node (lf 1409392645) (lf 1008901980485435408) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 138002669076492) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 792723703766220812) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 140753058463832) (lf 3162371) (lf 3162371))) (node (node (lf 2080514063) (lf 783713204634501150) (lf 2080514063) (lf 2080514063)) (node (lf 4228309023) (lf 140748495478820) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 11811340308) (lf 16443613413) (lf 16443613413)) (lf 3309941)) (node (node (lf 1351717) (lf 9371864816135868874792) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1130537660177088582) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 891809494249029668) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1135014319085289502)) (node (node (lf 11745452171) (lf 954873080219074632) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364932) (lf 91262015422472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440148023) (lf 13960085592) (lf 66528440148023) (lf 66528440148023)) (lf 112163273244748))) (node (node (node (lf 2617368583) (lf 1135007169977434128) (lf 2617368583) (lf 2617368583)) (node (lf 16443154597) (lf 1098963530759962638) (lf 16443154597) (lf 16443154597)) (node (lf 53332622934104) (lf 1062963870664851468) (lf 53332622934104) (lf 53332622934104)) (lf 3162383)) (node (node (lf 9346788458504) (lf 9297978755151535980574) (lf 9346788458504) (lf 9346788458504)) (node (lf 1614019) (lf 1107976778201088038) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 114360215437334) (lf 6912794663) (lf 6912794663)) (lf 98966985670672)) (node (node (lf 8412526037914533249156) (lf 7822320301741961707564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 486431095920295948) (lf 127553751547992) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 140203773452463) (lf 1062963872275464228) (lf 140203773452463) (lf 140203773452463)) (lf 918828887084392492)) (node (node (lf 103915728511117) (lf 8265105231896812109908) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830145746) (lf 1107976775717404680) (lf 135254830145746) (lf 135254830145746)) (node (lf 66528440393833) (lf 1108016362028974190) (lf 66528440393833) (lf 66528440393833)) (lf 123153356161059))) (node (node (node (lf 9740205152083120300038) (lf 1144030862041055248) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499305) (lf 134150821412884) (lf 1499305) (lf 1499305)) (node (lf 106994141370981130044981282) (lf 114358738927630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711)) (node (node (lf 47832446984211) (lf 8265096195010743402526) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907840311429) (lf 138004682637422) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047028777) (lf 107763951239190) (lf 7047028777) (lf 7047028777)) (lf 123151745310736)) (node (node (lf 6715398561535624495238) (lf 7379517380278345973806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132620) (lf 1130537662458789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 96768164036646) (lf 16577880275) (lf 16577880275)) (lf 900818892459933748)) (node (node (lf 495421800352890894) (lf 10402037768) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 1827037) (lf 1062957271447273480) (lf 1827037) (lf 1827037)) (node (lf 68727664967788) (lf 8707908145663846449220) (lf 68727664967788) (lf 68727664967788)) (lf 900806791724777488)))) (node (node (node (node (lf 1597575) (lf 954857684640038928) (lf 1597575) (lf 1597575)) (node (lf 97318457409704) (lf 17181138952) (lf 97318457409704) (lf 97318457409704)) (node (lf 761941) (lf 1108015258624950280) (lf 761941) (lf 761941)) (node (lf 141304358887615) (lf 17181573208) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5167751181) (lf 7379472335485979164702) (lf 5167751181) (lf 5167751181)) (node (lf 2056347) (lf 747687708499165220) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 114358739468302) (lf 7047258181) (lf 7047258181)) (lf 3162467)) (node (node (lf 999903581552459918) (lf 810740299956912168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 1107993270875504708) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501005) (lf 1062977062656868374) (lf 8389501005) (lf 8389501005)) (lf 918823944785068062)) (node (node (lf 15637749925) (lf 7896107283534492270646) (lf 15637749925) (lf 15637749925)) (node (lf 16309215443) (lf 140754334695542) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 1062957276011003972) (lf 139104664330421) (lf 139104664330421)) (lf 109962102505544))) (node (node (node (lf 4630683653) (lf 900818886352863248) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 1098963530625744908) (lf 1482805) (lf 1482805)) (node (lf 8523604055) (lf 891809492638416908) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 140753863868504) (lf 3260675) (lf 3260675))) (node (node (lf 2080497671) (lf 7527082316872943042590) (lf 2080497671) (lf 2080497671)) (node (lf 8523341855) (lf 882796796832153638) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 107763951239188) (lf 16443547813) (lf 16443547813)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 8265105207707556298792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127556839325892) (lf 13959913560) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135037413527748780) (lf 1062946280089419812) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 819747494782369827)) (node (node (lf 59926403964965) (lf 9371909869724328706120) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364932) (lf 129749620015112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 134154378674292) (lf 140204310421687) (lf 140204310421687)) (lf 1144026468625399884))) (node (node (node (lf 11208351879) (lf 109959216431120) (lf 11208351879) (lf 11208351879)) (node (lf 531458844581576742) (lf 90170355646484) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 141302345490641) (lf 1062926485121859596) (lf 141302345490641) (lf 141302345490641)) (lf 3162391)) (node (node (lf 1204243) (lf 7896107270340352737310) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 138001864065092) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 140748494503958) (lf 15638257831) (lf 15638257831)) (lf 109955995164688)) (node (node (lf 30239724199943) (lf 8265060173910305767468) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886871749) (lf 138004682096728) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017663150) (lf 140751448342564) (lf 139654017663150) (lf 139654017663150)) (lf 1008900880973791267)) (node (node (lf 130303739076749) (lf 9371954912317672259668) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 13960085512) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528373276776) (lf 936857587298123844) (lf 66528373276776) (lf 66528373276776)) (lf 1135030262339436640))) (node (node (node (lf 2885787659) (lf 123153356161040) (lf 2885787659) (lf 2885787659)) (node (lf 417835) (lf 91269867290646) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1107963581577740302) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 47832446984199) (lf 8265105202209998159902) (lf 47832446984199) (lf 47832446984199)) (node (lf 8412670170696942895236) (lf 138005219508342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 127555160834070) (lf 128108541542600) (lf 128108541542600)) (lf 13087211536)) (node (node (lf 8486322024707295297670) (lf 8265060175009817395246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449665551) (lf 140754334580840) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 140749300875302) (lf 2007157) (lf 2007157)) (lf 1008905279020367907)) (node (node (lf 97318524510351) (lf 11812429832) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810587) (lf 1044943972181000200) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 1044949476047650886) (lf 141304224719069) (lf 141304224719069)) (lf 86869471903760))))) (node (node (node (node (node (lf 286727) (lf 810740295393411088) (lf 286727) (lf 286727)) (node (lf 131403519221903) (lf 13959913480) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728715) (lf 130855843250184) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 1098987168514900038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7453250302387237781643) (lf 1144052852273938448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548443) (lf 138001863180310) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 936839991487938574) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 1269907) (lf 9298167906335885885470) (lf 1269907) (lf 1269907)) (node (lf 127008023060679) (lf 114362363895876) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108407095464) (lf 17181310998) (lf 128108407095464) (lf 128108407095464)) (lf 139646432731152)) (node (node (lf 57727112224777) (lf 9371954891426951331886) (lf 57727112224777) (lf 57727112224777)) (node (lf 60479448334350) (lf 1130538762238869612) (lf 60479448334350) (lf 60479448334350)) (node (lf 68727597867061) (lf 1062940778773020710) (lf 68727597867061) (lf 68727597867061)) (lf 963870386754863158))) (node (node (node (lf 1597587) (lf 1144008871808172048) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 85221546573836) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 76967290503180) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 1108015264664830060) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 112159649513604) (lf 9297933719155262193694) (lf 112159649513604) (lf 112159649513604)) (node (lf 138551150149804) (lf 1130512369127571492) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852564549) (lf 1044913185855569934) (lf 7852564549) (lf 7852564549)) (lf 3211625)) (node (node (lf 319523) (lf 8265042157312772997160) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 114362497851462) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 140753998102550) (lf 139104127639725) (lf 139104127639725)) (lf 963857187447529502)) (node (node (lf 3020251147) (lf 1008906380142968886) (lf 3020251147) (lf 3020251147)) (node (lf 64327403610181) (lf 96766552817672) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 114362498285638) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 963882476215304259))) (node (node (node (lf 107763146522757) (lf 98964099989520) (lf 107763146522757) (lf 107763146522757)) (node (lf 63775231590436) (lf 96767426281486) (lf 63775231590436) (lf 63775231590436)) (node (lf 15101321431) (lf 1098975075497836556) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 1153056760107286632) (lf 3178761) (lf 3178761))) (node (node (lf 783713206178758790) (lf 9297969747952281223198) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 17114325167) (lf 91269867700262) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 129749620555796) (lf 7047274567) (lf 7047274567)) (lf 92361661374480)) (node (node (lf 125905692598437) (lf 1134999473396580392) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 138004548681836) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 936856485638996004) (lf 7449927727) (lf 7449927727)) (lf 1008898681950724136)) (node (node (lf 97318390292645) (lf 8265096220299510841420) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426915254295) (lf 1062939679260966920) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 135251742343256) (lf 135805189939383) (lf 135805189939383)) (lf 1008922871206674499))) (node (node (node (lf 22541129293829) (lf 112158239719440) (lf 22541129293829) (lf 22541129293829)) (node (lf 16577454263) (lf 138001997414420) (lf 16577454263) (lf 16577454263)) (node (lf 17248821457) (lf 78066802130958) (lf 17248821457) (lf 17248821457)) (lf 3178789)) (node (node (lf 3556941843) (lf 7822338308443889827870) (lf 3556941843) (lf 3556941843)) (node (lf 117111747322053) (lf 11812429912) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 91265370996758) (lf 16577781927) (lf 16577781927)) (lf 116559171977232)) (node (node (lf 88859811120685952352403462) (lf 8265105209906579554348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 17180876888) (lf 130306155323533) (lf 130306155323533)) (node (lf 901224) (lf 8707908128071660404772) (lf 901224) (lf 901224)) (lf 1135001675037114412)) (node (node (lf 8707709974640019669132) (lf 9371954913417183887446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691900403601495457864) (lf 134152230699016) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1040507) (lf 1044949475913433156) (lf 1040507) (lf 1040507)) (lf 1144037459110920259)))) (node (node (node (node (lf 1138821) (lf 92367030124560) (lf 1138821) (lf 1138821)) (node (lf 7010555477762724118670) (lf 127553751547912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663131) (lf 127550328864776) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 1153051260267364422) (lf 2089087) (lf 2089087))) (node (node (lf 5167489035) (lf 7527028273677414498334) (lf 5167489035) (lf 5167489035)) (node (lf 1564827) (lf 138004547862550) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 1044931880103510030) (lf 1990851) (lf 1990851)) (lf 3293511)) (node (node (lf 753676) (lf 9372080983420424912926) (lf 753676) (lf 753676)) (node (lf 1035945575462789314) (lf 1044942876092203076) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726059) (lf 140750776483862) (lf 15906726059) (lf 15906726059)) (lf 756694358199435294)) (node (node (lf 97318121824421) (lf 8265060178308352278580) (lf 97318121824421) (lf 97318121824421)) (node (lf 15034097868) (lf 1130537662861443182) (lf 15034097868) (lf 15034097868)) (node (lf 68727329169461) (lf 1153049059096592422) (lf 68727329169461) (lf 68727329169461)) (lf 918844280247222339))) (node (node (node (lf 1409359877) (lf 918829986595848208) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 138000521592844) (lf 12282405043) (lf 12282405043)) (node (lf 16980353229) (lf 1107962482066096140) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885280) (lf 140753998839926) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 112161729912964) (lf 7822203200455068467230) (lf 112161729912964) (lf 112161729912964)) (node (lf 516127) (lf 1044925283906158628) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3342701)) (node (node (lf 1368227) (lf 7822338313941447966760) (lf 1368227) (lf 1368227)) (node (lf 468422744657674308) (lf 1130531063107223622) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845)) (lf 86869472206878)) (node (node (lf 11745468587) (lf 8265060189303468556360) (lf 11745468587) (lf 11745468587)) (node (lf 4280059003001081724948) (lf 129749619998728) (lf 4280059003001081724948) (lf 4280059003001081724948)) (node (lf 66528440377399) (lf 1098987172541661254) (lf 66528440377399) (lf 66528440377399)) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 918834384642424848) (lf 2617319431) (lf 2617319431)) (node (lf 16443154611) (lf 1044920335231418382) (lf 16443154611) (lf 16443154611)) (node (lf 14967038111) (lf 1153030365653811212) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 95668115988614) (lf 7822239229252087496734) (lf 95668115988614) (lf 95668115988614)) (node (lf 581699) (lf 1071947981182058534) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 747687700647411734) (lf 7449927719) (lf 7449927719)) (lf 94562496643088)) (node (node (lf 6641602578041397330052) (lf 7896017206044386557996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 135253890130038) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1153030367264423972) (lf 7449960495) (lf 7449960495)) (lf 819749701120606252)) (node (node (lf 103915728511141) (lf 1008918474770874444) (lf 103915728511141) (lf 103915728511141)) (node (lf 135804653068487) (lf 114360349671432) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 140753059053672) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1008923970718318659))) (node (node (node (lf 9740205138888510980100) (lf 1008922871206674448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161190) (lf 138004279394324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827459) (lf 96766552883214) (lf 827459) (lf 827459)) (lf 3326245)) (node (node (lf 10182981059645083369476) (lf 9298077834343338311710) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 117111478853765) (lf 129754184507500) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 1098969576328445974) (lf 8121032805) (lf 8121032805)) (lf 117658683621392)) (node (node (lf 100616656707719) (lf 7822230230848925761582) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898132676) (lf 1071984265065775208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 882802295128490022) (lf 16577896691) (lf 16577896691)) (lf 1008901984982138926)) (node (node (lf 61026049777679) (lf 1144052852273938552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1007709) (lf 114362363183112) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 1044942872669519940) (lf 2056435) (lf 2056435)) (lf 756691601501437968)))) (node (node (node (node (lf 1138823) (lf 819749693805658128) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715618958) (lf 138005084798984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794717) (lf 1108013059601661960) (lf 794717) (lf 794717)) (node (lf 572024230268092478) (lf 129756331606104) (lf 572024230268092478) (lf 572024230268092478))) (node (node (lf 5167521805) (lf 756691606870229022) (lf 5167521805) (lf 5167521805)) (node (lf 2056371) (lf 17181138966) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1107982274886811662) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 51681207509006) (lf 8264925063722461151272) (lf 51681207509006) (lf 51681207509006)) (node (lf 1035945575395639430) (lf 1130534361507938372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 129749620555798) (lf 1941613) (lf 1941613)) (lf 900809546275553310)) (node (node (lf 15637749927) (lf 1008905280631341108) (lf 15637749927) (lf 15637749927)) (node (lf 14430150867) (lf 1130538762775740532) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 114362364067908) (lf 134706483601589) (lf 134706483601589)) (lf 963880284506996808))) (node (node (node (lf 2483134469) (lf 95665565057040) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 85221547114508) (lf 16308953267) (lf 16308953267)) (node (lf 8523620447) (lf 936838891842076684) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 1108015258624950360) (lf 3187075) (lf 3187075))) (node (node (lf 3154255887) (lf 9297942726354516951070) (lf 3154255887) (lf 3154255887)) (node (lf 8523341879) (lf 140754334023716) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 17180049428) (lf 15906676933) (lf 15906676933)) (lf 3342709)) (node (node (lf 29140078370853) (lf 8265096200508301541416) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 1130538759688732742) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 114361021792292) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1144003926154002462)) (node (node (lf 15772016811) (lf 9298113886230101524552) (lf 15772016811) (lf 15772016811)) (node (lf 120960574963908) (lf 11811340296) (lf 120960574963908) (lf 120960574963908)) (node (lf 69826975031351) (lf 127557308907624) (lf 69826975031351) (lf 69826975031351)) (lf 1135019264605519939))) (node (node (node (lf 2617434119) (lf 1144014369366392848) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574692) (lf 140747891392526) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510329948) (lf 1098992667683880972) (lf 6510329948) (lf 6510329948)) (lf 3178773)) (node (node (lf 1140965388) (lf 9371765731446508404766) (lf 1140965388) (lf 1140965388)) (node (lf 1630403) (lf 140748629696550) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 90165859352598) (lf 16040927463) (lf 16040927463)) (lf 100066497314832)) (node (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 486439342458880012) (lf 138004279394392) (lf 486439342458880012) (lf 486439342458880012)) (node (lf 139654017663206) (lf 1071971071530221604) (lf 139654017663206) (lf 139654017663206)) (lf 918841537910636588)) (node (node (lf 130304812916909) (lf 963886876543598676) (lf 130304812916909) (lf 130304812916909)) (node (lf 135254360342726) (lf 140748628738056) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528440393817) (lf 140753461706862) (lf 66528440393817) (lf 66528440393817)) (lf 123156242038880))) (node (node (node (lf 9740205152083120300036) (lf 1008923970718318608) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1482921) (lf 135250333057044) (lf 1482921) (lf 1482921)) (node (lf 1892581) (lf 78071231332366) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 30238650327047) (lf 954849990474891294) (lf 30238650327047) (lf 30238650327047)) (node (lf 8412670172896167502018) (lf 134152231018612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751456828358694338600) (lf 108863462883350) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 123158389325840)) (node (node (lf 8486322024707362447522) (lf 8264961095818015064110) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8707854107422429315212) (lf 1108013062084804712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1044931881714122790) (lf 16577880243) (lf 16577880243)) (lf 918833290969448500)) (node (node (lf 495430047025676302) (lf 10402054152) (lf 495430047025676302) (lf 495430047025676302)) (node (lf 1810643) (lf 140750642249736) (lf 1810643) (lf 1810643)) (node (lf 68727664967772) (lf 1153049061109858372) (lf 68727664967772) (lf 68727664967772)) (lf 918821190502694928)))) (node (node (node (node (lf 1204363) (lf 963864884028997648) (lf 1204363) (lf 1204363)) (node (lf 97318457409704) (lf 17181925384) (lf 97318457409704) (lf 97318457409704)) (node (lf 8389369933) (lf 140753326931976) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1062977069367787624) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 81000834017446539126980612) (lf 7527046288075924013086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224227824150015983770) (lf 96768030367780) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1044949472289554446) (lf 7047258149) (lf 7047258149)) (lf 3195235)) (node (node (lf 1843359) (lf 9297969753449839362088) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 1130538759554515012) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389500973) (lf 140753058463766) (lf 8389500973) (lf 8389500973)) (lf 918821190502998046)) (node (node (lf 15637815465) (lf 8265042165009354391606) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 76967156219912) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 1071964475265761348) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1135017070347386952))) (node (node (node (lf 4630814725) (lf 918833285130780688) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 1107970729880502284) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054815) (lf 114361021595660) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 140753998102616) (lf 3293443) (lf 3293443))) (node (node (lf 3154370575) (lf 7822230222052832739358) (lf 3154370575) (lf 3154370575)) (node (lf 12819292335) (lf 1130511269750145062) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 108863462883348) (lf 15369543845) (lf 15369543845)) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 963862687287787560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127557309112518) (lf 16846028888) (lf 127557309112518) (lf 127557309112518)) (node (lf 1957999) (lf 1071953479344177188) (lf 1957999) (lf 1957999)) (lf 900812295390167080)) (node (node (lf 59926403915789) (lf 1008916275747618888) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283844) (lf 17180049416) (lf 134155184283844) (lf 134155184283844)) (node (lf 135805995245751) (lf 135253890302070) (lf 135805995245751) (lf 135805995245751)) (lf 963886874261880867))) (node (node (node (lf 13355835527) (lf 1135017065582231568) (lf 13355835527) (lf 13355835527)) (node (lf 531458844581576726) (lf 91269867290644) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101321425) (lf 140746884317196) (lf 15101321425) (lf 15101321425)) (lf 3211543)) (node (node (lf 1543675923) (lf 8265042151815214858270) (lf 1543675923) (lf 1543675923)) (node (lf 97926090784102505085681668) (lf 108863463579718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 96768163627030) (lf 16577847527) (lf 16577847527)) (lf 109964249595920)) (node (node (lf 56628540203047) (lf 918828890037256236) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 134150821412952) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630382) (lf 1044925280483475492) (lf 139654017630382) (lf 139654017630382)) (lf 1008900885470511148)) (node (node (lf 6936768500368374268044) (lf 1144030862041350228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 11811880968) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528373276760) (lf 891820484265033796) (lf 66528373276760) (lf 66528373276760)) (lf 1135030259721961539))) (node (node (node (lf 9597722763) (lf 1135030259721961488) (lf 9597722763) (lf 9597722763)) (node (lf 67074370453546) (lf 137999849668630) (lf 67074370453546) (lf 67074370453546)) (node (lf 1876131) (lf 140747017994254) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 10256632915856606773254) (lf 963857189729648670) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172895966150788) (lf 17181311131) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542568) (lf 129754184122390) (lf 128108541542568) (lf 128108541542568)) (lf 138546786885648)) (node (node (lf 1384489) (lf 8265096203806836424750) (lf 1384489) (lf 1384489)) (node (lf 60479448367174) (lf 1130534364192292972) (lf 60479448367174) (lf 60479448367174)) (node (lf 68727597867123) (lf 1153030367398641702) (lf 68727597867123) (lf 68727597867123)) (lf 1008905279020490804)) (node (node (lf 105015240155303) (lf 16845766664) (lf 105015240155303) (lf 105015240155303)) (node (lf 1827027) (lf 140750776483848) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 1062963874557165638) (lf 141304224719037) (lf 141304224719037)) (lf 1134993975837704208))))) (node (node (node (node (node (lf 548871) (lf 918826688060915728) (lf 548871) (lf 548871)) (node (lf 131403384971407) (lf 16846028808) (lf 131403384971407) (lf 131403384971407)) (node (lf 2056403) (lf 134154378182664) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 140750776631366) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1155085) (lf 6420223629252828135454) (lf 1155085) (lf 1155085)) (node (lf 2056381) (lf 10402594838) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 882802293517877262) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 1269899) (lf 9371954882630858309662) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 138002669535300) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 140750642249750) (lf 7449976939) (lf 7449976939)) (lf 139648916504592)) (node (node (lf 57177356419108) (lf 8264961099116549947444) (lf 57177356419108) (lf 57177356419108)) (node (lf 123709085556937) (lf 140753327317100) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306044981) (lf 140748629147686) (lf 66528306044981) (lf 66528306044981)) (lf 1008906383028650038))) (node (node (node (lf 7158066364012550996100) (lf 810743593928343568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 738675560435449868) (lf 3691421747) (lf 3691421747)) (node (lf 16980386013) (lf 96766418649100) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 1099009164921700462) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 918828891447050372) (lf 9371720695450234617886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 114360216412196) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1062927584633487374) (lf 7852564517) (lf 7852564517)) (lf 3309929)) (node (node (lf 352291) (lf 900812292504485928) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 138002669551686) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900154029) (lf 792724804888477732) (lf 130307900154029) (lf 130307900154029)) (lf 963857187447791646)) (node (node (lf 3154468875) (lf 9298167919530025418806) (lf 3154468875) (lf 3154468875)) (node (lf 48933972254741) (lf 114358738862088) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 108863463030854) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 1008918473160097827))) (node (node (node (lf 1105927) (lf 1135006070465789968) (lf 1105927) (lf 1105927)) (node (lf 63775231590420) (lf 882790748645785614) (lf 63775231590420) (lf 63775231590420)) (node (lf 17114603743) (lf 1107982274752593932) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 9076870070726705397868) (lf 3211529) (lf 3211529))) (node (node (lf 86871016292486) (lf 9371756724247253647390) (lf 86871016292486) (lf 86871016292486)) (node (lf 17114325151) (lf 1044926383417786406) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 1062977062656868372) (lf 7047274535) (lf 7047274535)) (lf 92369915805712)) (node (node (lf 99517413499013) (lf 7895990184446622285868) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 130855843618926) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 936857585150640164) (lf 1040495) (lf 1040495)) (lf 1008913530189774888)) (node (node (lf 97318390292621) (lf 9371900864724097204300) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 1107975676205760520) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280365782) (lf 17181311064) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 1008922877850550356))) (node (node (node (lf 40134925950981) (lf 1135019264605519888) (lf 40134925950981) (lf 40134925950981)) (node (lf 16577388711) (lf 16846028820) (lf 16577388711) (lf 16577388711)) (node (lf 1153045214564942032) (lf 96766552866830) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173)) (node (node (lf 5704425491) (lf 7896125284738862252062) (lf 5704425491) (lf 5704425491)) (node (lf 125907840344261) (lf 16845766744) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 1044926379994693654) (lf 15503777959) (lf 15503777959)) (lf 116553870237712)) (node (node (lf 100617059377319) (lf 1008900882584829996) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629957) (lf 17181925464) (lf 130306960629957) (lf 130306960629957)) (node (lf 884840) (lf 9076843009546522525732) (lf 884840) (lf 884840)) (lf 1144008874291871788)) (node (node (lf 8707709976289488437388) (lf 1135030259722158176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900407449987481672) (lf 135251742343176) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1007731) (lf 1062963874422947908) (lf 1007731) (lf 1007731)) (lf 1144037463741677664)))) (node (node (node (node (lf 1204357) (lf 1134999473395925008) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 138004279394312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956932425629850) (lf 129749620555784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 572024230805094494) (lf 9076897071433748742214) (lf 572024230805094494) (lf 572024230805094494))) (node (node (lf 42334217674763) (lf 7822176178857304195102) (lf 42334217674763) (lf 42334217674763)) (node (lf 2056383) (lf 130852286480406) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1062946278613024782) (lf 1990819) (lf 1990819)) (lf 3342663)) (node (node (lf 1302559) (lf 7379472340983537303592) (lf 1302559) (lf 1302559)) (node (lf 963880284776317062) (lf 1130531062973005892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 13959364630) (lf 16040943819) (lf 16040943819)) (lf 774708756708950046)) (node (node (lf 11342766245) (lf 8265096207105371308084) (lf 11342766245) (lf 11342766245)) (node (lf 15034097864) (lf 1108016360619688046) (lf 15034097864) (lf 15034097864)) (node (lf 112434528969722038816768052) (lf 9076861025044543668262) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 918844288233209928))) (node (node (node (lf 2483101701) (lf 954858784151683088) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 882790748511567884) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 96766418665484) (lf 1826911) (lf 1826911)) (node (lf 17249059040) (lf 1062977062656868440) (lf 17249059040) (lf 17249059040))) (node (node (lf 1171471) (lf 7895990176750040891422) (lf 1171471) (lf 1171471)) (node (lf 1040447) (lf 1071946881670430756) (lf 1040447) (lf 1040447)) (node (lf 15638241477) (lf 1153055654555844622) (lf 15638241477) (lf 15638241477)) (lf 3285391)) (node (node (lf 1400995) (lf 8265060171711282511912) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 1130533262130511942) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127393965) (lf 1153012775078117412) (lf 139104127393965) (lf 139104127393965)) (lf 1134996726899245086)) (node (node (lf 11611234443) (lf 9371864833728054919240) (lf 11611234443) (lf 11611234443)) (node (lf 134704470319301) (lf 17180033032) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 1107994371796418630) (lf 69827109511255) (lf 69827109511255)) (lf 112161125761100))) (node (node (node (lf 4764803079) (lf 1008906378532012048) (lf 4764803079) (lf 4764803079)) (node (lf 12685058213) (lf 1071941932995690510) (lf 12685058213) (lf 12685058213)) (node (lf 17114587295) (lf 114358605250572) (lf 17114587295) (lf 17114587295)) (lf 3178765)) (node (node (lf 783713206178758790) (lf 7896026205547059920926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 614467) (lf 1098969578946330662) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 96768029392918) (lf 7986798663) (lf 7986798663)) (lf 95668450738192)) (node (node (lf 8412526040113757855906) (lf 8264952087519248678956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59929625468997) (lf 138005219770486) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523735087) (lf 114360215863332) (lf 8523735087) (lf 8523735087)) (lf 900814494413422636)) (node (node (lf 97318390243469) (lf 9298167931624653324364) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951430) (lf 91265370996744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050110474928310) (lf 1108015262517346412) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 117658683899990))) (node (node (node (lf 79791760605864921497911300) (lf 116556286296080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282405033) (lf 130852286480404) (lf 12282405033) (lf 12282405033)) (node (lf 827427) (lf 882783596853772302) (lf 827427) (lf 827427)) (lf 3162407)) (node (node (lf 30238650327059) (lf 9371864810638310735902) (lf 30238650327059) (lf 30238650327059)) (node (lf 125908377247941) (lf 138004548419692) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032777) (lf 1107976775717404694) (lf 8121032777) (lf 8121032777)) (lf 117653516083216)) (node (node (lf 127004935774343) (lf 7896017207143898185774) (lf 127004935774343) (lf 127004935774343)) (node (lf 8117504253868195217548) (lf 1130534363923857512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 891809494383247398) (lf 16443662547) (lf 16443662547)) (lf 1008901980485607470)) (node (node (lf 279249018239107086) (lf 85221546491912) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 778315) (lf 107758045659144) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 1062957271447437380) (lf 2056427) (lf 2056427)) (lf 774706000279355408)))) (node (node (node (node (lf 1204359) (lf 900814488306286608) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 135250333057032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820749) (lf 140753058463752) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 134154378182744) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 42334217707533) (lf 9297915704756752678942) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400987) (lf 17180876822) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 140749300678670) (lf 7315726437) (lf 7315726437)) (lf 3342681)) (node (node (lf 12819095695) (lf 7822230227550390878248) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 1098986071620747332) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 134148203937814) (lf 8389501035) (lf 8389501035)) (lf 900806791725080606)) (node (node (lf 11879653541) (lf 9298167918430513791028) (lf 11879653541) (lf 11879653541)) (node (lf 16309199059) (lf 140753864188020) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 107763951403076) (lf 139104664461525) (lf 139104664461525)) (lf 1008916278633300040))) (node (node (node (lf 4630618117) (lf 1135002771930857488) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 137998105247756) (lf 16308920467) (lf 16308920467)) (node (lf 6510338079) (lf 792724803277864972) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 140753326932056) (lf 3195139) (lf 3195139))) (node (node (lf 2080497675) (lf 9371729702649489375262) (lf 2080497675) (lf 2080497675)) (node (lf 4228243487) (lf 96768164585510) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 96768029392916) (lf 15906676901) (lf 15906676901)) (lf 3277175)) (node (node (lf 29140078338053) (lf 954855488033030184) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044949476249747652) (lf 140750777180230) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930401964) (lf 96768029818916) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1144001175226966046)) (node (node (lf 8633859947400709554314) (lf 9371900862525073948744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134155184283858) (lf 13958823944) (lf 134155184283858) (lf 134155184283858)) (node (lf 113038991888536552793096246) (lf 129756332163180) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1144026466477916236))) (node (node (node (lf 4764917767) (lf 954873077803057168) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 140754333843470) (lf 1499191) (lf 1499191)) (node (lf 6510329944) (lf 1107999866938638348) (lf 6510329944) (lf 6510329944)) (lf 3195157)) (node (node (lf 1140965384) (lf 7527172388865490616350) (lf 1140965384) (lf 1140965384)) (node (lf 1663171) (lf 140754334040102) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1044925280483049494) (lf 16577798375) (lf 16577798375)) (lf 109955994902544)) (node (node (lf 1368103) (lf 9371846803936382615596) (lf 1368103) (lf 1368103)) (node (lf 486439342458830860) (lf 138004547862616) (lf 486439342458830860) (lf 486439342458830860)) (node (lf 1144045712696983726) (lf 1098992669294493732) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 954857689941966892)) (node (node (lf 130304007577741) (lf 1008922872817385556) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830145734) (lf 107763951239176) (lf 135254830145734) (lf 135254830145734)) (node (lf 66528440295513) (lf 140753864360052) (lf 66528440295513) (lf 66528440295513)) (lf 123153356161091))) (node (node (node (lf 1138699) (lf 1135024762163740688) (lf 1138699) (lf 1138699)) (node (lf 12215287976) (lf 17181925396) (lf 12215287976) (lf 12215287976)) (node (lf 1925349) (lf 1044913185855029262) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 47830836371463) (lf 9298113863140357341214) (lf 47830836371463) (lf 47830836371463)) (node (lf 7822338331541218279556) (lf 138005085290612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 13960085526) (lf 128108608430249) (lf 128108608430249)) (lf 10939727888)) (node (node (lf 8486285992611741450374) (lf 8265042160611307880494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1130538761970434152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 1062946280223637542) (lf 16309182643) (lf 16309182643)) (lf 954862087988478004)) (node (node (lf 495430047025643534) (lf 90170355646472) (lf 495430047025643534) (lf 495430047025643534)) (node (lf 1810635) (lf 114362497417224) (lf 1810635) (lf 1810635)) (node (lf 68727664902236) (lf 9076861041537218084932) (lf 68727664902236) (lf 68727664902236)) (lf 954849988058529808)))) (node (node (node (node (lf 1335435) (lf 1008900880973791248) (lf 1335435) (lf 1335435)) (node (lf 11879694508) (lf 698136016963354636) (lf 11879694508) (lf 11879694508)) (node (lf 761933) (lf 140753461166088) (lf 761933) (lf 761933)) (node (lf 9445881521099734106302) (lf 1099005866386817128) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 112711552835723) (lf 7822194193255813709854) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058221) (lf 138000521789476) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 1071971070053826574) (lf 7852630117) (lf 7852630117)) (lf 3309923)) (node (node (lf 1835166) (lf 819747499211669544) (lf 1835166) (lf 1835166)) (node (lf 57730333745223) (lf 140750642962500) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 1108015258624950294) (lf 7315497005) (lf 7315497005)) (lf 918841536971112478)) (node (node (lf 1044931881915957412) (lf 9371846809433940754486) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16309182611) (lf 96766418583560) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1098986073030033476) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1144024269602144328))) (node (node (node (lf 11074117765) (lf 954862082686615568) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 140747891376140) (lf 64324987412501) (lf 64324987412501)) (node (lf 1040479) (lf 96766419206156) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 8781713156148537688168) (lf 3318163) (lf 3318163))) (node (node (lf 81604190059559036492267526) (lf 7896017198347805163550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819292319) (lf 1130512369261789222) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 13960085524) (lf 1892455) (lf 1892455)) (lf 92369916026920)) (node (node (lf 88255274414894044026257412) (lf 1008898683561574440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557309112516) (lf 127557308735592) (lf 127557309112516) (lf 127557309112516)) (node (lf 909419) (lf 1098975077108449316) (lf 909419) (lf 909419)) (lf 918826688060915747)) (node (node (lf 24741830492172) (lf 9298167929425630068808) (lf 24741830492172) (lf 24741830492172)) (node (lf 1761367) (lf 96768029392904) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 17181573296) (lf 140204310323415) (lf 140204310323415)) (lf 963886879429279828))) (node (node (node (lf 13356032135) (lf 1144024264971190288) (lf 13356032135) (lf 13356032135)) (node (lf 12282388647) (lf 11812429844) (lf 12282388647) (lf 12282388647)) (node (lf 17248821471) (lf 8707908114877520871436) (lf 17248821471) (lf 17248821471)) (lf 3277079)) (node (node (lf 3422740499) (lf 900806794946347038) (lf 3422740499) (lf 3422740499)) (node (lf 97926681079912863791333380) (lf 138001998282822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 882796790993436694) (lf 16040911047) (lf 16040911047)) (lf 112161125400592)) (node (node (lf 56628003266567) (lf 9371864818334892130348) (lf 56628003266567) (lf 56628003266567)) (node (lf 130305886871693) (lf 138005084799064) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 1062939679261392932) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1008900880973979692)) (node (node (lf 8707709976289488486564) (lf 9372081013107238862932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865737) (lf 127555160834056) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528373178456) (lf 8560181070686570725444) (lf 66528373178456) (lf 66528373178456)) (lf 1135030264486920288))) (node (node (node (lf 13624254603) (lf 1144037459110920208) (lf 13624254603) (lf 13624254603)) (node (lf 1564861) (lf 11812429846) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 792723703900438542) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 10256777031044682629126) (lf 9298122870339612098590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630279) (lf 17181311099) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 130853695766550) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 138549404860432)) (node (node (lf 22542605918217) (lf 8265105211006091182126) (lf 22542605918217) (lf 22542605918217)) (node (lf 51682013134862) (lf 1130537662727225452) (lf 51682013134862) (lf 51682013134862)) (node (lf 66528306159669) (lf 114360350081062) (lf 66528306159669) (lf 66528306159669)) (lf 1008913530995081268)) (node (node (lf 97318524477583) (lf 107762541953032) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827019) (lf 13959364616) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 1107999870830952518) (lf 141304224653533) (lf 141304224653533)) (lf 1144001175226662928))))))
set_option maxRecDepth 524288 in
private def p25867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134003804b008e01246358edf19ce025c0fd80cd0192045c0408a7d00960134024800718d6011c0fd80cd0232045c29e800500c60c5464c897309c6153c312899e862b012c0268007012e0124635804703f6033406480831dbe339c043832f19ca17646788ced023a18c418a838c83f7025c02680070096011c0248c6b1dbe339c66e820303f6294453ecce514fa29ec2eb85d919de33c4676826108ca18c42fe829c94a3001c04b804b009a011c76f8ce714a232642718eed19dd2946025804d000e337404b804918d6011c76f8ce7010e0cbc6728cdf0bb231f46788ced070e34043188ed3062b17e47524097809a001c02580471dbe339c04b8cdf065e294476540978096013466e806100c63a9c04b8351199a33a40cb8ed6800f0c5400380470092012c63284c989ce04b42644c6583fe080463c400789ce04b40238315000e13260c88176800f0c540258049008e07fc00384c902ce19b463b826718f6175c63a466d8666140a264c4e7025a06440bc4007862a07fc030806300960124336816718ea099c63d8c65124e1324199832f18ee31bc1d380068cdb0c54273812d00c2018c0258049008e3b440bc8193031a31dc04b8c68862b139c16a804b009a013c0238ecf1dbe0c541978cfb077e33e4679804b025a018403180471d46175c681826702f219b46594ea39d4632ca778c465023d0ec61d783b1081d3bbe09684db032605da235c5b708d613d276ec4ad09f93afe00e80c6800f001c0008edc996310a41b946258bd61892002c257009601340278049008e001475f8c7119ea33840ff8cb09d7f095c025804d0092011c7778cf719c631cc75f4eef84ae012c02680471da2337c1978c9909be33ac5288ce9009a012c0238edf0ac2339a776c5d719c93b460258049008e139c75f8ee51da233ca775c2d30256010c0134ee9872a103a773c3311db529461b0838a8d671af432b463f8c7e1aca527ca51149e103a772c32f1931321625e804305f100166428257009601340278047000a342475f8ce2800b321412b804b009a013c023800519ea3384658c12d032205ca002cc85008e095c75f804b009a339476f8ce7093633740308063000e00140008cb1074e0b84341863f0cd6024c09d8ccd032e0882751c3a71d453b8e3498ee18d7a199a76fc3331db7136464c466d8936001c0028001074e0b84341818f0c7e333c33580930275025e260849b000a000475384f5012e1aa409d86438c8619b2042c10701093b5e0e8822283fb07f40fc829c9d733ae41704c85990a3b5c76d811d07193b5e025804d009231cc76b4edd893613d474e82e09d4702547514edb990a3b6c63ec04900960e342328c7d009601340ff8cf09db7012c08f84651a091a5635786949da7020c0634c8584ae012c0268049190a34046398cf69cf30b541874c7398e607fc6714d01823a0e3c08e834d05b60184031804b009a013c02480471a0239e46358ce1040a0ccc6758ce519ce3a9c2ec8ced19e218c42fc8ecb8ac233a273cc2c3020607fc08d844d1da605ac0c98ec30675340608e82db00c2018c025804d009e01240238007000a000467a8cdd18da0ccc769820919f233ec67f849b1d4e0b7c2ec86831a02341431f818f0c6219ac66785f9027606f467e4c858126321264cc2d50621321612b8087023e109416d806100c601340278049008e3b2c73c836f05ae0d1c0638c99190a04b427381790622064c19f4e79870e39e410c8e6d11153b2e023804f009a012c02482db1d963b3e67a82d51d9d3b6626f84e7041d3b4e0968ed29d9b0b547664ed7809633da76ac143004d3b4e0bc84db09ce0cea765cebd070e3b2a74fc5d709863a7a768c1ff18dd05ee2f5817b09c213943124ecf99ea3374766c4e706213b2e6448347018d3b260d6821904253b1e0d682129d8b10a41da4ec385aa0c52760c2d509ce0c5275fc12d09ce05ea75ec425070e0dba75dc5150ac53ae60768eb78d023ad635786589d6715b42ce4eb1884a0dba757c42705423ab62f486089d571af433f4ea989ce05e2753c5431d3d3a9621683749d47001c00082dd07ca3a8633f86bd0d25394e2398e530cf9187e2f5861e9d3f001c000849b05be13d474ec67f0d7a1a9274dc103020e031a74cc1ad041d3a5e26b84fa8a0b06b4296814503bd140e28184750a093a5624084870aa93a4e23a84770aa93a4604385151d11183e2f2843f0a8e183a747c26d1d1b0a4410b4e8b825e04c414e4e89835a078a728c5e50a8e3942743c66f0d7619f2742c347081d3a0e2f482a30a5e182a740c4f10ac939962f18e649cff178c2108e678b0a17d233cc2a91ccd18d614f81ad0432050473e836503bd06ae31a8679035539f60a0829f03b939ee16b82d9081d39e640b8e75913639d47364e778af60eda73ac0b3113539ce210851d0bed39c61168e6a9cdf02cc736c4411cb139ae0d6829f053939a6210810a9ccf089c12e4e65884217d2731c19d0441398625c82fa9cbf19942aec6bb0cdd156e2ad847f0ab9032e065801501991a6e31a869b08e53976162862a9cb70e541db4e578bca395a72cc2ad0229395e22085470576185272ac29f03bd394e35d869a9ca30abc21f86149c9f024c086495d9c9e257404a88209c9f024c04d8864886710cc22a4e4d8a96159222cc34506d9115e22c83e908ad) (q (ReplayFast.packedGroup 6 0x19d47c58d5904b2334a7b2ce9f02fa3d6e24a8f869ea33d6c74f4f4b809e133a799c5f90c553a7e7a580751d3d09ae134826b05393a7e74f8d471e9612547998d29009e3d2c23784690002192c34c867502c207a47bc854b1aa93cce0968d4f1a8e013c7994f4b9aa612846a282d31e9613647b24f4b9e96351a74fc4d71d3d3d2e0278d4f000211b42348f4a800735440018f509f03012c7c04f8f89b213f27c6c67b0d713e2e0b28f8983d2088234ec6bd0d3a11ca7c3c4d709f93dc609681788c7f18fc3414ee79dce3512001c00309b205f46a78f851a8a00c47ad8d29009a13f42568f711aad3d6e0018d4f09b23d6a7c2c4d9066212bc2804f5b825a05f40bb8d3503fe32040248f5b095e12b46a28d571f0300c47b8cf351eab338403640039a8e000c26b8d59009e353c26786870d7619147a4806c8007353c0be804f1f0e3dc469484d30006013c7c282cd0c9a19ec3478f811eaa0c0a001c2570006334a7c3cd59099e1a1c35d86451f0b01b40188d45095e13f2001c04f059a0f0c00183029f0701f40644f8188f213f27b8c04f059a04b426d817919a6095c1338d591e4a0f24001c6870d161aec35786450cbe01b4001810080eb1364039c4ab1ee10006039800100e93dfe19884fa9efb099c0bc4f7b859600c41704f798a1215627bbc6751eb13dd626a85589e6701cc326867b0d1e3dd40bc8f3309f53dd626d82cd0956334c1e18303099635542848c7502ce15627b8cf7109f93cde79b85309ed715b42fc859c9ea335447a88d4f1ed634a402680731ee7191c35e867f1db60cc47b78d449ee3067469a4f6f859600c47b6c2e1074e32e27b5cd4f09b204b40ca8cd302f2012c12b826700e6356432283c50d76196c08080dd19713da60da829c9ecf35147b2c33106213386670867e9ec700c479a4f6180620b8479a83a31aae12b42e74f5f824a134412c81629ea33d446a84f4f9e9e3d760ff8d5506f632027adc4db032613f27acc12509a6058a7a9c4d71ea53d5e166812509a6058c18182571eab0efc2e64f5389a6049416686470c9a192c35e867b0d321a743478675060605841df81e91eaa173274fcd471a9e013c6ac8e9f099d3d466a38f511ea53d5624385690ab211cc2838d549ea734a46a7804f059a134c7a580729ea3351c0278d4f00e6193433d868f19a60b341e18303099635547a78d34899f0b3426783c106053d3e1008eee85bf0b7c5e0466f824a19ba16fcd5305be05f40c18d351a52158411082011aa90b7e16f8f4d8656353a16fcd53008e3d3402f8d2919a6131c65c802d00e2192c34c86750ac2355416f8d5a9e9b3d246a384c5059a011c6a780711e97193433d868f06060f0c6694f49805a32e20e3c1d3038e0a727a3c2cb1a9e32e41e183a706060b847a2ceab0d113d0e34c86748abf0ffc1b642df824a058c794816104ae35640f484dd0c2e157c76840a783ae029c1a6836b1a8a00c416f4f418016005424b8d530936075c6a2836b014d3cfe24b84f48abf121c2af4f3d98e21a8a79dc37b1aa93ce62998f37890e167279ac2cb094a0e941704f33867a0f5e0c98d3487ab0f541fe83d69d9b017c7664f31872a0f4a797c56d0972124a796c3a705c139861698e609e57012c080800300e13ca612c8f189e4f00bc0158c349e4b133c1e483029e473c140278f218d4e01c478fc6990c953c7625685009e37014403c80089e33049478a4f1799d601c278ac4c700aa058a789c56d0b990c3616a830c9e2319cc787c6af0cbd3c3602e83109d53017c7544f0b889a0f4a443c335095e13ea2d3c12b007e05322d0c0b3016a221a29dc5a708f2168229bc53b08ee14da784c28704fe189c3114f07870e10941bb4f05898a13d2337c66f016a0582781c1a303e9055625e81549e0301f40514eff8ada167a77ec56d0972167a77dc48f004d3be625a836b0a753bde05a854b193d3bd633d86a88277048c01a81bd02753bce2b68ed08b9f15b42d145cb8b9612042e74db79b6e36e42b08db49ddb36ec6da85d91b653b5e06481af00fa0792768c4dd0c2e1722767c3d10b8d3b2e08380a49d7f0e5c2bc4ea780fa031a751c12f035e009a74fcc7d00e5340600c849299f708141104cef859a016418146b18cd21abc358422d845a0a72676c12d09c2124a675c55d0c8933a6142840e99cb33944238583107d33962c2858910e1199e037866719c31af43234cdf8aba1a8a659c06f18fb1a1c35d864498f7005c75f4c799cba06b41064c77892617b42b9840e98eb135427e4c7385960b7a638c6bb0d0d31be1fd840d06dd31ae091813a8be7178c2f94c6989aa13ea2b7c5ed0add31962ac81ad053915be2b7840e94fb126c19284f494a3166c303499f889a046a056c44f058e188a054c0a9001a02b24b9c42905ca0dba31cc5eb0896170c3104609856e02f408a43578b2e1644249435386a60fac1ab44c9885a182218ac5e90c0e18242b684b3092507ee32380cd801218e431b4097858a1892040c4af05e9018e34a8648800f127409d400580960014027804d19c233d40248c7103fe08840258005009e0134670819119e90016025804d0092011c0028cf719c631cc264400580c2018c025804d0092011c0038cdd18d63b7c673800519d6137c102855b19321564197850919ca337c67483511d3e33bc30b8cf0800b) (ReplayFast.packedGroup 6 0x13465c8cd31a6a2f046a7893d0d0e11ac69486570006131c7cc8d451f1a193433d86a909ea0efc34b8f4f1aae3cfc6a98eb9186a049432586990cea05840f4846d0c8a1aec32d86470d7a18dc01680dd001203fc78d8077021e320402e80c48caf0efc00185d70bb235646ab8d5b19a6195c65c446b8d0e24f41df8d4f1a6a2f040c8846a8caf15b4001802d1f1a3e4c06e864704ae1af4768867f0cae35547968d451ea215846a94f5189723dac2fc83a31dfa08ec0764f2d8596126c7964687927a0efc5e080031a8e0b34262804f06061a1c35d86451ea13e7601880709df3043c08f4eb99d723be249eccd3127a34a47cf8bc11a9e012c7a88003098e1934325867b0d321aa433a84f51e5212646ac8f9d1aad24f66a78d35000613a40c8893d1a8e0cf41e189229f3f353c5e08cd30006175c6ac85d91aae3e6c694804d1ea23e760018f9b1a52131c326864b0cf61a6434786751e32095c78984e31a8e3e2e1668f8a9f3713941338f129f3300c47908a7c9df3075c77c4f97824a07b40b04f9587560b8616582e082c704940b14f418c2e171a16fc0d100dd029e69a8bc1000600547a080a705bd3cae2598f6a88d7000c195812d1d52095c2358cd30cf619343318f2a88d71ae4354800304ae099c6ac84c30bae11aa7c9c04b1f1a09847c74f9189321764782493d800604b475482671ab2175c1e2893c9f1b00b40384f8b87860c0a7c0c12d04ce3aa27bfc05d1d853df62728f7c9ee7142430b85549edf142c2074f6d80be3b027b0c5f90a613bd677a864c8007000c5e04ee7879a3d82188c2d50621354621483b686230c5c18840038006354477384af1a8a0c9c6a74ee79dce354426c8003062e13ea78bc43508a91aae32386bd0d553b9e6a380031a9e0c845e04653894a0eac2c742698d76194a130c65f0d5e1922001cd51000609a402e8c811782334c02f8d2909b2011c6a78d35033a3e146a28f17060e09846ac8259078a13f4165849500ea32e2130c19d15522a9c27e84791dce1734068826104ca30d40e382229ecf13647b34f5b81ba0e9c01d80ec9e9f0ea41f242699aa209a40014f49853e0952793c56d0b8d09a67938d29008e334c5e08d4709a60b346a783c306061a1c35d86451e921a2c357865f1972037408082591ab2135c1344f4982fa3d42793c1951e4d11c601680dd00da191435d865b0c9a19ec34786470d7a18dc166830301fe11c405b80089e8f121c2ac4f2789b609a2773c4af095a35147c08d568007000c5e04eb98bf2356a341c12d1d510ef62db8f8d0ced0ee61dc83f5077919be31f858e8cb303741d3810107ca198c33d869685f70b4c17d446f88ee1562234c40507fe0f3a0fcc291041901d601d83a701ba0b84080867d00c31aec32d40039aa2000c0fc806100ea354c2508ee687af0b4c0208f2683f307e41eb8d291a8e013c6a784691ab2133c1e0868b1972334c35780dd04b2197c080446982fa3d6c03043d783f23d3c69a41f99a8e34d47a4804f00c211bc236846900e2191c326864b0c8a1af433d86990d7618dc347867506063dcc694866f02c632041eb8077001203cc669407389b613f2032c67f074e1af434983e680c301cc0be806100ca07e461a80d11f1634d46408d290cb23e146a28d4f1d72095c092817d1ede1a0c34c8675044207a41028165099a355232cc1f9186a01cc7c58d29024a01940308d4709a60b346a78cb919a60f0c06e83030d121af431b8089001107e6039806500c205f40fc8d351e8e19647b64e538a0e394a7b6cd4f1a5235642688f851a8a0b2c0928eb904ae08840f481650ce21af433f8f6c9d730b2c13b823b1a9e32e466980dd074e3ae232cc07302fa3d1c7c28d4509b234d40328aa9154e353c7b786810d5e196427e8223095a355c1d28f9104ee08ec65c8f7f19a53e461308265038d3d1e03981f900ca01846a38d2909a60b340be8d4f1972334c06e83c31e8e0c0c6a2868b095e1abc32f810104b23e1c6ac4f8f81ba04027bfc0dd01d907e6039817d025a136c0bb8179057a34d40fc8aa9154e097c14e8f6583a6088a7a7c4db025a05f40bb8f4f1a8d01ce0398f438096334a78bc19d0a0501ce7bf8d291e86351c0398d591eca34d478b84d1024a05840f48e629eff3d0c6a38f7f1ecb136416a8f649f17034469a8eef19013dfe7a18d471a6a01c40c98f851a8a136432386bd1a9e19fc79a8edd1aad3bbe0ff8eee9eef120c24280269e87013c0398d591eee34a47a18cd287af049432586990cea0f5a7a1c2cd04b23c947ac868d9e861a327bbcd351ee73d3c777426989fa140c257833880e7135c03982689ea719fc35e864700e13c9e1b582f89d3f012c038426984d234a474f8d471ea60b5426b8aa9154e00a40188f271a8a12bc198831305f20f2c1e6836986d20d742074f539a9e01347a94f67895e3dfa7b2c0311ecd3d861e5840e9ea73dcc0384e9f84d234a40268d531d3e01347a8cf4900e13a7e3258f530d32095c7bb43d782c207a4064426989ae2aa4553812d1d3e351c6a783d702ee05e47c282691a8a334c1658031009601c432386bd0cfe3d8479a82e11aae0e8c69a84ad0ada167415081fc9d3f04b426b83d702ee3d3c69a40039aa2000c74f817d092a3e3c7b28e9f1ea234a469a817d1a8e3564026846f08d2353c267868d0d32))) (q (ReplayFast.packedGroup 6 0x76660d804b1c4a06740a38e470cda140c7058317099601c463e805682f312bc6fb414d83da01bc6758160828f391c60d8b85170205f40a6800b1f2a39040ec814718c600fc6b5817f1b1e373c26d8f6502f1051e6e78f951c8200a4005800d02fa306c6408d8f02fe13346b580431bee051c6408d8f1f52382c2668c1b009a38d41bd806d195a191c3228eab0aba3cd47248253019207a40b2825704ed051e60d817f1ad6332c258804d0016003c006817d170a2e040688cad1cc6088c0f48203035a051c0e6829d09fa120411c825702ca347c33980dd1e1e2a9c07e4fa38666334a640cc81195a0dec7d48e0a9f2b00a4005800d1836060c0c28d8f1b9e35ac021803f1bee332c6318f951c160dec65681ff01913e5624d8c1b065206146b58dcf0306363c0be8b8517023e8c2738cad02f2012406881cd049e01b40a7864709763aac7ca8e48829b053472341d983b235ac258817d1f4f38d418b8c1b0642382c26c84fe83b3306c18b818502fe39046c781d91c16017c76d41d998360c8471a414d983605f45c28b8103b2382c7d38e41030606146c78dcf1ad6017c2738179039a093c0a64fa798363e9c6b5817f1b1e017c7d4cedf1c493e9e26c817d0962389419984fe9f4b0cc417c4fa380ba05f460d81831b1e373c0ff8fa189ce05da0ecc17d18362e145c0837b195a07647208183030a363c6e78d6b00b607fc0b9817704be098c23a81fd82a6054412781c5053907660be8c1b170a2e046e78c811b1e05fc6b584b102a605440e681c504960a741018e62836f07640e781510b4e11d423b824b02f207f400a8175036e098c14e41d9849e07627cfc6330c9e02727ccc0610cc93e4e25d81529f2311d464c4f8b853e3a227bec4b102a13dae1d382e083b307640a64f5d9ee205dc0a9865f02a13d6625e81529eaf12f40a84f4d839e054203bc2cd00ee015a7a5c03b059603740048f5a9e873b8409e46699d6a19a27a0c465071d3cfe6e78f3b840a3e0a67dccfb1b9d3ce6263818302c13cbe32386451dc2157409e8c6b02c2058c11e81a31ddf0ac413e4377809a060c7c6437186e20fdc1bb4d598c2e35626aac03b1ddd33661048d5499ab33541e18cd880af015c7c54f2d8ad63cd42db869f0d013c961a68530997308d465c4f23836a124a78dc3c50b6d352e23f853099a3352c6684f159d2631d2788c4d51e1b12ac27e4f09874e0f921f3c3e71d420b72777c3a705b93b3e2568f869d7f109c3024eb989be3b0a032c0650cf53aa621183b48c6f15b431b4e95884a0db2747c4a505c13a0e69b83c51a81358613f826c8a03135c2804cd98792358266accd507823362739c23301c5352e1e183c51a9539c6227811a9ccf0d1c0424aa595462a942074d5b857a3a3a346c68d1a51356674a86369aaf08046aac4e102ed002675a80089aa7139c1894d4f89b20c4a6a3c0591ead2aa62728ece82f306440bc4a5186463c8a0bdc12d02f51af61698aa88d770c7c7c846b785a63cba357c2cd1e49001e09180068d4317a4528413f824604fa09ec12302790b7616582dc85c70b2c1714165824a0592181c2cd0605058609281608c23179430846138bca184a282c2190a091a662f18e728d0f178c73345f58bc617d22fbc5e30bed18562f286148cf70c9434346418cf61902326c67b0c9918f634c863c8cc31a64330469f8d5e1ada328c6bd0ca118ce35d863288e71a84239463b8d3e11ca004c63b001118ce31980088c7b18f400446418c8200226a2c5f909663ce269ac4df061934a602c8f5899bf0c847a54cd385aa3c320aac12b02a932e62f68ebe8277128c09d4c85888e3c224cfc103133d13262f484c88c131104304408185a60202071c10501c515e62f68578836f04bc0db461d8bd61872310c5eb0c41188e2f5862282ef04b40bb4175825a05d21a5c2d70695054e0958152829f04ac0a74151825605420b9c12d02e50bde16982f685fb0b4c17e45138bde144a303c5e90c0d18162f4860486270b541894239826208e21d0c2d907410536095814c8237040c08d460b8bd2182a17cc2d305f10bd616982f49903016c7774639858218e2056c5eb015930d61698c84978310b47414aa986c60be20f3c395079d07860f0828303cd2a9e08780c6927b01540928f8f1e223c5235cc3251e591aa62718c98861f0b541df830e8d0f00ec796467f89be3262053c4c3014e3ca233bc5090a610f5e25a83d68cc7088473582228cbf0af4738465b8cf619da32cc6170b95195e1a383728c97097c14e463789ba3d02128c01d0191029e66f84f480ef0334344400397823d0c65c807702fa2f0400181831a52029c02f846d1ab2353c2eb8cd3078a0cac69a812d09ce130c7548257154e2aa40bc8f8f0cb2198c6a2867b0d2e1ae47a783e50b6e355c1d18569097209442d285fd1ab511c6096826709ca05d2053ccd3014e32e20bcc12d02f205dc12f81fc814f000c5e08d4700ee060c694812d02fa34d431b805b1902029c6ac826709ca05d41008f3a814f000c5e08077030634a402d8c8100160c8c1668f2507921a2423886bd01a219fc0538c348c6f2f0406e80031a8e0c8c1668077030634a4096817d1a6a11b46ac8f2507921a2c357865f0202095c0bc817309c23d72236c12d1ef901de5e080031e9a01da235c05f193101de5e0846b1a52) (q (ReplayFast.packedGroup 6 0x16642494fdb890211d42d14fd9867e0ce426c8ec298fb0ad463e4fd7882a393a7eac06901b13f4e182833687ff10141ff83d29acb0b1c3174d2d871e0dc25e2c4e9033d08565e28d65030634b2108c215051608427e8c2c50c453f3e2d480969f9b13940ba4fcb873a038a7e4c3f507a505ce02d81728a93152430ac2bb088618527e3c4b702a1107620e85f69f8b15cc1d04fc38a9607d27e0c15903dd3efe13d82449f7b089c1224c7d886a31f27ddc1a303853ee622386249f6f18f431d4eef88763bba7dac57b1cc93ece15786129e7710fc79d4fb1826614540f24f47884e0a8c223862705823ab431086230a4a3d1a7d7c3ff06e53eb625a82fa9997110c6654fab876e3ea620283729f47109c3034f8389720be27aec4e102e93d3e02d82128d3b1a743444f4789ba0c5279fc39901c535d60bf8d749e77151c30a4eef8b5e184a747c4f10acd392628a85f69c8f0e541e84e418b12177271ac15904b538961a183829c1713c42ed4df789c60c326e7c54f0c29363e1ca83b29ad70a2c0ef4d1f8b063992670c5b50c25332e15a8c7d8b62184a631c4db02e9306e1a5840e970707740d885308c9712cc2cf84870a610c460b3820c84c70af4325821684bf013419084d300e231f4181422d895a31d20a3c4d302c1023e047822d04bd023e6e7808f1ad6065c12f408f9c82098c0a38c1b170600bc1888e0b009e0c8c047805b1b1e01c424e802f0c8e1914770855d000e04f479c81a31995023e60d8e410622382c191802f04c6023c6708c62811f051c79f808e862304cc12f8147011e01741888c6300fa3cec0cf820901910c4604784df028e01741888c1b005e098c670cce119f719ac78f8001800201c2670ce41183600bc13180070372023c0a38dcf19b3081410f4ccb898e013479c8163195b089c7774b85888e18825c0c05d0cfd1ae60188f531e6911ae0168f8d19c21ae21aac5d91e9d0c3e1d58e8e85bf016c66c426382fa097e0a38cfb011d06362408f4682f300b41938f6a828f306c665802d028e363c656804902f239040c18dcf1c6a0cac1bb86470c8a3b842ae8f3903d2088410f81970372001c6b540df897a037a0bcc1471b1e306c12f8d6b02fe00b46568049031a01c46e7819d02f106360c6822d833a373a0c6c18d02f305e471a418d8c8e3aac71a8c1b005a063424a84af0459097e04784b1033631d2116cf6b1bed086e2b8823883fb12f40218f5c8327010417b4147828e373a0bbc4bd00860bf20a3c147011e0804270846f011e0804270817d02ee002c0ba8c1b170a2e040c98e41030a35ac131825f03f9064e0be818d98ea023a0a3c08f040213840a38e41032631d4237808e828f023c2708cad1836051c0c68317064611ac705418d9836012406d8c63031a35ac0178070831b306c0c681cf007e054425e8f9d1bed051e047820109c22e145c081471ad606340bb81750016156c2ac82c108ee14440a88153039a08b20ecc48708ee168a0a3c6471dc2306c01780070372023c10081910435036e015804905bd023e0478d1e80030014000408f86aa306c06d8c630056051c02580711c4a1914638855d011e35ac60d804b06aa391c0ec8e41098238d402b8e0b1f0639246fb832f061d39263238eab06aa306c06d8c6300560764720849b1ed6332a187c1d91c82391c6e78f1f0d4e192434a83550982051c25e804305f60c3c27a85d91c923e560cb825302a50c3e1d1835503b23904276830f07c9037e02182fa811f0d5472381d91c821304712808f1c16037c3228c7100ae38d206fc14706aa306c06d8c63009600ac038408f83b2390424e81231836012c1aa80db18c600ac72384c1028e38d403886470c8a3c7c7558ee10d4e001c09e84f504761764724808f1bee0cbc7ca408f85963dac639808f0c66037c1234f9598360d5406d8c630056051c03886450aba3e0c32486951cf232641c783bf090211d422885a307460f821aac1d91c820d5460d4f8383b239047238c1b00be01746c78fab195919a61ac840e81b707647208c1b01b60d561958e34836f19a409e40db9b9e306c06d8049195a01346c7804703fe3e0a06dc1d91c82036c6b58fa9028e306c03886470c8a3b842ae80070372373c0db8fa31b1d06de0ec8e4118363ce40f4821e81b73ea40a38c1b01b632b4024807101b632b40db8dce81b700fc0958fa906aa382c16a81d91c82051c60d807d00ba009c06d8ea7021e3eb403886450aba01847ca83bf01fe347a7d6cc1b0096347a7cac05d1836032476181e909ce3e520dbcc1b009200fc0ec8e411c8e19142ae81b71b1e3eae0f68f389f530d547058c1b006237dc0178d6b097a38947d2c32f082d0d561aa8029007e35ac66581471836013c7d28fa79e3e3e327d2c1d91c82373c0a38c1b0cea19ac00381b90446087c0c881e91f2b3ce46c743559c8e0d547ca4fa38322088a0dbcb85170206340db4f9586f632b21aacc1b06aa00bc6b58f01039e373a1aac07d06aa37dc712836301490d5660d804f028e3d4c0ec8e410936021c723837906a907660ec8dce8d7b12bc19a841780821af21aac2e118e6105c1aa4f65895e3e92731c4ad09f5320626c8fa2829b133401580d102992a9e2a5816089ff0cd427f466d868a144a0bccc1b1f4e0c9c0bc41d99996347c60d802d03b238d2334c66901d9) (ReplayFast.packedGroup 6 0x194c5508a5b005a0b4c195812d081a041420183fb0812041c8008027154a016c262900d00ae1a3c326806d01a22acc5134aa1830a2aac3298aa114b606140be840d08060fec204867b074e1a0434a8ac1156211b4238805f00b60804552900d06f62922560c32b0bae0f941e28a789567041c8044aaf959a05fc5574a9b800605fc56049f7956605fc56a4653953627dc506463f8c7e194a806ca4d030a290a805c4e104023de2563ca89030a29e254dca9b158e05fc5564a9b8306061454d49f793f206044fb41ff820e040c0ff500983ae028a0edc4b703b60542803c3651d95122e08281070912122c013500589ba15627e3c1d11f8d3e5625d8f94836f129c12081b6970f204c04d883c96872d0c7788b869cbf397c6355003852e0a1408380a5015200fc0ef421d842e0872800c105020e04b402f80268ccf12a401e866718d53ffe10280ca9ffb10341fd81070152028c020836c83ff07fc06240cf83fe033a7fdc31700d93c660c18f18819f041c081805b019d3fe6574832315b93fde194832b16113e8602f8fa09feb10842fb4b6d8806102402f84e71d8611b41e94a49955e06145b64a31949228c40688a049fe3040c08f4fef956e060c5744fe79fe2200a7c6cf7306293bc60818ef0801300240764f778786097a7bac02d144101de0538a2900ee291406889fa915f02d44574077808e017402d89fb15ba2adc53f802b024a134c5728321011201dc06e8a5e9ea314247ba4755852e0a343aa4f09962629bc1878feb1715293e2a38a4e8eab083c3aa4a69861e3d8c5344cb3805e00ac5134ad38026124a487c04f1966337a3cac64700d5000601580008d7f1afc27084dd15a51afe5c784e5159913fe02783028243142467640a79ea2243c57484ff15ca029c7f78a7f020a041c4fd8a5f00960374090802705a60b5456e833b07861e52090ca2913f600ac5748297050a04ac090812d03ba2a7455b819f03020ddc39c86bf1e113d46514890f15d213fc57280a71fde29fc14b8105050a100c0838fe7004e04ac090812d03ba2a7455b8035030201544fd819f14be000439c86bf01ba3c26323808b0199029e572890f15d228a427f84030812029c55b8f5115f229fc1e98f09062e0c7c6a98adc9e130f142eb8f8d13f63ddc0828107030a2a747758ad914be05e47508f089f1b3ddc7fa8f8e9ea33ddc01484e513f60cac7c68ad91ea229fa053c0a714fd3fbe18b832515eb2b64570894d896a2532053c0a7065627ea053cfef098e3ddc5148297050a0fec20480a715f23fd427a85d915ea2bf4259856d0bf23cac2cf8253076a077417885369feb00a43538f1f000227ea053c5d7014d3fbe0c189fa9f1b11b40be818f00022a743238eab1dc23cd4170813d15ea0e8c11d84b30b9d3d46025832b1eee00a40088403051a010c54e8a5f030a03747c686471e3e1acc77086a7027a090457a8f8f15f215b41338f510d6e172428486229f1f130c2eb84f49eef126c24e8ad900862a7277dc105020e123477d494d86c20be2487ca29020e0414487894d004e0b4c56c803705aa2b74244848d1a9e13fc2558297050a2b9418c8f7703ba2a7429a84a9069a31cc33e855d18e227ec66f8af909fa05f40ca8d47156d3dde0cd84fc929b2b94514812b153a00d4142829703ba122c4878d4f09fe12ac4a68535069a2b8418b812b153a0cd41998ad915ba12a47bb867d18e53dde0968ab709a631c402b8a7e9a9f04140838f76921f13fc487817d0956353c27e4d55948a0dec5784d4f852e0a3426a84db09b22bc41078add0eaa2582576c04f064e191c3228eab18e23d8c2678af50ada2be2487c90f15b22b944fd8327005228a41fd840914be01141da83a70002191c7558d5503360254404496186f62912487c4ff00862a744fd8a5f121e27ec0148ae512c2253426d84d909ae2adc56e8af90782097a4b0c33515c1253625584fa921f100c204817d02fe2adc23684db1ee22be453f825700962b941e983c51f1e3c3c3458cdf15ba0cc46a744ff852e0a140f184ff15da28a47f78ad913f62b94487831706420cac7fa490f93f6297c5728043153a06f40148403081233ec0be818502fe243c5748ab708da136c57c83d314fe3dc41e2896101d609c44a64cfb99f604ea487c9fb00862a741fd840905da0edc487818502fe2ba455b84db1e393fbe5148aed09fe00a42508fef13f6297c572832702f21a14326809300da012c53f4ff59fea2ba27f7c3fb081a0b6c1ba8a2915da0d44142829703c6297c16d83fb08123fbc5724ff59db62b727f9c04b00d53fbe1da83a712b127fe4ff804313ed3fb60258f8e8eab041c08180ce89ff0a1414b81e3081a04141fd810702062bb45148755153a06f47f7837306ea0b4c013812d090a1c3c55b84ff02fa3fb409d8add0cca134c02c855d02c207a40678ff1817a291227fc12d156e121423e8739030213fc5744fef953a06f408281071fde0d445708ad905a6009c096847d156e0be419a89fb033e05fc39c475594522bb4142829703c6103408283fb020e04ac775802706ea2b641a8875501261b8a7f7c105020e1d443aa80269fdb3264198819e8d4310ac15086a083fb139c02f81fc9fd7094c0a74fe9813604327f3c2d905aa0f427f2c4b509660eca7f1c5ef1fc3143c2074fdf85a60b5c1b64fdd8b26)))) (q (q (ReplayFast.packedGroup 6 0x13fe22782c70c41130e210810c88e314bc264446d812a0432228c2c71ce10d9e1ad8367081d0fee018849b098a01c452886470c8a3aac63882e107b213fa08bc117058a032a1ebc02f093a29421bdc04d1e710d5601e84a905c10a4e5d28c8d0306320a134cc7f190605fc5d2421d8a1207fe26f855483b712cc79b41798986174c27a4171848204f20b7c00b193105b6228862c829f0b9419f41218dba02cc38c40f186c214c2037c06f13f5036e5918b0506322cea05fc01b1a0101de0b4820c80df2b845a180db01e22b7409080bf0956018c0a78ad9200e2b940188add009e100c20480a700ee01bc487864515da2be42ae8c7109ae351c27e8ab702da0f442e6414f866a2532090c317063a2bd206dc0db15ba03c605f8b4301e22b8206dc00b014e00440098b43017e12ac09080db15e21d544b0412189b60654786411188060a34313862281b7142426a8493022214240088013050a0fec2aa8f8d01b5044629880a10a6503c626c84ab066613ea05fcb43017e03c418b83d703b503c657480bf01e2002c020806315b2297c0888a45009211ac572411182063a9a078c0bf022203c45a141119d9602fa078c36515c102ae0dc80aa817f029c05f805b156e04440b8806315ba29fc7bb8ae4817f044405f8adc81b7100c1468293081215e42fc8620817f02fc053804700ee018c574832302de036c015806f0c8e1914755865118e229140538b43096e0064005801b00ee0a4c204807906f603c4547850909c233b42ac855502d2054c0a881b9013a0d342988a951fba185c2bc40f1898a011c18183bf02ae2d0c25b801900360a141fd86af00ae1afc090814f16b22c245b0850906c203c20a7cb47169a099c32c8b508243055c35f8b43096e002c00d82930812126c639834d031e054c129814f0af204845c7414f8032006c14283fb029e356428483150a61036e262832300c6287c51280db0c8a31c402b8a3482df05bc0b8c02b145105be522832300ee018c1468297041a2d0c1bd8af10a12401457c890f15c9053624d8c7281e33e3429840bf8222029c14b828d1ff22b740a681e9041a05c40b48ae9059a01dc053804700c632cc037864504d231c4262830302de290c5138a7900f202fc07880f90e7618ca0b7c077014e011c031806f0c8a31c42628303059a09a43238123148a28a453f8079019a03c405f414d814e05340cf816f022205e47bc8b4282f3355456e414d80ee018c0818fe70fd9044657080a700be0534146805d052e08340058063168604440ff8179156d07fe197894c82f32bc465980a7008e01dc0bc86751e3e01bc0edcae906522b620bcc4cd02c207b4522414d851a029c02e829700be0834023806316862b84088806d15e22b6455b8a4515d228a4194814c80db0cbc03641118a12137c2ac40db80de036c7ba406d86c230d2031cb4302fa018c08889fb1fde05e40eb80a700be04444fd8fef02fa05e40eb80a700b612dc00581510372054c1298047003601dc14283fb052610247fc8add148a297c514807906f600b4578806d0a12138467686470af23dcc32886071e4a02720bccae9030a2a72088c17903fe0a3420184d50c4a04440be84ab03ae029c005815304a6102426c8f7d07f60edc57e85030c5e18ac5e0817708ca0ce20ebc03f03b504460eb811083ff12ac0be84fc829f0a5c14684711e9e11b2088cab7153a05fc4fd40639686018c08881d703fe27dc08881d703fe2a6c146840302f2053c29e8625043907fe0bc814f0a7a075c0be81fe843b119431741ff83a23f1c0058297051a3a6c10e414f82fa3c440eb8111095605f45578b59171e3f1c0e880cf14de00a40a78b131fd608ec1938b8b1e1215ac2ea863e83af05f4255807282f312ac0be8f86822312ac0be8073095627d44f980dd141227e402a817d1f0e285c2688259078a040433086751f120592067c0431f8d018e5a1817d03ae04cc25b8fc703a23fac0148043029e08ec03180cf13fe283450489f309360c947b586811d6a3d6c4fa40cf8222033c544818314f504465a981831589033e0678a6b16e22c342528354819f060c7fb8a5d159e044455d40639686075c25b817d03a2053c11d8feb1f8e010c1dc8029001600fc0998403051a1024067846d1aae18941e981ff02f2018c5268a4b1482294c5238ff7022304447b1417995122a0c52c8a8715262a442eb849b02f20e9c2b5866e80c701240318b53161228d45ae8ff701a23d54534406380c60f145ba8b1b14ea126c1aac17902233adc7ad40638206018c09381290e4a1f4408885e504f9018e1aa8a7500c628f21aac0490772040c1aa8a6b14e6298c5108ff70986175c7b183a51e5a0b2c03c868511e203bc320435580c628e451d8a2f1fee175c7b1856b0c7d018e02480d100f23d2c5868b171fee0d54031806c83ff100c20483d3005227fc50489f313de27d44f88a1705963d6c1d380dd00f201441e286550f7a18ca0ebc1d714363bc450241d78ca62b1c34781d700be2cac02d900d06f6402c52441d782fa194c563868f155a00bc5a9804b080610242368b7507a6075c0ff864500da0c5c1908d53165507fe6388cdf1d822caa0ebc653158e1a3c0ff900d01a228e459f81d706ca02a2347c1850ca605f4347800b1aae292452d8b6d1545296e1bd81ff14851a3e02581851556) (q (ReplayFast.packedGroup 6 0x2c5e0d6821903bd2c4e05a80d496132c2469c8d7517bd2c265848183030a349a586c5db0752177a525c5e909fe02b422784dd14952bd65f48d7b02fe350a125c29f04962bd2584cbbf03022f2a2abc2fd02ee01040ee44e189c2155a57ec159016a320a57cc20508a12bd60e5829c95e331d427e8ae589ae1892529ca5317a92b8613a8220947f295450d80d1147d0b7e16f84508c3f13f463a84d70c3d2b5626b85c8959b30fc5ee80d1191508c6162823094ff10ec4874a539792060460b4a0d88523eaa358c6b10b1d24162e1862482eb39440ba46a18aa6025a118c5530aa227d20bac27102e9070621e8e5882eb294c572817504ea241411886a1141a2b5411882c504ea088c1508acd1d5a181c28a8599049a01bc14e81b5038214d2525ce7b06292836529817504ea24141508ae5046211c45068a44846309d453f82230c5e0a842368acd03822b842cd860b0a2a292a0e0cacd023e0b1415082750206113c7458e7b04620a740d081b50382259c0498651037e275c099859b04a907061508af10c16095428a813303823a3c4884af18af6166c7ee8553012e16a42ed84f11222194449a4a7f8c5e2836162811f08da06b41508275020639ac126824b1782292c28a860b03ca10440e1490593d6269c4f3863112820aa42788a250aca2834482423185420b14148823115ba29fc2a884931fba14a43054add858a154c1078a4989ca29020f7c5250a56124a0e1c087021905d60f78a53043e292413a81750d42070c56ac96b0ca2276a524c62f0c62070e13a81c3122a2a6c4a480930ca225f45248fd512ed070e0e18acd885a10ac57041c384ea0a840e18acd12a2024c3288fbb15aa268a566ca73159a047a0e1c2a11222024c0d1865103862b5449a4acd82b211440578acc95ab145456e4a498b3627ba0bdc2c7089e05ea0f7ca5315ca0a7c0f789eb0c5e11c4522c46d13a107be14f8a5304ea08840f7817508e211b4524417593ce250452284f102ea136c6e64a45934e2b546bd41ef84ea08843188a73023e11b413a829f148a24bc54d8aa1155e05642788189030e04cc0f7810d0822106c534859b04aa0edc11283951c6a16cc4e441ef810e03440ee81a103dd2916163810304ea2f04297859b04a629140f081a1010e0434228841b015e25f44d18fc112692bb60d4854103e92ba614581e495cb17ac2f489ea95c329a4236865112b52b762cd860a95ab25040ac8982959f106c0864acd83ee2a8c563c53d0b522902529ce5114a52b1621f8dce955f11b44e64a5384ea17c411d86550c622b14111829f044206b47f8827114a617ac162829d04622abc08f4ac58a0637345f48dc70656249427889bc95833b341ea4abb860e0f5255bc3f5080a0dd2559c22f1e7d294e2f8823b0caa27040d6829f08422acc10c894309e601a47248a529567108426185f7010e14547c54ab187e63eba557c44f058a18c47e884ff0aa608144cf85cc955b17bc0d8829c9547056455141eb84f607ac12d42b7856e0452555c105045e39aa543c0c3150d2a960578450954738d413d81ee954311b44d04a9b88da25ea549c0c908a1198e21486629523087c64b417b82f6016c228446f88ea11ba547c0b11cd92a2634c896694f70a44141829714f52a1e0608026945f08c42bc47618eba1d8424949f5853e39ac745823109251956517865513e92a0e21482e513e60eca2ddc5c10b7529fe1078a75042515ce2f58097081e138c2b983cb0b9929ee7458f23053929e601f8f7c94e70aac5394a7580b63dc2539c2a912e929be1628ec694d708c414e4a6988da2712531c47908ea173252fc96104a9291614f8a4494bb11b44974a5b85be09b252cc04105f9294e06c818b010e04cc0f246558caa293628a8ff4949724bc74789cc948f0e346df46558c6209d432a466385ca0db232ac66304463744111831717d234146608dc7005a037428e891112ce13c468f8dcd01da36fc2b286550666150c63880571b61289605984410229198e33182750bd6088408f82c709fe02b452384dd144929264e6892f134225ec27881591b9a318c6bd4a2583621562331c5eb058a06b45238219053e3fc4331824b144a0792523c29f15fa29160ef8a4384960a72520c44f058e189251ec553092516ee2dd8492947710f450f4a39872e0eca51bc1b10cd928d634c894e945f265c20e898d132a347c4c78a2985ca289e732857b0771289604384c2944310f408a4a1f8166396250bc5510cd927fe4ff80ac941b14f405649ff8a7a27fa4fac9f513d5282601f8f4c93ff02d40fa49f981f227de21e811293eb27a468f89db1f6a10744f789d093e710141b6441d8a3610724f8c1ad1ca927be17283b892c30a440f2494d83c207940d682208e4b10b439243fb86360fea01ac03519f511ae192846a80cb0c94032490f8572373a0bcc49902f105c625381708d5f00b47f9437786560dda01dc03b1ed506ae09381aa8cdf08643574661888619ba15ac2b50cc1051e02c81468fa30c9c7b1430f80760c3a3dec2d520011d560218f568e77017c6a9415580860552392c5e906c20d646748eac8d7f16a41e946af858a154c0b58e988827104c22a468f883e3fa2337c2bb0c25198621d8ce08cb3111c16086208ca3106c727446d883e11b231fca37146a103a004c07900660022188c2bd0621) (ReplayFast.packedGroup 6 0x944139814301b205d43188451015e040c2f58bc114e60b1c3b547e1868a1f845564b698bc6130c7348e651d6a3fd2128c0d908e224440a180ad0a7a13fc1398a7302f6040c2f582c701a605d46bd8451015e371c5f48cc11a0a07d407481a11eee0a746d8857504a208e2275c4b70a61034e069811e83531514275856481a7050c0d480d902ea034c13989e912e20aac5b44ef18b660f642ee4b69978225c416381030bd61e9e22880af0ed73d3414e866b83423f0a069c143089e0b1c08181a901b217ac0ba827314e61dac5508aaf044e11b454d86ab0f561e9c215890708a202bc752825b02b606740cb80d30c160edc0e48f390539034e11381b90af617e41238fbd0bb6039407484ef09da2da463580d31f4e19aa76bc08306953a962d485b31e6227223b5c0d9028606a41398a73021e06e40ba852f178215ec763876b12fa3f6c4eb87c113461f141138fbd048e04cc07280e908a202bc0ce8ea5148214f40f9815b1de13a96113857b0b523c4c2ed825b0cf20efc003815b1f3203fa3b5c0d9028606a41398a7302ea040c22785eb178214bc16381b908a202bc7a6829d038e06840e28ea5080a3b5c7e1805d0ed61dbc4c0897507a2051c2d9897e9d4b10b420783af1d49241e16385eb02063a2c4838eac9e9b086c00ec01d002e0322778c0d516d306e4043808903ca18f40d0866b04fa04ec0038b689d83185c51b85ba8d5b196c35641a9823e050c30681750352265c32a89890c6205d4056853d1a8f159427789948353050c13981750352260c4d38ec708da27644e7863108520ac422782c7020617ac05684ff0a7a114405781f503420a7479c8fe3200906a613986310bc6050c06c84ff0b523bc42618e69010e022404880e515ba089c158827d04b6049c0d081a91d8239fc2c585810fae2b1256ece7f1349292e172838e935326a414e416b8a0a05aa4d4ce71035a2b7405684ff0aa215d424982390a0a051400e800f014a0772483c52514951f9e28a81e08fc33ce420742798b863cc20a1c0d902ea1f847288943133209e415181431352089c23689d10a5e351a0a1ce5101b21f844a182790fc61f9c0a18e6f120d050e10c81ad06220af415185e902060a741198a8702862c5c2928f4c84f327ac0ba82789eb315dc1ce82389a8f2c5c0998243048a03ac2bd8d4713b53d5e151852f007e2f020b3c21902ce0af474c4f55873e15e26eacdcd0ac237527a7c38f1b7d3d36161821902ce3a642aa84d5033d3d2e261899682d706b40b582090926149c3364e71891a009411c4d59803a003c0524a698a2e2b123f0c62f01b21f841518471153603643f082a308e20ae452249e988da26323f0c1750fc225c4488c9811cfe260a3f0c175057226644f48e7f13d51aae7638a688cbb131c0b140d9823e03640ba894f0d5624443f089671d8e258c162875f0eb607a4227827312a20aa40a385a90b663cc44b24147844e043c12e825b00aa046c05780d701aa0224048814701ca03340fd865d09de03fc1ee85de828f042c123824307d60fa42c38c6b06fe19942ae81468fc30364728896a834b16cc33c40d9823e2cac317811f01b2024c35582c31ca203544a180af1ce1036608f827316561aac161809302ea39444d489990fc21f9411382a91c9e04241f680e501d209f40d280d501b202bc024899f0c66172c6ac86451c5a01c418b838e97ab0a0c5ea4f378a7a085a792c5150af6182a780c56d0b911aae355811e920b0b0448249858afe161c239496989b2124a355c98512920aac4b485f11e02025404880b50a96035c576800512ce15942b184ef09da148435580709e03261458989489c8302d46e8c54b0705094602e825099d30f647204985930a2cae22880af012603524c2c175130a26644b88e4f07d2243a4c2c985047b0aac0d180931c9e0fb411e4a35857e267a4c2ce51130908f613e8109037f08f40df4969823e28d44b48175132e2cac15281031e4a33a42f582c70c6213fc72783ed04e6269c79b82270552312413e81a108a20a7478085751ba12a262268f30946b28d4210868715113ce61cc839704713cde735821e8c83039407486409e4b25042108e4f12213c8e1198f3e9e1302cc06a45a79892169c6a14279933239fc4f441f783ca04cc12241f383ee09e40f94a3582ea28d24b9cc8b080a25ca778ce7f13013ba61208e649d8f106c075810a9d8317cc7d882449d6f2a9406a46bf872a1afa748c4211d2127e615989f89d23130c74885f69d6b08fc043851504fa06840f14e6b95f202b272ac0431eb1392607c825c9ba3003c11c4dcf895a167a549c01d002e2a4a01fc1e303be00fc7c94d75803e00440524d599ab227a42d989e49ab316c42da89e0947b154451e4d559936313c0688bfe8233046473d8a869aa70a842cd8d478856182a680c42906ea10141dd4cfb890213f2674ce5113d53386182833c9967121c23f85cc991f0e54645c2e51d89318e225862497ab084c107805b1d4d2f1625b8532971f17bc7b44b8b872a10a417283b296eb0acc5124a6b8bda29aa5b8c4291dd12db65ed8c8901a230f25b0c133178915f62be869a96bb0e742074b598f521eb40134b53991e06f463f4ac582ba056c7db42b985722b125a8c4e30b9107ee0fd80709657024c4b44b23812625aa58dc40707f20ed2572c4d515c9))) (q (ReplayFast.packedGroup 6 0x25a2760cf531ef5288e015802d14453ad63538f1f1c693a961a88c72978b17bc2f48bc49ce317bc2f581fe9cd70c7c5054e498bde17a42b08a11178b07445e24e3586523e725aac32716a937b61958b289bbb2d541918a0a9ae72b0c02c8b269abb17bc2f6812b05a612f42494d4788ca18a2695c4c5098e2afa680c49b09322c62677c0df070e05da63bc4b914b9311624d831b1e09163e1d284a50b1d303626384f488ab10dc22a42318bd608c23e9c2bd0fa504fe01c84a7027d2fe61e68df69647380470d82ff16452fbe1a28372979f0474065419983322da25e1c1cf0ea90f961e183e496d3073c53c4b6189a633ba591cdeb0632380256ec4cb0d352b4e01e813e955f10141fb83b2954311147234a9b87fa119a537c429076529a6212855f08cd29762118e5a94b70a7c0a08a5e94b33f9429885ef1edd292e28e85f6948f1364186466d8a4619b2229c5290b2e182a218c2bb1ddd0f6e21883db08a50fee02783fa87af06141eb4a17836a285a0b8c03902e1291611b8f5494870a5c0378515050a078a4ffc0391e5d27ae2ea8f2c80eb0b2c03a49a785da2acc0134829895e269a15bc8290fe102c605882b693d3005400580a293cf139c24947db86d61f6a4edc18502fe36024cbc98317de265c60649d9880a0fdc1db49d18542182a4ccc12b133126a61948de2934f010417d4983930637b418e8e02933304bc0ef499786362fe24c1c323065237721cec39d01c503fe13080fe928712bc17d494185423f7430549359a6e35cc0bf8bdc905320a44fc8830818b003400580c48b2b16541db4915873616e41e949119bf2384c1918bfe8fcf0b0431247e1896a0bd23edc4b514b11f66144827f04a91f4e2dd8624849f093c52147a78f4e1f4c0c08185179d1f4e5e181831a551e9e6ae8c0d02fe360a3b8c4b90b3908be14f8149095a077c148825481c708bc071476b890211d42ce4747856238d2306c2af1ddd169e21583570c0d0dee2618ff5010e1f9a1bbc37b19d60dda16fc4bb0b3d05ee00e82b2807f047c01f817d0b4e05ec05682c705be05f46bd8af517d218340c18dcc8c3f003400580c68c1b12c430f45a7807e05f40bd82211cd6047a2bacf9509762b4a282c33b071d0ace2ba823883df0acc724417b9ca207bc4a1850502f60364522417b82ea26644f58ec708da276c4e8817b1cca15ec4f789c109e615c6034818a8a0b05d4728899903de250c4b581351646088c2d34471830635ea1f3c181180107de6138c33048231120f7c17d007d05ae0f78770828f0e740718295081d050e2718c7681a7068c13e403f81a600fc737889281b30a8c238403f828e034c0ba8919007e050c06c8103058a06b42f5863105460a741128a5d1d6e14bc5e080870af607da0a3c0d302ea246449f803f028603640d68e6b1b7e0e347ab8e7f1281034e08f80d3007e03640a1814702d507be0ab868682d705d413985eb035a0b1408183e70c1a086431882a3053a05ac30b8505071a36f4228820919ee2a8412c8d7082d7040c0d685eb058a0a8c14e866f043229045378e990aea03040b58239001e02940f78e888a0b0a8c5e085050ae228f2343c2270552096a0a3c0d30be218c2069c11f04e605d406c8143007e034c2f582c50206183427f85a90d0e0a8c0a389968d0f040c10c82c5035a17ac4d441478286113c01f82c503d203640dc87d90fba269c4f382a9028d183674582a30fb50f9e3ef8e7104a30a8c14e40d3828600fc06c82190c1a034c2f8825081a7036401f8219148e0d3406c803f1d8e086473f89d71d8e36fc1c7831705ca2fa46d18dc7006239fc1f3403f823e034c0ba89190e8e1d0c0a180d90d0e297476389350ed62504151852f1782088401f829104ee2f042cb852f058e3b045208a5b08a11dae48c8ec7126a130c7fa8e65010e14542bd8d0105de0bc4110815303c11a1e06980d90d0e0a8c4a0817512322974763893509863fd473280870a2a15ec355cd51080a072a343c0d3122a05d448c80d904421a1c4a0847114b91a1e1558b6881a7034c08f417b9dd239a2069c17b01b2034c32ac2a30c6105ee0a180d901a60a8c30681750d0e05ec4cb82518caa3d3a0bdc0d90286034c343827f089e188c29e86210b520a8c139817b14e635ec0928451015e371c5f48cc11a0a244402580e501d207d41288f77034e1f746d881fb062e2e02343c0d304fe050c22786230a7a0364151860d02ea1a1c4cb86551a8e2622343c0d301b2050c227827f0c4216a415182730d0e29cc2368a9b04a2273a343c27301a603640ea81d30286113c13f86210b52188c1518a731d8e244412889d903960d14802425188422b742618e691cca1a1c7fa822704b6022404880e50b1616043eb87d314d1072e214837514960dca069c11f01a6050c06c817504a227a43b581030bd60b1c745844f02ea11b43558aaf0f5a10ac139817b13423a943b8857b0c160edc292852b072e3ce4249829d15ca072c0cf47719f7a2d842ed476b95360aac5b4846d139d09460a182c70206034c2f580d902ea09444b882ab04e61dac3d38bc08ed718c40ba899712e20aac7a58ff5010e14540f181a113fd094608181430bd60b1c745844f01a603640ba827302f629cc128877112ea2da44c18ec7178210b44be857b0b2e16443f08fbd092604cc572819e84a3) (q (ReplayFast.packedGroup 6 0x7fc509414d8286015c0bc8b310062015c56f89d5157e34ac0c1805700da15f4599814d165105e60a1816d1ce229c45c941438ac200de02b8037165e2f1456f403796a21a742f785eb03fe00dc5e28b1116fa1304508803102862c440368b57029a15f45bf414d9e6a3a7435d4143978a0004508803100da17bc2f6812b03062b2c27386830aea095c1338a8d16fe023c5ab83c513d500de095803702862a044f341439572060c4e3403795b600dc24d82d500da17bc205829b08020fe40958af315de130425b84f502862bec7c78178806f01b400086a51d562bbc0eb8a2d006e05341a683e482db0dbc2528057164e2d445a0800102da2b0c02f85611692355c571416d80ae2c9c2be8b4b160e0d445a88b410bd615840b6435196a22d04263812509360b2c16a806d0bde102c2f6829b08020fe4095814309262d3c53384df0ad60c3c7298b4882db3a4c5a4405780ae0dbc0b68351168217bc2f58ae309d62d142b08b4909c22b0c0c18a0686a3015c1b784b116be12c424f805705fe01b400085ef0bda04ac5a283510926135c26d8b4f1ae60fec5198a79039e2b8a1fdc4a107f619f463884cf16790d4602b8b450a722d2424f84b106de00042f5854f141228cc1a885470f7514e62f784d50bd61552275c5ef0bd212dc0e88538893f015c583416d80ae2c1c2d284b109d605b402b836f00022da41fc85e9080e127a2d2c4eb02da015c1b7800107f217a420385a50976127e1dd8b4b0756127a2d2c0571682131427584a100ae0dbc166806d000217bc2f685e90bd604ac2a78a09146615841a883fb169224c43a0873f126619f4755851709261a9434d84dd188a16ac5a7454f80ae2b8a275c05706de12962f785e909d62d1224fc9390a3624b21fdc0371d490f962f785e909d505b653380578bda17a42a784a5098a05b4573806d1a020f9435384f50d4631c402b8a8487cb2b9c20383f9076612940b6849f05fe01b400083fb07ca0e9450a44a5893e2c3c0b68ae705fe01b40008b1b14da0e9c1f2c33b124105b62f685e90a9e129424f816d161e283c573806d16e60e943e886810d2a0f9454544a5893e05b4573806d0afa2dcc2ea8b77094a29b20b6cae705fe17b420085eb080e05b42ec85d70afa28545ca818315522b422bec4bb16d105b60b68a0103062af456d89d5178a2c542b08b1082db17b42f4816d0a9f12ec1298b1b0b4905b6573854f178a17a42f58a6100ca05b4580454f95ce101c1fc83b3093e0bfc19d806d0afa153c57b457d95ce101c1fc83b3093e0bfc19d806d0bd615f45bf8a11074a060c4db8acb13aa151c5be457d95ce101c1fc83b3093e0bfc19d857d12a61a2450a495380da102c1fc85e9074a26d428e851b12a6282c4d5457d95ce127c17f833b13aa101c1fc83b30a9a01b42a7c3a5136515362b08b8c894b2c3c2528b0b159201642698125059a0fe42f485eb080e0eac18783bb0cfa15746388aeb16c213741df8b6f0b96095c0b2854f0a9a27742be89de961717b42f584e504ce1722575c5ed0bd6171c2e483bf04ce2d845644ae796ce29c62f485eb1a8d05e62e981789417073c1ba49d58bde17ac270c20109c1271e6ae8a108d3b2dac5e28aea8d13060c568449f8962127c3448b69080e0fe41d9840105fe16a41e78adb15ce275457b46898962127c0008f8715f5127e2588001178a13f426b8b69093e101c1fc83b308020bfc1e78b7f16222d5c4ea808e893f101c1fc84b116d20ecc5058bc5000231d427e84d70d1212fc0398b55059a141c4e38b1916162af458e849f024a337c2b5869c938f17a42f589c70c562d9a4e3ca710bd217ac1d28547138e146c4ef4a718bd217ac6a38b988d1301b458a8b5b16fa2e442508cdf0d123aac01d8a708dc71c0c28d86e29abb2f144fe4a198c522872505c4b105fe000420083f9080e28046ae8a1509fa135c1d98a0b079e28644eac3a50baa0f044ea4d5d89622da62f685e9163616725afc5ef0bd214c25aac00108160fe45e28b6906e90dbe000840b07f20dbc0eb836c80db01b418b80010a0501b65aa806d141e2cb41908ddc96ab01b45aa83231bd92d567358a0281e32c1c59e8319164d01b6078806c882f000420583f9019e2f0c1b940f181e22d445aa8b0f00020c5c06f8c351caa094c5b984070af63542078cb55065603c20bcc17916bd03c65858d5d09be2d6c25e80010ac203c40678b5680db2d545008317140e357426f8a1300021d5425e8b51141e0a64143806d082e39240f14b5596aa0ca41928a0a96ab2d445aa8a0e96a304ac2588968950312dc57749e78bde17b416a89e681e317bc2f48aef01e22b8a000c18f0001065e2f685eb09ca171a000c197157200040cb89fc94fb17b42f58b508d77176453e46a79632176458542df89360ca47bd40019e5a065c000832b15cd00060be81971e5a0004263804d15b6126c0bc8af71d6a13d42ec8ae682f317b42f482de80033cb40cb817d0bde102c2f6829b08020fe42f4812b05a612f400086a702862bec0bc86ba8d4f00042f685e915be1a9c35dc2df15ed1a9e35d8ae680032b8c3538f1f0d46131c540800114592a0663884bd1f4a2b9c56f805715010b7e12982de9e5b066c0cb8aea9e0b17b42f585c70b920efc12b868c9ddf16bc5cd4ee988ca2cf2346c68d16c125a62f785ed05aa) (ReplayFast.packedGroup 6 0x2ce45b385ed080217ac203828f15ae2aa403a8b3916ce0c7c200840717360f3c1e085d713710a3e18f8001156a12740c08059051e2e6c7c78f3d099d0a3e0008ab503020c7c26e8f0480eb000455a828f00ea2dec0c083e480eb0a3c53b817d00ea2e6c0008ab5050e0fe42f48295080e136478e8b9904aa09041ba8b2107760eac4c8877712d212ac5c48b670ad6129c2ea858f0d6a190c28e8ad286eb004c53b8001156a2e641208295050e09542f785ed07f2101c257849316ce0edc1d48776851f2d9c03a8b9b08020a3c14a840706ea2c8454c83d3078a1cec56b826d04b2266c1938a1c86eb01d41ba84e709b22e6c5bd8ad715320f1412c893d14ed0dd603a8b9b00022ad4200840706ea2dec24e83fb1f1e1a8c2ae8a9907a63ca439d8ad687f70dd45bd832b14390dd62f785ed095e02fc64c40758bda17ac2718a9907f62dec58583750b8e2b5c1df8055082201d41398f8480eb095c5b38001156a2c84254807514ed10461fd8b7b16ce138c35485ef0bda02fc50e84af064e2c821fdca1d15322d9c0008ab5005e0614025832b00e219142ae8b0b14fa2b5c12b865c87cb3b3456b43758bda17ac56a436f8026078c0ef807d1da90b664448ec7111d0b5e215863085ab111c30e42d38582188a010ca5302fe06146c6401380260084090c4150865046620a845481e30a8c756402180421224241847b05ae123416980f10fbe1bd4085810908da104404380930f5a0dd42978760822318bc01f40db844e16cc0f740258792345a010c47b091a0b4c37a845702ea03ac3e383b90b3e0b4c16c801b88560ed2009c12108ca004c06d812109ea00842138119091211ec00d828507ca3ab428a853500c61b2410c8f5102223944385401b82420b54010401380420484012838708ca006c00982d51d3628fa16ac5e906dd004e2f480131d960dba090c483023211ec16a82d302410f9600d80131d96029a036c427088e189c23340218042036c1f28702804301b408c80db090611ec16a82d30042048619c84fa804317ac00d846506de3a6c08180211cde1c62010c01300420e1c0528a3e80db036c0368489090615541f287eb0a8e2d241fd406d8912120c2aa847b08ca01b4298838702421e7c081854717260dba036c46108ba1224241855500da0dbc0818b430242040c29c4121870e1e7c72b871880db119424484830aaa04841c3806d0f3d048624484830aaa119409087eb0f76146c5c4412188ca01b208cc2d305aa0cec012c0db0a9e009408c836f0bd215d208cc1030241009606d854f004a119452a802508ca295c1b7402588c21244012801b002600840648e9b018e04642f4854c8a9f036c728879f088e153c23386270aeb0f943ce454f884e1536078879c87f72d1c1fd8e288a73008400d80c705ae0b6437185390e3e1eec0598a4e8a73146c3f58e570e6513d61c386dc86a30d446d344e1888a0f42260cda91a6606f461d4129888a119a06dc31701b604a225bc98306420cac1938dde894b112c207445b86320c7c5f841298252116a06dc0db071d127e1928bfa86df0b5c16c836e88b72ffc16a82d31bc60c746fc44178a36023a078c45b09c2036e20b82d505a603c424f80db08ca153c18c8b3681e3105c16a82d301e211942a683191671127e16a82d705a60b641fd8b2306df118422e840e825304a416a82d317da0c645fb4129864e0dba093c127025209f222dc4eb096e0f943e38ec708ad0f961f284a5096e13d422d8539093e130229cc46108c6386a22dc45b0a71153e59d846516c515367748b668a730f9425284b7098313043d1445b891a17c425b847b0b3a004c01083e5094a029427a849f08b614e42c187b3012a1bea29cce3b08ca385a22dc2d705b218fc627845b18b9130623686e8896f12dc29c84eb0852130229cc2d305b20ed2260c0250036004c01084c116b113d620b84e189c213ae2108432882f13ac2328461082d13ae1698deb160e2c141fd44e18be211ec24682d30dea115c0ba8ec70b3e0ee43e344a5870e109425244c188da1bd222bc6f502ea1dfa1fdc45f08c639ea1f2c3fb0f320f9422b44b785a60b6475443fb85a60b6425b878f084a129423283fb1d8a1e421fdc425094a105c24f8b6316ce0fea25bc46d0db912965268fde893f0e9c734441785a62c7c59083fb88ba39ea1f2c2d31cca39a42bd83a907721e421b7c2d505a60c846ed43519b8a0f2467c430f88ea11fc29a42e181a201aa14dc4b30bf23bfa0fec3b51f060eda0bcc179127e13cc4de417989e213bc4924143807a0b8202bc4e30d6d00de02180010f7a07f2000c143000200dc72a83f9080e094c1db80568287000401b8e5504a6050a0b6c175101505361e18a98828700dc1fc85e90bd6101c1db8cef028618a45b34143806e12f41fc8407076e33bc06f833502ee0d8c1b0814d065e0b4c0b681430bd217ac50c416d8bd217ac2ec86291731050e51185ef0bda050c5bf8b33092e29440c18ad119da15320a1c5eb0bd218b453b83a91ca22772036c5471725015e0bb841715c500de0a1803700ae01b4000816d16062cb416584a1096215f45328b33061e19f427e84bf09aa135c26d8b31166a2afc283856b024a1a6a0b6c16d16a2050c0a6ca7116f5050e02b8143029a2c0c7388b14829b050c0a6817900ae280a0bcc5ef0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x243a064c0ad054e18bc32e4023854e02b401187e2815b0064151868d0c7d0066008801f01460062011c2b90ed9006601182a70a663f5c31f8023082a04b400c812b003e3c5c3b380ad08a2032410281bb15ea1ce2011c1210c7e0a9c6b282a70eba008c15385e91fe23a2c2fe86011c9e106c35587c28c7f0a9c08f4023804611b47eb875080470a9c00880190046007c3ae868f16b110de2238622854f047431f8437088e1a2415382ad0dea188c395853d0aca13c4139870c8d13289431f865d090a11f4395846d0e36036438780930ca2316439083870d3a13ec2778c608c7f189c08e84378d12394431f441389de177a058c4370dfe02c420987688dff104c36f46e3883e042a35dc57b14b918a67e484668b3f106c08543138626167c13a862914ba15ec35285a91cca1fa470587488d4b111479846298626167c23e848f0b3a18a43e584210e261d5c72787028c5311f4247859d0626167c20d87130c521d9472786fe8c5311f4247859d0626167c20d8713021a347c31487028b3f11f4247859f14ba1aec3528e650f951a967328ec70f050c4e38583130842121423e80191cca3fd4525857b0a361d8c3ac87511a3e1d5c76189ef09f61c643a743138d4a1084242847d025e00640958d1f1cca04347fa857b0b0a021c28a851b03ca0a7c3bc87770dc627bc189877309f61c661ee84ef0602380a352c7cf084212140978019025639940868ff50af6021c28a851b03ca1ebc14f84251cd21e0435d8ec3048216944ec86a50f351c5657c8a408e2704c40958f488e1704743978e6f0dfd1c0e37f86f71a3e1b920b8c4a70ad60ea412086b102e11a36081868c87b709d40dd86d30d960f6c2bd848508fa04b4247812b04e61b542d186f7033e13ec34786df02d6322c2d9871287b706ec38183db023a1bc21edc2750e1606ec36584150da61a3c76386df0dca35441ed8713872a1bb2385c1bb0ded1c0e0dd827304ea1bdc08f86fb8da61b5436080db1d8e1bb452e86e48deb0ab415487128d6b07b46b841bb84ea06ea346c5eb058e3a2a0fbc5c90d1a01b20ddc011003e028c13986b5090a04b4247812b03ee1d8c3c587810c520aa41138a2d186630dc6138a2b185e1a3c12c80eb04fa1ebc62387c9037610a47eb85cd072a310c3ea844506ce0ed20fbc12d025609cc0cf817d0242004400f80a309d21bd40fb874d0f0e024c6248465187907de37d81f7072a1c0c3ae844514ba0f4c2bd85a90bb51c0e096812b01262e7c6198c37184e30bc017825901ba06dc2ed41f788fa123c09585a30eae1ddc04981f68df73b1c328874a8deb004400f80a3090a123c2e686fb0dea1c0c3ac86510f7d1c0e2d989f90bbe0f643e1811d0e411bee3a68785012630fc62383c5185d1bd6096846d0dea1d640498c37188e096461746f58b6627e42ed85df0af60f7434e87a913de1e5a34ec11d0d3a169438a46e99906325412c8c6c8dc71dd42c287ae8dbb30dc5cf817f18651aee35d87e90f0616243e546bb8d761ddc2c187808d9334fc6bc817f17c91aee2c2858d0f911ad60088019003e028c05346a78a5e0a8c4cc463f8c7e1cd2352c373060211946a646a3823a1b0234ec11d0e351a3624280191dc91a2615682af0e6919b61c384668cbb004400f80a301b235d2321ccd519a2352231fca250e0d18a604987628c0f166c72d45cb89b23dfa2e3c87b10fe16c442745bb82ea21622d5c45b17d5169e1d582e109aa0cda052c015001602922d2c42305ca3af420283b4836b06d4336458f895a3aca2bec5bf0b720eaa058c437016115d6225861c8a9f39dc2fa454d8c4e0a8430344f5888e109c31084f50c4514e6017817f009a397c0b14533807e1bc224dc49b009a060c71a8ef5181913d626e8ead0a120c52249c05d1cf10b8628484df07550126024802b05c1002673480090985124622281e6891b01043ed82fd091312e4305407f8a1601fc1a5401380261f4a241c013134d11ee009894088c3004c2d34457802628f222ac013150d08c600982308867004c4fa4411802629ea1fdc0130b750fe60098fdc87cb004c7a343bb80263a8a1abc01306ad0c5600983148757004c24940278026009a1bac2cd15b90a3e64c847f069503fe02580dd01fe0a3a14acedf00163d92147c02f1d3d065e29d8efd076905362f785e9095614c20a1c4ab0a6501d60008ab9153e05fc4fe403b807617ac2f4862a807701d459c814316ce29dc0008ab5029a2c842548319007619f46388a1d00022ad40bf8cdf15ae2c2c5cd414d802601d459c814d16f6050c0be84af0a022e6c0008ab50bde17b4200840716ce0f3c1e081970f26124c26d8ad702fe28720a1c143032f01d459c8b67064228720a1c14d16f617ac14a83bf02862b5c0ca819712563bbc4934143829a2dec1478013029a2dec1ba8b9309aa0a541df80751672000455a85ef0bda17a42f5873d125224ac78e8493173212542578b21028619c469482570b6a17445cd43758bd60dd42a3892a86eb05341478b7a852b01d414a8374828700f47558ee10286163409e4375829a2dec491828f833a2c020a6c075167210042f5840716ce0c7c1478b93029a2e6c1e783c10a8e26ea0a6c001156a05340c28a1c829b01d459c8b67063e17ac5858ad706ea172c12b814d0d190dd603a82958802101c1e8428f80ea) (q (ReplayFast.packedGroup 6 0x11b43d5862d068a017464c812d17150eb61ca844f07a50b461a986f306a605d43be8e7f0fad0b2e16582d101d60eb236cc631007d1b560d881af18351b4e25985a28da30b1c4cf437f815e0dfa366c57b17811b1e19587028d63096449e4667868a03222becae509f513262b285670a7a145464284c886a70d4c2be86db06a615f408e8e6f0e2d15f608e86b105960b34277866708ca1b1c2be8e510e6e199c31387310d620f7c1ee87230e4e1aee21086bb0be9199e358857d09de394439b85651c9a14f400f87108afb1ac436683dd07be39bc220857d1ca2109437386670dde1c241ca8701088a189c036872507691b3635882cb059a13bc196457d8afa39bc37046c3804e0bc41da46bf8b362f02358c11d0e5a39bc37c4655861a39e423a800b05f118fe2718cd28bcb0bdc17a800b1f2115f62f2810f069a15f22f2c46d0ca915f631f86b10d7e1b0c23687090bca110c2be46c386a61b0a365c28d050a0fe2363ce131bf23d9c6f146bf88da1c022bec41f0af91ac631f87b50d6211041a982d1059e0fc42f286c30f711ac61a9878d055a0b2c16683e908361e8408986b10d861ee435f86150cc20f142b0832c8d870e2c03646b186a61e342b384ef0f611a8e16283f88c7f1a8c36543538c7e1b1c1c386b10dc239443848353083a1c021a9c2cb084e189c32e86cd0136147c1a946b18d62109c31f86c7070e0b2c166846d0da2189c32e87530152024c626832f18951ac6363838708da1ed421085e305a20b3c1f884391cca1e942bd8a5d0d6118fe36383870c7e1b0c236871c8d8f1b1c31f811d0e6201b472887368da311b472887b88d9f170c54446c78d9e047436346cf8c7e04743968d1f0e451b1e31f86c70d97107438e46c79cca15ec5268a828cab0474361463f8caa0b3416786c70c4e39b405984410c7e1b4400f853d06f91b1e1568e57144a1c22360c9e91fb11afe3dc87a50d7e3eca35bc51b0bed195635186548cdb109433646b18bee1ac42c1851b0f411ac620e87b08d4f170c1ea465588821952351c42105a20b3c2f1844107e1199e2f182d1059e10841f84655943e1c0231fc441017a0b34167837e8c5b113472345cf84b214e22ddc4a9064e1bd22d3c3570025169618a811a8afb0b3c16883f0899f148c064435580b20c642678f4506a914ce10c8310891f109c2428ead0c0a09fc15084b90b9e2e12242c3610fc1120e2dd898888fb06b410b428985123a3223dc11d11c5115e120845688c315ac2ea8f1a88af1ac409e44558966142c0644011802218fa0dac01103690b8600882e0882b00442be43fb8022169a1fcc01108290dbe008836e80af004402b40138022004a1f2c01112d10f6e00884828757004423d437b802211821abc01108ad0c560088454862700441fd41f780220fe20dbc01107c904be00886b6825b00441ab412b80220c52064c0110755009e008802680ab01547af401980861bfa008c01902fa04ac096801101922c22058c3c11b610066008848f025607dc09780b104ea00646e78dd71982350c6828dc702630ea401c81b6803302c40978011090a11f4096812b003213ec18b8cc11a8635ec6828dc717d200e402a8f7706f63d9c6d840b1862600440fb83db0caa02c2097c1f7002204b4095819e81630c4c00881f707b604bc09889990a2a01bc0588e8b04a217ac31640b1802207dc1ed83131aca18bc31882c500321a9c18986f101621b02189c011025604bc0fb83db06260a8c0ee86a71ae910de2228ec286f700440fb83db037204ac5f48d430cce368a0fbc4370e920044095837b086e0c4c3a181f70e7110de00c86c6842b085421b8d8902fe304a21bc18503022f4215fc2a10b450a9e5d181bd183900860108a531a5e060c6b441f79fae1b1a008c12100220a9c0fb8630854f14cc0fbc0110625007e16284368023006400886f7003e0afc163811d0daa1c1c63e86f0803f0064395817d054e006436086f70e42004400c86c1058a1824367401180321cbc00c86f70e5605f42f4848508fa123c21380111d16040c20484030d8209cc13a82a70df61b4c06d85a30dda0ed479881f71c8d004600c8011003e0a8c15086cb01461b4c3478ec70dbe1b94369817d023a09cc15386a30b4a1bec06d86d90af61bb427785db0d7f111435f472f82421bc2395c0190dee1b1c2f4848508fa04b40958223044213f415186531d160b0c15e82c50d821b54390cccb0e0d1c7e1618250828b051458b471b885a182a30ecf5d1f9a187238cc0dd00a218ca389c2331f951c3e1978cd2836f03740db470d89aa221a385c3fd19151c0e0258f211f1d1bfe1298f928deb00c476046b9864e1ae213cc44b04f11aae1588aa288b70c8422d4129884604a2229c4231b1d10462168452827f090409f435f8516104203fc35f00fd1a762938a368d1b000454f4689824a2b12117c4ab045d092e000824a83d70ac40f5424f8002093a32ec2a3120d104614c8410836b112c04b81b50af918fe225857d0c4113d611a8578886b0e641da438381660e0a20ac62709e909462f4825085730b1414e42a78d8e09cc36a41bb883e0432064c48508fa13f2056c227048d008e29e8fce80330a9c2f480190546008c7f88e8a804702b400c82a3025e04ac31f82c3004603240f2852f057206ec2368768857311b43db41bb886a) (ReplayFast.packedGroup 6 0xf523b0c0b5016622ca3afc55f09f91d7625982548eb332345ef80d118811bbe37780068bff17fc2928c1a8eaf145480147538b1223da252c5eb09491d467ed84fc80370e5400d455f860a135c1ea43f387e6157a3a7c44b12091d3619e8339095e31d23a5c39b06cd1d261cd85c889eb0e6c27a474786720cf402084f905f913d62de84f4832f065c1db4745816602d445b401d803a267a159c29d080e0acc1e9474388ea352a3a0cb8303c1101e2038f5905391cfe195832517d91cf606583ba8c0f10ac303473987ea27ca39bc4e309ae0cf239ac54b107115d620a85748e5f185c3974733958e07ca129c25312991cc626c83d48e5f1a7420a41b586ae06d231fc44d1e1618fc1e8471f835a1c7a380cce50e011cb6176833a8e031c04437472b820a2d72394c46d135d1c9e344860a87770eec04f8026857317ac0d682b88e4711d423c847704723192390cc570e3b30240688ca28e333004602856118051c5e11b8fca8e23143c76b41bf837e23d2384d0050c451c0e05988b48e0322042c688448def1fdc3fd8d1f0ff91bae296852701910eee1dd8026817f17142de80be8c7b06b410c81dc8b4b0b0c2d2460385de29ba1ddc3bb1ccd15e60ab8f3689d73b345c08e9887070e6c2bc41bf8b1a160c4614035823206fc30181bf0c7a00d427584470c4e036437583831fa2154c29e85510dbd0e0e08c81bf0c7a13ac01a862701b2111c3758fd10a7a1bdc3288e4f11e20fac1f483828dd71bac08c46f9870e0b9419c46eb81961c04548463d823200d431e811d1cde239a31ec46d023106fe08e803582421bac090811909d600d44b280931e12035455288fa81a70aac0d181bf01a500d608882a302ea264c4f0846d1d8e27244e9852f178210442bd8591006a25fc50b8357025a19bc49d84f10bb616a45208e6f11f500d60ba899308da27245e0857b055602d42a58e4d1626158c06b81f509e213bc01a8fbe8273086474c4137826e04e431e44bb8976079237ac2e5156e322a379c4f11d1e3c942ed46f18a963c0a375ce5113c91a262958525019115c62a58e2489d713ac08c85711cde23fa2b8c11d0ae107ee27781fa8ae313ac09089e289d713ac2b886888c071bcc72886f48ae3046408e86eb0d321bdc0d686f91cfe15c415687030c0515c637c8e7f084217d42fb857b0b0614542618087144a22fc47889ef053e296c46d81e5112213bc09985708dd71bac15686f08e0f159456385da8d1313ac08c811d08421a640868e650df2032c38080870b0a1c1c4b78689128d1c1e08c811d0df239942c28421021a021c38080cb0e0e1a2430488a08e0f182445f46899fea1454732857b14b6088464b846516d913ae275811902ea264c73f89e084b71a2412d463d8c7a18ea381c271117d1c0605988ae8b6316c448046f991fa0ab437c46fb870e2a0a37cca2511f91bde73788a08deb289448046f3855e0ab448046f1883a1bc2301c2ad0c051bc651288e68ddf18cc33245998b320bea0fbc1f70e3100260fb800883f707dc0fd46ed83ee2612320c1f70c811a260fb86888c6707dc319463b83ee18ea239c1f708e51a6e0fb869a8c7b07dc31e40cd83ee0332375c46d11cd1b9e2328df08dcb089c3a346e1810e072a301c2a9119d16c647e85b1119d17ee15183f88b33003c1d043118a2a0b3208cc12110ea04642cc4167835a059c188853d015e389208cc1190c060a8c2fd8ef90d4618244184603888221dc08c82ad03721bac05dc115022602dc05d80328233180c2fd86091062046443a86270d46007c150853d0aa2154c4208ec710d61b7e75d82cc8c07207434c8876806707dc2108e69021a107406e80331f3d17ee72888788b3304743fc451385d23f62165c4e305950d4e20a8a8883ef04840fb4011889609fc14286231fc60042168c44b072a10ac2f486051d5a165c13f828500223f8431142cf89720bd2166c42b025a1812165cec3049b017422841f786a607dc72887e483ef0d4c0fb8729055a09320fbc35303ee1f3421c82cd059e0dfc228424d944a1bca0fbc353089607dc1268a41012e144c394418782b2061a126c35305a21f742fd857b049a165c2cc82ca849b17ec301824d03ee032426f83d48c0715ec1a982d10fba16442c982cb8f8a1df420d82ca8bf70d4c301853d05a21f7475d85fa8db70e6c51746038a7a0d4c16682cf0c061ca4220837c8c070d4c0fb8603075a1f12301c35305a21f74150877d0db61f5a126c6df06a60b443ee87d7089614242a8876f0c121ca4081824d0bf6180c1508fe30efa0e5436d87c48bf70d4c38d87ab08da1bca126c35305a21f7436f85510ede182439481030a2211dc243861b089617ac2fd85fd053a3f8c1ca824d0b451b7e1a981f70896188427f8729058a144e304876e83ef170c2dc851303ed1b6e20d85890595144e7688353007e1bca0fbc3530db61f1420d82d10fba1b7c1fb842d0f56043434780870ebe3b1c3be81f70362149428941f7854616fc20a81f70a56052452f46df86a60b443ee87d70db61f142df85a90dbe10541a98ec70efa0eac294852b0dc11b7e1a982d10fba3b1c3be82a10dbe15ec30585250a461b863af868f0f551b7e1a985db09e209d43a246db86a61b6c39483530b861e245ba86f28db70d4c16887dd089610ac1ca85bf0bd6040c228840f0de6))) (q (ReplayFast.packedGroup 6 0x244419583211bf51b5648986091115182e160860a8d5f09fc574467b884e14aa12ac17704a916061dc87411dba0cfa14bc2970da915367d682f71cc21c6a0d8c447051606b40d8870917090e4e21085e30725147e213854c830f10f40c3427b84f607d228ec11d0fdd06fe2c281be890735f467883c91b210a1628f889d0a3a23b20efc297050a01bc28a81df1ff90dee7f789fa84c31abc1308fec85a31d742c0413f875204fc77183e283cf0c9433d8ea107c100461ca84270bd2111436582d10ef2103c2858011082a0dec16a84df03cd0486090848282db04840b645c78242171a088c121022105e60908178807f048401f48a1824229ca032c12100c91d6e090875a909f04844274833824220ca449c1211291224609088b0911304844e7487f82422732431c12110c50f8609083e087c704841f147c182421f0243ec12112e921ee090898690f304844d048778242267243ac121134921be09089b090db0484436486b8242271242cc12111e5214609089a2908704844be48418242275a41cc12111b920c609088e8903f0484460481d8242240a3bdc1210ef5202e090894e8ff304844c647eb8242210a3f4c121131d1f9609089948fc7048440f47df824225423eec12112b51f5e09089628fab04844b347d3824224623e7c12111251f36090892e8f97048440547c9824224923e3c121127d1f16090887a8f87048443e47bf824225ea3cdc12113011e5609089be8d53048443f46a1824225aa327c121138118ce09089ac8bdf04844de458b824221622c0c1211311151609089768a3704844aa40098882002228bc8451d8e21ba1c1c53b070508fe1e886a907a506ae2e183d282bf16fc35040e9895619da05cc5ed0bde032204ec2c5170901ee21085e3021a39947fa85810b16145c28d81271cd20394074823f04fa01ec04e864f0c6606ac34d80b90a8a057a3aec1211d8e26c23a9ce7f11c10026156842100121dba331c2e50cc617e41d945858b0a22f42c188c48b0b16143a9419386c6064a39fc7950e7e26a43ae46d98db224e42c289168db3160c2c4891c837f06fc48446ad82421b6220cc419149516d6139822282eb04840ba4071862e01c22b8c5b50f35148621c854b016a1bc42b8856303e63a042b28aed070a06a424b852100b21ab40b14135826a20923ddc29f028219bc3758b168f7308640f1477f8efe1fda3dbc7fd016a22d23d6c0b30f5911ce1a2841486a7113c08185eb072a2dc42398345082a0d4c5208469155e137c096423384661692381c0b50e051ed63d383c51762335c0c18ccc8f371e6c44147ad817a20da3bfc0b511591c7e30488368d8714a4291841484131eb436141f1855607c20b9c20902e51b6e23c86da8bff040c38f42b1824225c211cc0e1047106be04f81ae84b70ac412d448f8bd217fa22bc627091d00e601c84568ed3152c3b4405b80b61dfa3d9c27f17a90e4e1c9854e8f5b041c3d647b185ca0cea3d7cab71d89141621483b707720e6417885a486db14141b647ad8852103c1a386c2889b0e5422683d11e62138c08185e916e20d140968b8b14de18fc1b3899f04fe1c6a3d5c77510d11ea679c8ec48f4b344470c83c31bfd1df62d7877c8013178c08a812700111e8e28a806f06cd1e8604a809311391dfe3418f7109b60cf22d5c2e50d8225ca25bc77f10c1127e6bc8be50306372a16fce8705bd116e4cb85ab096e116c24f479f87ea3ea2238cbe908e237321afc211041a13541af474989ca085a27bcd0f079237e2058cdc701623762252c4f709f203221a9c395020610a4252834506a508261048a4914e915de3a483d0830f002408941338266061a004c0510012042a0afc15f03e508e62bb82388f3b0254049894a85970b2c75c8a408f3716cc42a45d18e6e17422dac5af0b6a21421a9c2ef06a506be0d78e668f330d7c10746c388521b0a3cbc5e3024e1a6422080ba8ccf0dc465882ef0ccd1e5639f8bfe85030a046b04793854a0a7239fc73f0eb9180e6008911063e2fda27fcc0f1c5e060c6c242798e9e09c413c8fdb03b21562124c22904910c3e1878f0c88270e54252426d8e8204b2009c44f0a4614a4136801309fe0d5c2fc8cb882130f7420940d3821a04241f680d288e7165c30143138882044a136c5230a520c4a0fcc1f904d908a632084730dda08a4122475f8ebe140a3c6c0eb0f191e462788b0c8f1f03343ca478d8b1202b23bcc3950ef11e2e27885e10aca150c29f86ec8db7105436d47898af617823c3cae50a5613f22f0c5e1078a176a1fcc2a107f11e1621183b68c170c4c312452b854614ac256860a8f070be4006800b051d1d766f28e13064e30020a2c2a30a5605122d5c997096e16aa3a0c33f09b20ce2148c74105221d72004c0dd001118f614f863c88af129c22b47818a96158a3bfc68f103518f60a0863c82cf08640b3477d8b6623523bcc42b1fca0b4209ac13510210e4e1c983f08137026c3f747778e56009a35acdb90d6a322228fc51b0a3e22923bac095013620923b4c547116d1d163a28768828f04140a3477389563a5a299c1ad0a650fee28483fa8edf0ab4089476d84aa14544b0449b8652126a203c40709491d5e037875714851da641c80bd0ffd0f3e26c83ce8ec71d8c41c4767817a20d23b2c60910691d8e30487fe8b9f13442e747498e92) (q (ReplayFast.packedGroup 6 0x77e39f833f011506d604585030e7d06a621381088347000461a80df02f30d645b841759eda3dfc10641578602022a0a5c5710231049e00b800b0b49046e19e8603011500e62b580388107040c20780830235048622d808a803711141ca81290e4a006a069c39514b102ee34c80ba8117022c0bc8e510116217c0ba89790242152c2ad80b501a6049c4ab80d908ca2f3c64f412785561bc2069ce5101161ca442f408b824204740a5860904a2052c04581750ea6238445c8699098639947fa889b010e15ec28a80ff14b61b52045c1210c4e05d4045846d01a6087c06c823681a70944090817502960aac069815700da06a43138aff1b8e049c0d185150ac63a3c2b3854109da175c0f5827d198208ac5f48d050c76012c7d341a38c4e109c22386051d5a09fc6428cc10c4214f426e8f130aca0efc00881e708ae368a069c627088e18e416981b7006a087c6e38d05078634d46d8408b84a205d4090814b055606a431384470dae06d40ab82c105a606dc1fc853d043e205c41d85650ac6371c0d18f0301a6022c0de84ed0a3217640f88053049106d60a58121036a20ec1fc82c70c121fca0dac1210c4e3b1c42b811d00221fcc4fc8034829705d4415814b1cde22a20bcce51040e094409089c30d7605e20c3c5e3024e108473f8187038105e672889c31a3e26da0bac17902ea06d41628121088e217431383f90c46188441d853d09ba154476385630622215a0bac69902e906d6728885f02f339bc728817908f604820bcc17502961fcc0bc869911c105e60ba812102960b1422386270c46188429e84dd0aa2194436f88d882eb05d40a58e75024206d416285fb035a05d40a5817908da235c168829f05ee222c10c8e7d02821eec31a81df14d50bde1288179029604840da82c50bf623840ba846d11ae130c7fa8e651a3e021c28a857b11b23a0429e801f08ca2832168c8e1117239fc12841b59ca2052c47181799cde05d6728885f058a04840ba85fb102d05d642e814b0dae1fcc05dc441055a02ea0a5c11d0243162c0a58121012639bc06a8aa510710486090814b8222162a090c1750f2a146c2c5814b02f215140da883908da18cc2978bc102420fac1f48e40824304842c58ec710de113c081803b021a021c69683b106a60d0401a84391c8106d628d81750f2a052c0bc8545151e162a0bcc2a30242162c128846d0c6614bc5e08ec7142e15ec437812d082216443378553036a1f240bc80351c1617842d489f7148220e20a5c1750f2a146c2c582a905560ab40ab85451072113c228803f029611b431941758842162c0ba841d05a218cc2fb84290a2a153c20286e109850aee17b8e430576392a17bc2f70ba6176471e42f79c8a175471942bb8bae38ea12ec4430576184c21885a90d4a00d2128c25110b639bc46f4251823a17ba11bc6331cde047446b42078c9e04744dd88e3087a287c42f417b87ea2a6a0b9c4450c5105b63ce8b8681371e8404d87f482d72f4c1e28bb282b30254049895881ef08e43c94033887a0ab42f181c1024e044c26180f700f202cc01941579096055c73788c882af047443b414585f231dc17b4139858a3ee2087ce61097204bc1d8834505f104260ba80c081ff152c74040c3807e030608f843f0b1a10fc07f82770f96213c22880af02e60304419816d02b21cca060c7cb0f8a13c43838451018603043e287cb09e20b1c22781030af60424436841b02160ea458685a914821c54103824f126904263e58ab3077214141ed8eeb071a140c1f340ff887e163413a844f0bd605f421f884f0552043c08187c50fd6089c7638e7f10da1f0c2158109077e1b441ca83ad089a16e42df862d0c7e0e3420783b5076e16a44318f67062e1c4422a857b04ba1b8c7de80ff0e3104263e2884f0fd639fc3e18ec710da10ac2278103023216cc084858b08a204e43f1868f10c6322c4f78405073215ec0b5821f19b206742b9872d062904e63f5884f0f8a39fc08c84510b661a1c0ab81090b161f0c763886d058e05145208139015e0b1c42782a9020620cc0bd866b04a10516215865d054602bc163844f0bd6213c15481030a7a051441981f503420a7411c840f19161c420a2c44f0206030406185ff028a0dbc11b8356887f09cc138860f0d5210fc3e2859f0c1a22bc7d9460f84e21fac3e587c508a2183c2d482670b860464763886d1e46382c084857b0b160ee472a82ed05d60c547c382211611183e520853d0f963a043e2438380ba3ae211ac5bd046a3cc41c1460b9cde1f3a2e3c27f0425163635485c70c1d12ee16283570f3108ce356811103cb06b42ff82a30a5e2f0411a8233142e169c05084bb0b45052e0d685ff054614bc11980a103ca3a240a582050d3a182c317436f854606b410d823904ee2f04247821906dd0af636c89450be21b6449b858d123507e615e81f8915f00d42d48a8887db0aa4113810d07da09f23d5c1b901261eaa452c4cd1f2d21ae60e8561183d122617a87e10911210e04a8c288ef30ac476388428b3f21b42cf80eb0fd5079e1d381e68d571de420d886a8b3f167c436416d82ea09d4419884f0d5605b23bcc46d02161fe4075886a899f14a426745a7882216442d34291853e078414881dc8edb0a7c2fa85f70af61db23aec4fd0e82140a384c52d05ce3c1a1f3c00313b60f9c5e646038c06) (ReplayFast.packedGroup 6 0x2efc080832b06420c9c69c80031a6634c426c8886820304045df804b199d0406080829b1a71067e3408695062d040612f8d3709d2175c6a0822d05be34dc12f822d033e04041978d3103ce32da080cd3704be176469f85d71a8208b466784e30ada13a40cf8bbf03be12e465b802d01ba01c4322864900c21a54080831704ae0e8c780859d00da0aca116c22d177d097e5df8ccf009634dc15c8d33196e00b406e825f06560c9c69c80031a621af464084af186631fc03c80d104c214040be81950f1e04946934261977e34dc12f832b1a720c9c69880030d7a30cc15c8d33190231fc0688cb7199e350474182bf02fa065413082591a4d0afe5df8d3704be0cac2818d3884bf0ae4699825f196e0ae46998d371a72019415f42df82fa0cf2116c22d1a650ae61168bbe854311145b8419f9a6e0f740cf829b85422efa0cfcd371a72175c6a0829b077e34dc5df8d39045a333c69984e3033e17646a183d91a7e3c9c7898f9b0c4e095c1388d271dfa3c6416f8d30833f2efc1168d33077e0ae47b6819e85732efc1168d331a720ae419ecf8116110ae669b8ccf045a34cc19582b904ce349c24d82bf9a620cbc00142b9923e03e408e8894853734dc66783c31a66138c69c83bf057217646a18d3f0c6e3c4c69e82710536158469d42b99a6e333c1e18d33077e3db40cf8b090f8d0a861168d3304bf0ccc001422d9a6e0c8469b8ccf078608b400184651a8505ee0bd84e0845b013c12f8d3105420ae41168d3f1a6e0afc1d48cb6857f34dc42085d91a720cd400142b985fe34dc1d182eb062e1a446388303098a134c69c8d27066a10a4039422d85fe34dc25c82b307460c5c3488c710606131426584d31a7234f46938335085208b2159c56d06790a866a08d3707820bfc135425f85fe34dc12f8d41078209ae1ea803484bf0bfc16d833b09ae0acc018804f1a6e1a3454e838d02fa13e435c80711a7e1914324856d18e21a5406482b904be0c0c18b8d2709960e8c69e858f0b461424288842705420afc1358ef285730ae469b438d85fe0b6c19d8d371d9e34fc1d287d10d021a541c642b385fe0b6c19d8031009e34dc159867d0d021a1463886950c9a337c0388d4102fa135c76e8d3f074a0e3618b82b98786333a159c2ff05b60cec69b87d11a7e0acc0be82b8867b04242d142b9895a34dc27e8ecf1a820f0466f868b0d2a0c5c1d181091fb50ace69b87d11a7e0bfc16d83390062013c038864518e2337c6a0838d1a860d3419682dd09420e8c7958d3a852f015412c83bc84b7002c17d4239803a39fc08487f8803b115c444810901820444355842b003a095c160838d1cde20c422784510d9e02bc01a80d701061efc09382cb04e61f343c3833d00d1020e1558520803b0304088803f023e0b1c08181090ff221e411382a901821aac15185e9003a00d42d981a501e61144057808304720ae414e87bf03422bb465683ed0bce0244044825b09da161c2f0408388a2113c1638103085617a420780830e221894659834a803b113c163810308560a8c08485e9072a0a5c04182b3070209dc00e8d590f71115e40c84571cde227222bc11d0fb9115614c8e4c808b011401342f799ba33fc0f68c6c804b009417b4429832a046a1f5c7551d2a075c75843e987d60fa46e841418852216472888f9028223dc1f088f50897189c14c84c882831fdc21081411c9e227a0a0c4210312043404388f51cfe22f40a0876c8313112c44f8e5111f21fdc42c846d11ca06241f7c62701b106263fb888f08aa11b4472844b113e394447c88f70842043404380d7015e1dfc0d682c508ae0fbc2b285790311115e1628859088e112c44f888f070e1c2447a8af109e2300222ac88f0896227c72888f910b2111c3fb806908aa23dc210846d11ca10941c3866d021a3fd42fa88f5010e14540df80ff0e123a041b988ad0a7a10341a28e5d012e1cdc1a9445590b2111c225889f111e1fdc2fd81b70c4e0b1408b88cd0c3a22b41108afc88971fdc44788591ca223e434c88f7089601a41f0868f11c9112e0dc822310b2394447c869911ee189c5f4444389ea133a21fc2990acd07de0fb86451ff510de14c8e1284db0b9433183b3068a09b21f0c627088e19b2012c3e1004a38e2219c57b14ba0af2218c29907de2252214c7f708da2392208c661102107f621181fc87f30a7c0f140e381c639cc13b43e187860f046904317862e0f8216ec31705b90cb618b8c7286070c5c181408b865a022a193c32701150fbe279808a86530ca40454325864a022a034c0690115019e033808a87bf0f7c04543dd87ba022a191c32301150c86190808a863f0c7c045431d863a022a18dc31b01150c6618c808a86570cac045429989de022a124c775049105d676c8174852f0a6414b43b9889606aa008c627002107c621581f080a7014c45243ab890e1b6a0d4c1a907550ede28f810882bf112c0af43b587f204221d6c1a913a104de0918136870b10842a743818a5e123a1b7c00b0a250d4e05c843286a31eb43db4311870a0fbc1c042bf9d5a0afc302430186a20f0c1e08d0285ef383c7028d0b07aa0f1401a42d1870e0302128ccf506a20f146d7418f89ea16f41ff856e806f063c01b405f89ce017c21b42498f56257a11bc5470e6908ae3b087670ff5081e2af8fd283e3164451c41eb8eba)))) (q (q (ReplayFast.packedGroup 6 0x27e43f782d10c1a2092168c2c7076907be41080c105a220542d9822703de1472168c821018204743f7843d1cfe18344118825084e111c313865905a6119c2d4853d0ede05741688819083e0d0c1be83c707862d941f8430185361d8205ec0bd10590bbe009887c85c706b4275820c85bf202c3eb8ce90fa9004e060801302210b5e3ed8db685971fa4328880a857f055c701402b8212202c76387d708da1f743ad844d006a29fc350801300561f7a15cc503005e31a2159c5eb089e103a128c30104a10aae2128656852b09fc6b540ab81560a5214dc7031a3e02cc0a042979cde2342055c0ab06420c9c6f0429598221b9c18e8e0684f7134414b4279809a012c671422d845a378c5f683211bb508b61168327063a37e2116cbf706322ffa017c4af033a13e4017822d1b6500be0ce84b109f200bc7a08dc683c307846d342619dce37da12bc6271d7d05e62cd83b6802b11d40bc80151931050e0ef814306e109160ce830e82873ac42858142846711940ef409d8c4e0272114cdf71a6a356a0faccd7177205fc67341e59a6a37dc3124191832207920f9cceb0091079634184e0834f069c6f7832b1be5069e19483271c5d05e623b82ef0695020604083f50846022c08f40818102056e70d8deb064e302a045c63f1469004e0608013023e1144057846d01aa024c0bc40138182004c3a782730a7a159473786a702b60bfc2788311154a182a009c1a701821ab40848e6f0116004c13981e5089e08ca0f2c81f1d8e062438581e48027022c08f80c102121ab40d38451015e0354043809310163b1c3eb80130de9056e06081090d5a069c40e8451015e056c06a80930fa9022e06080351cde042435681a705820e3c0ab808b103a09340ad85b51b49022e14c815d087e0f742b285a90a2a022c29e82db07e618920d3c0c10d5a069c5e08279006a15ec2f8810904ae07d415581f283eb030435681a7178209e42bd81090f361de47378891049a1c1c27487b1053107ce05a854b1c9a148418880d704f61f941eb8244834f0304084825704c20aac05a83e901aa035c08580050a962bb42b28563092e3c0c0f981f50faa1d6c40584c7034e14e4114426181820424737889305620304049823d01aa2a9444841e5854614bc5e08a170b4d057614c83dd0bbd056e22781e4805702d41548aed0a9607cc72680d701aa158c188815b02ba125c015832300e22944323864d1dc21bb46358fbc849b093416541f98236119402981f906420c8c719423989e21c1a0fccbfd1c120cac70341e197ba0c746cb41b386420c645eb4179847221fa0b1c3b10ee104f63d284f7078a0f046844123989e2e841958c5081572fd418c8bfc80b3305c1928bf480a7304460b831f17f900f60d981ad014500e63158bfd18460f04608402f8072291c1df803900b232040b184d900a604040918c990016011c0558943005e2f5c5f08ba5176a00f42548ba9074e03741f186931d5603341718079069e0432017c4d91932002c4a18ecd077e0c9c6798d6d005e05fc74b84ad1b3e04c465d402f805e366c6798d6d1b42128c0bf825909a2015433886731dc21a7c09e84610b6e08ec6cf8569095a168a055c03909b232640238ecd00b232040b1805302f20c9c0558a890d4a078435e8cf3190e35b40fc8da083c31a941d183bf03c209843ea8101005e06f45a98d77011e33f4068817f00d633ac02a42618dba30dc6238261185d02ae029803902c601640bc84d91932002c00a8ecd02023d9c193802f07460efc6cd8d6d09460a540bf83e30d263b8409d8c6b015630e20bccecd190227ec4fe829b17f205e414a89fd13f6136464c801505663b9c211838885670d2c23b8e96852b0e5453784ad1d2d05e60bc829485372f2c5da8ba515122f9c35281f984b2207443a80bd03f21e6a02cc22d095e016401c426187c6015432d8696845b2f6c1938d9482c700e4255805989b213ea01cc05304be00e4190831917ae1af45cf8059090a0d843b98be707820e4424889cb012a046202cc0390642097c0808be106420c645eb86bd173e12bc3868be3099613ec28184db02fa2f2c09d80590cca1574553403984be2f641938d93095e3a5c1938d93095e014c0808daf02c612141d18cbd1b62140c0be84fb08fe0a6c01c8dac82c70c9c6c986bd03c213046d884650fa9014e080812300a6140c0be819504be09840b18321064e36bc1168d6f1b2612b426886bd0e1a36c461d8dab1cc611fc14d8da90982128c09d85070a7219942d6869a82c7097c1ef8bcb17b22f9c1aa85d517ae2fa45f284af0d7a1c347318b9f17c611fc0b18be105370d847b0416389a6016409184a30276141c332855d06ea16b40b1426184be135c1308bd90632221c5eb426189ae0c8419388871b25097e5ed83211b4908b66d685d51b5d014e28184d9020205f40ca822d17963d9c5eb803d09522f6c6408ba509f611dc25584ad17c22f942ea8be717d2014c0ff8be280a7048c26680530a0e19c432d86ed1e8508b60ca8327045a3d9c6b6422d845a0c9c08081231ece097c6ca41ff8c2e07fa12fc4d91cc6367c2ea8da109f612ac6cd847919022b640ca83df04be321c0be827504e63b446ce8211099a014c0f685070cb61bb44b6425f89b213ec23c8e6300762abc13985cd1dce114c16b422d864e3d9c6d141019a6e) (q (ReplayFast.packedGroup 6 0x118c002413988be001209bc45d0009049e21380048243109400241138226365c1948bdc823f0014232813682270cac1928bd6822304e4002402b82fa00aa084cdb517b60cac6d940fb858a0b42079c005084a13547a884590ab1039e6888cc3022638aa072c29f04a60eb206ac33b024103061078383041902b60fc800481231be4002c00501810226281802f09f5020e0f080830366364a041c1e103660c9c5ec403f8e863c32015c1df0eaa2c2200ecbdb1b660cac12f8a471b69004e6b6817f17ad001601f8631022211b408f85f1000a21fc595801c800b042401f8111023e004c00282a9114221ec7638851089a049c01a40058222047c1638013005600d44cf844d015e035406b80930122022400280831d8e210442887c10fae2f042bd80ad1f7a1c1c11c80e50ddd020e084877b0fca1fa4165841b1782042c2bd80e70e0e08e40fd402b885a042401f8111023e0b1c227801302060efc126802b10f61f942d9815d01060b940f880f31016024c06a80b5086a27bc158833b0436165c2fe8b8f094a2bc2079c2e503e210b408482a30de61ea43e98aad094a0cea041c1090fd20b2c3668ef0805710b4015810902223b1c08f8013108221443e085b3034a057475b80f301f6024c048808908a2033416f80af0c8e0a8c06b86f300e100ae08f8111077e093401f82c70026040c0938a93010605ec5e08eb70126224c3ea802b0b661b920bdc227021217a42fc85fd04360a740d083ed04fa021c0e587af06b20b940ab8b248107004c2f882ef010621d2093c3bf049a10e421682c7089e040c2f4812702f617e42c88597142e0d5c064809709ca2b940da83991e7e103c64582890682055c1bf41b5841210141d7836c82f70efc12682c7089e27bc168838f023505ce02e8ed28157025c2398ee6810339bc34c81ee80833514221401b80820e3c00d84650081006e0408041071e006c52e408180820e3c0b9811d0082006c138827302f602ac09b81f919de1214040867f1932008475f861f0b8a0af46ad82bb045632ba055cedf07aa02ac257850082f7099c56041738082006c13882730a06002c040813780b204bc37383291c6504be19583271be9016602c8c10810333bc24289431d7e07e47668021057a38ec610832b1c8501060208013088a05cc0bd84670b8a109464c8081001605140ef404180820f5405f811a822704c4001408b8e0202cc0df404180263b34045827104e604ac0ef8e550502006c08e84450d4a0f4c0208c99001605147d6854d0f3e27a40dc83e705b20ab4512807b855a203c03d880480833954766847509be0bec17a874f0c3e01043158d5b178208845b681011612044a095c2730a05022e76685c5079a0f2c6698c99017e030c0ef803b01160da4052408b8b86022c0ef85a902562db41398271025e3954584412b8b86022c08f84630b8a006c27a812a826b39bc0df412f88221fb2095c62b0b6a0a8c39340bf8a0600bc74b401b803600ec009844508ca02fc3528e470b8a32640058e63021f077c08780c396762cfc1958a04817f006c0098465088a02fc1e9839b04e209cc2d184b9036902fe00d80bf0bfa004c23285c51cc6030c64c81df00161532061c01b002617147318465023502fe138853a8037030c22280bf1e62391c2e28c9900160e542228f31084609c40cb801b03f902fe08e827104e607647ed8f1d017e0f540978120817f14ec2138fdb1e3a07642228ecd1932002c7c980bf07a60a041cd86d31d5902fe64c8cd31d9a109c31c8265025602fc14182a313d2088c749821302022c240898acd0b421d641958ba48227200c40287ed0a9204d205ec113061e1fd405e883d10ca332c138884c822721a409b8865017a20f416083b510ce0c3c3fa8699022600cc08c413790d202f441e830f0fea213443289f90232044c43383b5058a182441641138182347c35d8860817b02f47638860817b0304432830f0fea0ab473f886704ba21a422386270022046406d8a21109a196416985c10a7a158c28a80bd0aa20b32086cd0d078a384207ace33148e381a077c271109102de060811d03de044c06086270ffe0c7434788690e0a111408688490f1a089c4398c8f1e620a642d48565088214fc33c85db0a86396407780f50afe1bb405b81370c82090a086c0c10c4e1a3c43484270c0e21cc20d810d010e0cf428a83ad08ca0d0e1b9879f06e20ffc1a2805709c10cf674782751021044e0f780c1063a1114347833d023a044c434801110c23b1c41e8eaf0a2a3a3c13a880682270304154866d0532112c2b285670ffe150c29f851508823afc75781131cb215ec42480ef01ea02dc2ed8fbd0b5a04da19ec68f0182111419e811d06861a644424343818219b414c86990aca1ff429e86091fa220da19ec0c110ce347c35d84b6863b2154060869910a61a3c42683e1089507be0608821063a07bc40d8343104a189c19e4343861e1fbc6658ec7102a09c440941ef83de04641a18e5110490d0e060801106950c7606081ef02320d0c40d831d06971aec411434390420c7419ecd1f10450c760f7811910420c7440d80c11d8e204c75785151d1e09d4400431d8182047400887ef04ba2092168c57d005e140a0f7c82103de208c18787ef030f0ab468f818683df07bc40982d104e22052187c11d01810b4641081ef1026) (ReplayFast.packedGroup 6 0x31606280d11bc9034e45d8ec70281034618c8dfa818b08cc18f83251bb5030e26c8088810b01ac23a84af06720222035c06b07a902063fd8081110101ae26b827509f9015e1ca82cb00d60bb410984b903c207e41668305060e02e410d805709160ec41a483db004e065c389806d1e0101ae1ca82cb042602140fc803b00d607f416680c3001a002c14783b0810b0e540fc8c8f04260b2c01d806b05e23cc416684e3021d01fe220876e80df04840838e8480d707e404480bf079d0116422883f1a3e211a020c395059500ae02080e7008200ec06981df0236030c1ad82a11f5a002c64c804103be00ac01d80d301860d6c1508fad005212d408d81f906ce0e6c17080df02423b9c0d284bf09ce0424022852f0bf2088c10f817d03d2000c0358c0717562edc0988bfe80d709e403586450aba05846bf832b1b0101160ef80df0c56167463187d90e02301c70f832b1c2d01060fc80d30242069408e81db0082077c08d80e906b612d41b582e9060e051c05c8027020e0d9c773839b01920b8428680850196025c315404183b600ac0fc80d30242069428a84ab0ebe06740cd80b904e609d40378041059a0f542bb86c30c321cbc20a850d01ed010628a806f095602e46478f67060e01042678dcf0e0236ea020c12103f20e6c38b840f068e01fc022402b81a6048408e851503f203142f4806d0a4614a4020802b0ebe067403780e703b612942bb839b060e103c769807f16d900ae02081f901a604840d280c50bf2084c300852f0bd204740ef811b06b60dac015815504ee05f4074854d01863b9c30f8d550e42048c0a680d11756000c60385d502e103a608d81df0bd207e40ed82e9060e133c77d874a808307e40698121034a03142fc82130a5e006c0ed80408057034c0ef835b023607e409081a5018a17e4297827504e20b4c1118683005605ea062c1f901a604840d2811d0a2a18ac2f5815902ee03140be806301d205b413881df023604d41ad84b502c60b8406f8ee7063505de0fc80d302420b5410d83951d8a084c7f28c8f032e09d42718f8705e2043a062c1f901a604840d2862b02b217ac08e80c504ea09c40b681df023604d41ad84b505c2037c0618ee70b3a0c6a0b6c4ab0ebd03160fc80d3024206943158159023a145429d80e904e603142558195033a066c037816d0c321cbc20a82a5068a1434203416d895607e409081a50c5605641ea84d91ece1bac04484bb02860c1c7538101060236cc6338c6d0262324a0acc1f9122903160ef836b096a0d6c08d81f90242069431582e1026a3eb40618573018a0c046aa814d993a0cac5d341358236077c25a82e1024207e42f5835b0e560dac0ed830705d20324013848b0a1a02142b980ca81d307e413b801b0d4e08d43a78f1105c20b9c0ef407b80f61fb2069c11d03f2034c093806d034a17e4300821301d2075424684b505fa00340ed8207026a1a240e4839b09ea0f440c8821d0c3e0e041468a31042e08dc5a34135823a034c0ea820703f2049c0d286010bf2084c07481db096a0bf40148177091a01b411182450a6a05f41398275090e172430f8135029a056462a8e51049105660ac8255000505660ac895d0b1205b212acc4f094e09546128b9d185a1b1c6154255875209044c5414d812a210c6aa8003029a3152103c1f9024e069430085f9042603a40ed84b505fa1234103861f16da04d2103c51500de12d417e800d03f2049c0d2868907360e020edc55f19c1075606981f9024e069430085f9042603a40ef82071e1a066c0ce8f0d02fa07e409381a50bf205ee6dd81011b6632fc0988cf6829b04c46184135817a1a3c0f740e9824e12240ef80e7811202fc39840d383f21d0c07380890186077c3f081e101a5039e3a1811d01ce077c08d84b5060e02e4298850b01d209d41388683026a078410d82ed09163b9a09ac537053e12d4298850d0cee076c17e855704aa187c144822081d3039c0ef84b50a62143433b8743017214dc08e85150c96084c17e861f01d205340ea8219026a09dc15e806304c505362e38556826b075410c827704c61d3c3158b9681d3047407381df096a192c10982fd0c3e19dc0748701063a152c71340e9860204d465040e78e8614dc08e84ab029a03a4786853104e609d40cd819d032a121c285864b0eae36fc109817d02f618ac25d80cb01ce3b9c3a38b6d0675039e065821301ce145c11586e9052d039e065833b1b660a6c07385d519410cee35a831d905e3b1c413431b8fb2318a187c1f9076108ce6f18df90636384a002c23300090bbe1a1800485bf1bec00242ab8556001212bc25700090b6633d8004813b02740024143828600120c8c19100090b56550800485a70fac00242cd89c200120fec1fd00090b2e754800485430a8400242bd88660012158c3ef0009017e02f800485533ac4002429d9d2a0012141c785000909f67d1800484cb19b40024145828a0012008c0110009097e3848004836306c4002425d8bf60012129c6cb0009090e16a800484731a8c00242278d76001210dc6a50009007e00f8004825304a4002406d80da0012109ca5d000908365348004841333bc00241b7836e00120fdcf07000907e6222800483c3108c00241d9888e00120e5c627000906d62248004823b047400241b3870e00120d2c46700090686232800482f7))) (q (q (ReplayFast.packedGroup 6 0x5f427e80338abe043a014c00902fa140a009c00902fa06cc28140098002046c0d980ac800300a400084e702fa0024009803303660f9a014c009008a0b9c0be8013006600040d98121019205441a2803d00520dca022c009002605f410b803389b20cc478681fa802700240d98013000200cc0be8223028a040201ec17d04462c22009c00909b200cc000817d002613f2014c02b1ed9004e19881b30d8206cc25684ab06620fcc14e8739041a00f41a3849501460efc1a6817d0052088c08089350d92004c1d2819f065900f60be8f6d0d063e84111803d035618aa01ec1cb0e363c5408e87b28067000400481b3024205f4071811f09b21bac39c8459041a032416c80331eda1a0c1dc862a806706cc1068739013e02840198307004e0b640be862b07720e7413b4033895a0b7c16c81b3041a0a74205840d014206e40438fd9006a005c315808b049a186c079803d0182074c0e3822502d609c40b78701008a091c37b803301d621c20b7c2df010e05ba0b5c723047605ac0b7c17d159e39bc0c4416b959e05ba045c5cb05b212b40be862b049a0494117808a824b088416280cc823f038c10b800881c7048400481b30142027c173833106ba02e40008f6d07cd02e60fc8ce1060e02e43bb4001801204840be8001024a0ba43aa80e306ba027c08f81f9060e1dda08fc17d024a1d540718bc306d6002408f801917820b9401b800102d63b0c00b83a102ca07641bd836882d706cc26f8db681c705f4092875500120b9c0d98151060a0c240714151824203243758bee81c705f409287550012047c00c8bc11caa0ba4172803703663b0c75c8d4f023a038c067824b02a206bc08b81658c5611c20a8c23b018e08441498b6d04560d4424f858302dd038e090879f0cae038c013412582fa00240d981df023f06cc09084d9066212c4064834508b2075c154407583a2073c0fd400d81921a740a840098012030c08f400982fa3e140be800d0012137c1168075024a12f406f8a090ccd01d633f800b1a6a01d41048f95042501d61b18e7102fa3b3432981650446253414f828104ed00260068ecd00ea00243d382291bee00d40fa832b02d606043da8bc684533b340be865306c60d841ac82230d5e03344a6870f08ea0a1c15082fb023a187a004c075001a05f40008209097a010c72a81510d3a0324271821b092605f47668221019a08a4088828d058604dc01a86bf06b20ec411d83a303420aec004843b1f660ad414b814a80eb00340be812100ea049425e80431caa054406f8a090d7e199c55884e3034a0884088862a824b3b341f3407582fa3b3406783e6801b00341b08108801b01d46db82db001a06846ea40759d9a01d425e8b0880eb19fc00580171a6a07e4766807505f604941bd8b70845b12d417040b5867208b2059c0b30169087612b825d0a69085e0d981de842b04744068a3b1129081e0b084e5019209c465941ff834231220f9c1cb03e507d63d381f5078a30546c5817f1acd07f63158f330bfa2532086c10d1c0d07ce05f82b9048503a614c83dd01d105ee0658dc302f6324204dc53701360a1462941ed88f233ea045c26901161b220f4c933012a20420eac09511dd072616c87511781069e093852b0445068e0f08594801327b4004890a832b07841c240b5816a22aa0c8c12106e505ee1ee822a82ef07e411f416f828200244384161872e15b4141414597b606146da413583be06cc08f4113843e044a08fc11f03bd04961a2834701920c2c01340f783f20692066c22308fa088203cc7650ff5019e17381fa802b005402680670642385200ac015009a37f2033cc03009b005402681a11c1a0c8471b404d8342307200ac00d002a300c1938e14802b06840068c1d064e38da006c00d002a058409a8ecd028a05bc6c48125009a05dc0be8067042a372406f80191786084c6638c5f061a124c69a8df7097e346c65580f7011e096406e8079019905de7668d89168638bc70e8165011e05dc01a83c51a3505de1df8d1b04b201543398f0f1fda331a0b7cf67028b00540618df2801b00540b08b43001a0e2c6f3400d8caa07e40a2800d00163264147847505ea0ec4109416196d62c4425783e4826b00545f98c13095e136409a816f05f104d62578a111686291c76d800b05f60a841ac8c02802b2d0c274801517e628446078c03026a30645d6817102ca3b340478bd102c20efc0fc81a3042a1ac45dd417189720b3c17c800d00161954147830e826b300c5088b43026a023c0b6c16509c637dc64c800b02890596090835904c104d66078c0309d22d0c7668bd102c20efc0fc81a3042a04d45dd4161806a0f145dd41358ba604d200ac161065613a470a80150e7613fc39d8d851bee19542498d15011e0d8c653805503e6316a00ac32b1c2a2d5c5a181f90346357c0c2816503c20e542078359002a1e0a0b2c5e51d9a36141df8b57168604841ac8ee7011e345412c80550ce63c3c7f68cc482c739e4186847504b5058627481a682ab386c60583211c0105361508492828f04e470d41358ad609ea098cecd05c504be2f483b10c09016602c812f1c660ca46f84113822636646e0832717bd03160628232821f094401a410783b203ea07bcd89195607b471f40e99b0638c40f68ca4819b0334338816481a307e420283f707fe143c1e881ff0349) (ReplayFast.packedGroup 6 0x21243ff804301620064441804d016e02ec0d088830532015c08c80db07ba21540958e12817704840d982e50e7209b205bc04d0a2a14a4291843f03660b943a081f101910066014801881631e5c44240ab8ffe02c43ff804d1aa6220c28a8e8f102209bc42a89f90c0e00d2026ce51023a21cc02680bb104a10644428883016e006c0198ec70156204205dc873009a106c05d80d9178214bc0d081c300fd02ee3ff80b1910a1c1405d404d9ca2047408c87ff10e627e40268854815709bc424401984ca0062051c02905320b441ee81e5057d022e0d98036810b07840cb407f82420bba03ac32f02e101ce0d9836e80d706cc0a74065866e031202fc3970345016e0f0841280b3040c159405582421162029c12701e1013e0f083b2809339bc05d404583c20e4a021c2ad055e1ffa014c1b503b200a472887ff008a010c23688ee808b04dc0a34043836a00a40ec890b03f200d41fe83dd07b2322c0a040298092010c0ec8029046e1852021c1b503b200a4156842f0e8a0452014c1d91cae01244418049008602f40148e5703b207e401a842f07fa27e442a827110923b1c439876f0376059c0f484f10f120a0a021c029009201140fc81d91cae00d420184010086197c4fc8854808721cc76388488053395c0ec8049036a07e401a882500fe1a3c07c80bd10aa010c3858029009b3b1c0774049885e287a022c70b008704e400c403d9c260684719403b901a00e64078d1f101100de0d08018806706cc006402991f239bc4394021942e057c0ac80c8803300640aa815b0066386c711832b1815006601d8019004201640148b63182238cc1918e07006e38f41c5835906c20d8c766804d18ba361c0c180550ce219d47708f1f027601246b18ca9029a082201bcc110646381c5b1803880530084014803700a60cac1908e08806f00dc02c8039807605b201bca1b06562de2014c02100b2006401b83c5006a07e41ea8f31041212140c9804d005239840058ecd0cfe00e44358c1680730cac6b48c611b1a128c0de85ce805300dc1e282bb005100de611832b1c8900a6014832b18422f245d782a7027d00a67218d6918c233240de813e804300a401b80e7006a008405f8e3c806f00a400c83c301ce00d2014c0c301ce02fc08680348033344c00c81b30052347401b80c31a1900de689801903662ef41908d18805334646898019036600f200ccbbd1a3200e468e8d13005203546868cb5005a00dc0228cdb041212f402182d50032348c24c85d914a205f40c18153040e33c200cc0391a3a344c014803701aa011466d820902c20b540218137196a346454a8a9900323e541d88f9b04e633c42e68cb306ee137476b82f6808b00e468e8d13005200dc65a802d1a1a013c2628d19008a2a5c24e818507ae01c42ec864513fe348c6388cf106060efc7cd40459a3200e468e803d86562ef201ccbbd1a260e2c6828d13066a341c68c8333033a00e401b84d71d9e348c3e883a50d021a540f684fd062e12c41df8cdb0b9a05fc1338cf0806f00dc68640399a260cd46838031066634340278d190d7201c469186451d9e31c466f8d24806f34941ea8021006900ce76d8a47001604a44a14029977a00cc1978d071a3200a41df81e7196900a60148d2509c62ef41978d071a323db47618cf1008e060c2358cb480670cac68c4029866634741978d071a32175c68c8065196900861e483c11a310036000847902fa07b408d81eb05d200340108b090242017c7b686830f7a063a010c00108f205f40f582e903da046c2f68487090204841108223035a008403682a3178203642aa859303fa0d7404f80b91eda3dfc329826304ed0086000847902fa07ac17481ed0236048401480f71eda0082014c12102fa088400081ed023617b423c862b02720f9c7b687bd040202aa006c00108f205f40f582e9090e12043aa8e55005208847e38a09038a06a4558800d1cba0992014c00108f205f40f58e550eaa07b408d803705d2120437f8bc102ca07641d582651efe31e40be800103da046c23c81eb006e120472a8755178205941d58f7f05263bb4115400d88f2048403a8a09019e073472a8373081a29aa004c1d90fcd00060008029036602d401481b30002046c004817d1caa09c40008009097a05f43aa8029001a00e40d981511caa021401e84db09ae135401980cd06be2db411b814b1ba500ce00080290366048408e8009097a05f43aa800d0072054472a8085007a0b2401980cf156206940728e5c807b00d426d84d709aa05f40928250807300a4004817d1caa12f40d980011412046c03580351f0e0942019c2c5001205f472a8271097a00a40d98001006600d42e8825080673e1c1ea400d805200240be87551caa010c25e81b3023a00040658271035a046c02d8039007a0664022820b001a1cdc019404582fa1d34107403d835a04841b983f9081a080c1274039805206cc08e80cb001205f43aa8e5504e2016c000811b019e1bac015852f09aa1cdc01a8e991cba02c2009c1b103c608841ab801e801300240008013005200f409080f7006a09940ec80b5095e05f427e807309ae011411180d90072190c0bf8482808b05f405a84af00e62bd201ec001005202440048013016a12bc0be8f870e9a00f405a84af02fa3e1c1108223022218ac0e48085027a00d201ec0b5095e)) (q (ReplayFast.packedGroup 6 0x7bc00e80210ffa008c14f8025006a09c442986e304ea203c27880270aca003c29e8e890222002c2d488710bb615ec1094027906e0014110880f052213c4099402593f209c4429402380421ff438f8021108e1ff47638871000a02f437182ad0376023404c86fd0d1e07bc011807b09e2159429e81110b5202142ed8395048204640c581c113ee057402581f6804717ac00282730432214c3ab89f9006a084c020805b00ae3bf403a84688043001420e80bc803b001404381bb0179005627880e5001f14542b3400b8052203c11084f1161a008c2b24005800a003c02681ef036601b400a811900161a6400e89f910a500760268005036601b400781ef023a00cc34c8273101d002e0268005001e06cc036811d0102002c17287fd002f347c0a04015800a013408e800b05ca06cc03686f7000a06cc015804d00da003c0f7800b05ce1a64010871e8017003c026800503de06cc036800b0286021c02b8699159e21c2005c00f009a00140d9806d0d82050a002c08b023a00a409081a5000a015c08c800f009a00140058015058a186c10f817b0a9620dc41a81870fe10056026800f000a002c08c80a30101002e014812104a601b40e5800b06c20d64097400b83e604d2002c00b01ce0064002800f009a002c0f7801701ce037c045802b0212000c00a821f037a057c09189e91931005e00580e70159002e014800f009a002c00b81e5058a058c0894017809a003c056800b8052291c00b800b01f6087c041400b805217ac09084af128620a408385990016087c05386690039005e2408088801f00bc0138025002e058c0148025002e037c01b804d003200e4007800b01420bcc0bb807d0c4a1abc1b0802a8073009400b8037009a009c15880c31d9a0bec7d6847519a611440458db7024a1bdc10c82750e02399438f4037809a005c01382b10032009430d8d350cfe002c0ac8001005e0bec2378131043200ea017c027002e00640618004804f01340128017015a00a428182d10336067413f828b03ba0a544148365016900960148017009a00940138f31148e140c168827f0516066c0ce81dd052a0d941b580b4804f00a40268017004a086c0568ecd092609340f28d3505820b1408c807901d20ada012c017004a00dc02b4025802e02fc6fb80ac802f005c17281b3004a0b7c02785270a5a0e5c3a080c8804b00bc34e81b3002e0b940128741004e0322017c1b3002e0b94012804d03be03cc1ab8027872e322a012c4ad067d005e0148265009a17ac0908027002e1cac1ff872f05ce00a400b804d004e00942f581210e560ffc2dc80010d3a06cc15881b9023a0e740ef84a500f5005e017825f0366005c0a88025009a046401382b1023a31ec37b805d058a06b43a48110802f009c00b81b309023b0c08d8027004a013408c82b103da047463d86f700ba0b14764402f8052009c00b8105009a06cc2f5802f09020e7c7618369016900be014804d004e005c08281b30bd600bc1b48fd8805f0464012869d004e013415880e1007200bc16282c700ba1bda017c029004a009c082804d0bd6071c572802e807306cc06486eb05ce1ce2017c1b305ae0cfa012c029004e005c0828265009a06cc2f581210c2e186c01c804902323ae401280e1038e0942012c029004e005c090804d0bd606cc13286170072012475c82b10c3600bc0828fe306d2019457280f3094a2aac76e87010049012601480d10e550096014804d04ca185c00b81191d72009201cc029009a17ac158802704ca185c30d802f0366097c0a88ae509be046a017c18d148a2aac29d4027809a0ac40d98049005e009c1b8825f18de14541fd80ab0319009e014811d009a0994017861b0c2e012415881b30142027c0138abb006602d408c80b11eda06b4060821900720852017c11d005201342f5805900de01240d982b10066077c0318027016e00bc01d4063836601cc050802b06e10166014804904ca06cc02684050e720aa429680a1013e01f40138a41016d01260148265009a0b9c1748063009201f404b8a41016e1cf2024c02900c601241ad82e905ce01342f5812100b201bc05b802680c700a402682b100920d6c28a81b30bd6048403b80b900b20d9c3d18063043200ac3f6880f101a061c08c40b985ce013403b80490a2a0ac420480ab846202aa03bc029009a099430b804906b6149c0908559031a137c03b80b9019501f63978fc480930ba417381b30092047405b8027077601f415540b7809a02dc08880b0816f00a4026803305621bdc13286190e5e046402e80b7101e061c40640b7835a05a410c820e80bb0134158805c809300a417482e704ca06cc02681210c2e0124243847f0a1e285c0a8809f004e02dc05880b980b20f541d040b1809a0ac455d80b1023102de02682b105ce06cc0a8809f05d204847b380b902320934058c6f700bb07043d6818704550126014804d04ca186c17481b30162137c2ac80b7009205cc02e8ea70321012601480b1009a0ba4132861b09be156405b8033035a0ac41dd830702ea086437b86c50092203a05bc24d062a267a058c077023a02c203bc029009a099430d82e903660eec014811b0e9a2b942ac81ad043201da058c1b31ffe02c47538ed3032102c6014804d04ca185c55d8251023102ae05588711d8e211a055c7010be5013608e8e510156) (ReplayFast.packedGroup 6 0x4740058023000e050420d80010006013422b40038046001c002800303960004151825d0472045c0318c9715c2034a003c023000a000c0e580010016001c1518053047214543c088aa800f008c001800502f2000400588bb0022072c22b80a9005e008402888ab04e60b1404e801f0aa601ba001c023001e002400b800f00460004001838b0012108400286990016003473f845705d622ec14f805f0342065426185f7075e021c28a8a5b0025000e007802303c200242108001000a006402b80350d32002c0068e7f08ae0bac45d8439008a06541a084c30bee10241d780870a2a09c452d8007111a16cc27880ff1d02000c455853d06f23e1c0218dfa801b289c004c0090003003400a82e5145200041cb82ca8003008c1728005036601b4000889700d601543a08032802b008c002800d0366050400a802b0036021c567401b8366019c01c4015801e008c0a08005001a06cc036803507b200540df853b1c2d005601a800f004605041ec801504e2003c0118005001a06cc03688d30b66177c13a84f1112d00560078023002d003604580188013008c00588ec800f008c00588ca800b001400381b31ca2008c01b40078046003c0028e510532115445b8007006a0f740ab81a101e9001e0078023000e16a400d821b11aa05043c68acf07be01044638087007a229c31e8502800b39440078023001200d402b802b02823b1c5678d1f118e021c002890d00fe0eb2004c00f0046001c00c83bf0b5e01cc00588ef00b218ac01d81411d8e09c4463400380063862003c023000e1da4011800f001a002c477800912020054463801d0282106c56780410216021c453863d0f22009200ec023044e181c4864015804600244808ec7003a0502006c547000f008c00682af000d00360118611000f002c00388ee8013008c007815d00b218ac01d814100820f6445386cd0bb9001e00780230aca13a42788299113206cc035811b02820bfc5678ec700820c4404388c7114e18f43a24003801e005408e800700da000c2eb85b3001214f42b240098046002401488d28007008c007800700da00541ec811d028200641df8c0900060034013834d05ca02443a08de900620b74342864d00e2011c7614027804e06746de4027804600fc44b84171119003600c817d001a36f41108111040a154c3a6804f014a3b0a001c023001e00541ec811d028200640f08c09169a001c036806b03be388417685d91a22330c71583af0092000a003c023001e00541ec811d028200640f080270c5600ec02d8c0900ba077c71082ed0bb234446618e2b1e66000e047800702fa061437f8002800f008c06e802d0096006403886470c8a1acc770806101da03f47de8007027606e40548c5680bb008c007801507b204740a0801903c2009c315803b00b630240328d111ece012c2c08de902fa066c2dd800280b7003c01185af006d005608e8e51006a016c0118b4d003201a4036807502be0444162855100ae00ac55d805d00ee3ffc0638ea7002a0aac04d405d8046015c0a0805d159d01de011800f0b0a14ec7154075801e008c0658ca306a2015c00b406980d2032c3a28ca280d3003c01180570282106c6de8e2d0c56013403488a71c420864278889880d300640ce81db00d1016e00780231ca200d400c85d70baa01d402d876900ae050420d804d00163b1c56788a711de231c043800d0c7a226202dc53d00da044400780cb00ae016c64e8ca10ed614ec13a8edc80eb003c2eb85648033006406180bf00c90066007801900ae01d200cc00f004604740a083df003101d601a83dd003101ce011800f0efa16c2037ccb314c604b410e4037801623ba017c02f006e115a01cc02b03221e7c1a28415007100f60078299007901a60d384fc80ab06cc00e85aa807701640d982e501761d040f884ce806706cc25286eb00a900a600785d51cc9006621b800f823a003a00ac9f102920d4a007c02300d23944485806f1212108400781b31452050400a822b019617d408583a9193500560348e51121601bc48486991146003c51481411d8e230c14f8e91043200cc44a400f80d23944485806f12121a644518019034200a4084800f0432225421880151801003e728890b00d200640d080290456032c0078c9d0656326a014c2b90052041c08b803b116501be0e5801880d3008c00588ea804b008c0124065827a09aa002c1d50009018e059800480bb1c74002405b85360012014c02905a10166014826480a308f4002404f8e420012026ce4f000901260148a58808700a42b940418ca2001201dcef7000900e601483d2806f024c002402f812a0012013c029034900967288898804739bc0024021844607fc61e401d8116015a00ac005006601a2007c0d70009002e2368005823a001400588831cae1fea002c11d001e001405e800b083a2202005c11d002a002c0218f3a802b002c00280bd003a1a3c0f7802300420094424863d002a2042012c00b000a02f43ff86e3008606ec046868f03de00843828ec710e611041898e5900a202bc3208025023227e442a85330f162042012c02900ae0104723832f0715008e00280bd083e1adc44240218016008472b87628043002c72887fe8017002c007c1cb000a02f434781ef00a60a8c13e85250a2a12cc11c81b70ac614f42ba854b056d002e00280bd0d1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25867 : (runProg 6 (evenMask 217) (s25867,get4 s25867 0) p25867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h39 h40 h56 h64 h72 h76 h80 h92 h96 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s25867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4784 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,(R Z5992 u68 68),Z1181,Z1181⟩,⟨(R u109 Z2320 109),(R (R Z6857 u40 40) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R (R Z7775 u40 40) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4901 u72 72) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),(R (R Z6248 u24 24) u75 75),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z7087 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩,⟨⟨(R Z536 u12 12),Z5302,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u39 Z1770 39),(R (R Z6492 u24 24) u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2678 u124 124),(R (R Z7340 u24 24) u75 75),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z4043 u72 72)⟩,⟨⟨Z993,(R Z5578 u124 124),Z993,Z993⟩,⟨(R (R (R u39 Z2000 39) u40 40) u167 167),Z6682,(R (R (R u39 Z2000 39) u40 40) u167 167),(R (R (R u39 Z2000 39) u40 40) u167 167)⟩,⟨Z2953,(R Z7606 u40 40),Z2953,Z2953⟩,(R Z4458 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4810 u72 72) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z6034 u74 74),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3260,(R Z7806 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z292,Z5216,Z292,Z292⟩,⟨(R u93 Z1533 93),Z6362,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7149 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3774⟩,⟨⟨Z830,Z5375,Z830,Z830⟩,⟨Z1827,(R Z6568 u64 64),Z1827,Z1827⟩,⟨Z2759,(R Z7395 u75 75),Z2759,Z2759⟩,Z4226⟩,⟨⟨Z1042,Z5675,Z1042,Z1042⟩,⟨Z2133,(R (R Z6723 u40 40) u68 68),Z2133,Z2133⟩,⟨(R Z2995 u124 124),(R Z7650 u24 24),(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4832 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R Z6102 u74 74),Z1327,Z1327⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6976 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3327,Z7835,Z3327,Z3327⟩⟩,⟨⟨Z340,Z5242,Z340,Z340⟩,⟨(R u93 Z1592 93),(R Z6418 u40 40),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3982 u72 72)⟩,⟨⟨Z920,Z5410,Z920,Z920⟩,⟨Z1871,(R Z6608 u40 40),Z1871,Z1871⟩,⟨(R u56 Z2791 56),(R Z7510 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z4280⟩,⟨⟨(R (R (R Z1117 u24 24) u30 30) u150 150),Z5782,(R (R (R Z1117 u24 24) u30 30) u150 150),(R (R (R Z1117 u24 24) u30 30) u150 150)⟩,⟨Z2197,(R (R Z6798 u40 40) u68 68),Z2197,Z2197⟩,⟨Z3043,(R (R Z7667 u24 24) u108 108),Z3043,Z3043⟩,Z4653⟩⟩,⟨⟨⟨Z147,(R Z4869 u72 72),Z147,Z147⟩,⟨(R u92 Z1390 92),(R (R Z6188 u24 24) u74 74),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u80 Z2476 80),(R Z7026 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3428⟩,⟨⟨(R u65 Z452 65),Z5275,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1736,(R (R Z6462 u24 24) u40 40),Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R Z7323 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4015 u72 72)⟩,⟨⟨Z959,Z5488,Z959,Z959⟩,⟨Z1962,(R Z6646 u108 108),Z1962,Z1962⟩,⟨(R u56 Z2841 56),(R Z7550 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4352⟩,⟨⟨Z1144,(R Z5854 u124 124),Z1144,Z1144⟩,⟨(R Z2264 u12 12),(R (R Z6824 u24 24) u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R (R Z3078 u28 28) u64 64) u188 188),(R Z7740 u64 64),(R (R (R Z3078 u28 28) u64 64) u188 188),(R (R (R Z3078 u28 28) u64 64) u188 188)⟩,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4792 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R (R Z6002 u68 68) u108 108),Z1193,Z1193⟩,⟨(R u109 Z2324 109),(R (R Z6861 u40 40) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,(R Z7786 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z249 14),Z5195,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1489 93),(R Z6270 u75 75),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩,⟨⟨(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142),(R Z5310 u124 124),(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30) u142 142)⟩,⟨Z1801,(R Z6542 u108 108),Z1801,Z1801⟩,⟨(R u113 Z2708 113),(R (R Z7362 u40 40) u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4047 u72 72)⟩,⟨⟨(R (R (R Z1014 u24 24) u28 28) u148 148),Z5612,(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R (R Z1014 u24 24) u28 28) u148 148)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6688 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2962,Z7618,Z2962,Z2962⟩,Z4495⟩⟩,⟨⟨⟨Z35,(R Z4814 u72 72),Z35,Z35⟩,⟨(R u29 Z1261 29),(R Z6054 u24 24),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2360 109),(R (R Z6909 u40 40) u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7814 u40 40) u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5225,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z6372 u40 40),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2532 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5380,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,(R Z6576 u108 108),Z1834,Z1834⟩,⟨Z2777,(R Z7493 u40 40),Z2777,Z2777⟩,Z4235⟩,⟨⟨(R u29 Z1057 29),Z5701,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2152,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2152,Z2152⟩,⟨Z2999,(R Z7655 u24 24),Z2999,Z2999⟩,Z4602⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4837 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1333 u28 28) u30 30) u154 154),(R Z6138 u40 40),(R (R (R Z1333 u28 28) u30 30) u154 154),(R (R (R Z1333 u28 28) u30 30) u154 154)⟩,⟨(R u109 Z2412 109),(R (R Z6981 u24 24) u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5248,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1604 u96 96),Z6428,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2586 49),(R (R Z7282 u64 64) u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3988 u72 72)⟩,⟨⟨Z927,Z5426,Z927,Z927⟩,⟨(R u109 Z1917 109),(R Z6616 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),(R Z7532 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4306⟩,⟨⟨Z1125,Z5802,Z1125,Z1125⟩,⟨Z2209,(R (R Z6805 u64 64) u68 68),Z2209,Z2209⟩,⟨(R Z3047 u124 124),(R Z7673 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4662 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4875 u72 72),Z160,Z160⟩,⟨Z1401,(R (R Z6206 u74 74) u108 108),Z1401,Z1401⟩,⟨(R u49 Z2490 49),(R Z7054 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩,⟨⟨(R u14 Z476 14),Z5280,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1751,(R Z6470 u24 24),Z1751,Z1751⟩,⟨Z2628,(R Z7327 u75 75),Z2628,Z2628⟩,(R Z4024 u72 72)⟩,⟨⟨Z968,Z5501,Z968,Z968⟩,⟨Z1968,Z6655,Z1968,Z1968⟩,⟨Z2893,(R Z7556 u64 64),Z2893,Z2893⟩,Z4386⟩,⟨⟨Z1148,(R Z5867 u124 124),Z1148,Z1148⟩,⟨(R u45 Z2297 45),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7746 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4798 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1197,(R Z6012 u68 68),Z1197,Z1197⟩,⟨Z2329,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2329,Z2329⟩,⟨(R (R Z3233 u64 64) u191 191),(R Z7796 u64 64),(R (R Z3233 u64 64) u191 191),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨(R u14 Z258 14),Z5202,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1493 93),(R Z6282 u75 75),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2520 113),(R Z7114 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3725⟩,⟨⟨Z741,Z5322,Z741,Z741⟩,⟨(R Z1814 u103 103),Z6552,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7375 u40 40) u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4199⟩,⟨⟨(R u92 Z1020 92),Z5636,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6696,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2978,(R Z7632 u64 64),Z2978,Z2978⟩,Z4564⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4820 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R Z6070 u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2383 45),(R (R Z6924 u40 40) u75 75),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7819 u108 108),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z308,Z5230,Z308,Z308⟩,⟨(R u29 Z1564 29),Z6394,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R (R Z7175 u74 74) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5388,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6588,Z1847,Z1847⟩,⟨(R Z2781 u120 120),(R Z7502 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4247⟩,⟨⟨(R u93 Z1077 93),Z5769,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2179,(R (R Z6765 u68 68) u75 75),Z2179,Z2179⟩,⟨Z3006,(R (R Z7659 u24 24) u64 64),Z3006,Z3006⟩,(R Z4611 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4846 u72 72) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 Z1346 92),Z6156,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2435,(R Z7010 u40 40),Z2435,Z2435⟩,Z3373⟩,⟨⟨Z354,(R Z5255 u124 124),Z354,Z354⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7311 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3995 u72 72)⟩,⟨⟨Z932,Z5449,Z932,Z932⟩,⟨Z1943,(R (R Z6626 u40 40) u64 64),Z1943,Z1943⟩,⟨Z2828,(R Z7540 u40 40),Z2828,Z2828⟩,Z4334⟩,⟨⟨Z1134,Z5810,Z1134,Z1134⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6813 u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3051,(R (R Z7681 u24 24) u64 64),Z3051,Z3051⟩,Z4689⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4887 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z6220 u74 74),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u49 Z2498 49),(R Z7059 u75 75),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3500⟩,⟨⟨Z525,Z5292,Z525,Z525⟩,⟨Z1756,(R Z6478 u24 24),Z1756,Z1756⟩,⟨(R u56 Z2646 56),(R (R Z7331 u64 64) u75 75),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(R Z4030 u72 72)⟩,⟨⟨Z979,Z5516,Z979,Z979⟩,⟨Z1973,Z6662,Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R (R Z7570 u24 24) u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4404⟩,⟨⟨(R (R Z1170 u24 24) u151 151),(R Z5958 u68 68),(R (R Z1170 u24 24) u151 151),(R (R Z1170 u24 24) u151 151)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u173 173),(R Z6842 u68 68),(R (R u45 (R Z2312 u13 13) 45) u173 173),(R (R u45 (R Z2312 u13 13) 45) u173 173)⟩,⟨Z3158,(R (R Z7753 u64 64) u108 108),Z3158,Z3158⟩,(R Z4770 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4804 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,(R Z6024 u68 68),Z1228,Z1228⟩,⟨(R u45 Z2335 45),(R Z6875 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3244,(R (R Z7801 u40 40) u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u14 Z265 14),Z5207,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1497 93),(R (R Z6292 u64 64) u75 75),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z7137 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩,⟨⟨(R u80 Z759 80),Z5347,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1820,Z6560,Z1820,Z1820⟩,⟨(R u56 Z2738 56),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z4216⟩,⟨⟨Z1028,Z5646,Z1028,Z1028⟩,⟨(R u109 Z2116 109),(R Z6708 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R Z7646 u24 24),Z2990,Z2990⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4825 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1304,Z6078,Z1304,Z1304⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6972 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3320,(R Z7830 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z317,Z5237,Z317,Z317⟩,⟨(R u29 Z1568 29),(R Z6404 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),(R (R Z7207 u40 40) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3857⟩,⟨⟨Z901,Z5401,Z901,Z901⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6600 u64 64),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2785,(R Z7506 u24 24),Z2785,Z2785⟩,Z4254⟩,⟨⟨Z1095,(R Z5776 u124 124),Z1095,Z1095⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6773 u68 68) u75 75),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3037,(R (R Z7663 u24 24) u40 40),Z3037,Z3037⟩,Z4619⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4863 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,(R (R Z6170 u74 74) u75 75),Z1380,Z1380⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176),(R (R Z7015 u40 40) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176)⟩,Z3417⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),Z5270,(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6454 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7318 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4010 u72 72)⟩,⟨⟨Z941,Z5474,Z941,Z941⟩,⟨Z1951,(R Z6638 u108 108),Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7544 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4346⟩,⟨⟨Z1138,Z5845,Z1138,Z1138⟩,⟨Z2245,(R (R Z6820 u24 24) u68 68),Z2245,Z2245⟩,⟨Z3066,(R (R Z7687 u24 24) u64 64),Z3066,Z3066⟩,Z4701⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4893 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1474 29),(R Z6238 u75 75),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R Z7064 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z531,Z5297,Z531,Z531⟩,⟨Z1761,(R Z6486 u24 24),Z1761,Z1761⟩,⟨Z2670,(R (R (R Z7336 u24 24) u75 75) u108 108),Z2670,Z2670⟩,(R (R Z4039 u72 72) u124 124)⟩,⟨⟨Z986,Z5550,Z986,Z986⟩,⟨(R u39 Z1989 39),(R Z6670 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2942,(R Z7575 u24 24),Z2942,Z2942⟩,Z4446⟩,⟨⟨Z1175,(R Z5978 u68 68),Z1175,Z1175⟩,⟨(R u109 Z2316 109),(R (R Z6849 u68 68) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R (R Z7769 u40 40) u108 108),Z3195,Z3195⟩,(R Z4778 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4785 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,(R Z5996 u68 68),Z1182,Z1182⟩,⟨(R u109 Z2321 109),(R (R Z6858 u40 40) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3200,(R Z7776 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4902 u72 72) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),(R Z6254 u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R Z7095 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5304 u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,Z6536,Z1789,Z1789⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7341 u24 24) u75 75),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,(R Z4044 u72 72)⟩,⟨⟨Z999,Z5579,Z999,Z999⟩,⟨(R (R (R u39 Z2001 39) u40 40) u167 167),Z6683,(R (R (R u39 Z2001 39) u40 40) u167 167),(R (R (R u39 Z2001 39) u40 40) u167 167)⟩,⟨Z2958,(R Z7612 u108 108),Z2958,Z2958⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4811 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R Z6036 u74 74),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2356 109),(R (R Z6883 u64 64) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,(R (R Z7807 u40 40) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5219 u124 124),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1535 93),Z6366,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z7150 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5376,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R Z6570 u40 40),Z1828,Z1828⟩,⟨Z2768,(R (R Z7396 u64 64) u75 75),Z2768,Z2768⟩,Z4227⟩,⟨⟨(R u29 Z1044 29),Z5688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,(R (R Z6730 u64 64) u68 68),Z2136,Z2136⟩,⟨(R Z2996 u124 124),(R (R Z7651 u24 24) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4833 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1328 u28 28) u30 30) u154 154),Z6114,(R (R (R Z1328 u28 28) u30 30) u154 154),(R (R (R Z1328 u28 28) u30 30) u154 154)⟩,⟨(R u45 Z2398 45),(R Z6977 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,(R Z7841 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z343,(R Z5244 u124 124),Z343,Z343⟩,⟨(R u93 Z1593 93),(R Z6420 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R (R Z7270 u40 40) u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3983 u72 72)⟩,⟨⟨Z921,Z5411,Z921,Z921⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6610 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7511 u24 24) u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z4294⟩,⟨⟨(R (R (R Z1119 u24 24) u30 30) u150 150),Z5788,(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R (R Z1119 u24 24) u30 30) u150 150)⟩,⟨Z2198,(R (R Z6799 u68 68) u108 108),Z2198,Z2198⟩,⟨Z3044,(R (R Z7669 u24 24) u108 108),Z3044,Z3044⟩,Z4654⟩⟩,⟨⟨⟨Z148,(R Z4871 u72 72),Z148,Z148⟩,⟨(R u92 Z1391 92),(R Z6194 u74 74),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u80 Z2477 80),Z7029,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3430⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5276,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1737,(R (R Z6464 u24 24) u40 40),Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R (R Z7324 u40 40) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4016 u72 72)⟩,⟨⟨Z960,Z5489,Z960,Z960⟩,⟨Z1963,(R (R Z6650 u64 64) u108 108),Z1963,Z1963⟩,⟨(R (R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64) u184 184),(R (R Z7551 u64 64) u108 108),(R (R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64) u184 184)⟩,(R Z4358 u124 124)⟩,⟨⟨Z1145,Z5855,Z1145,Z1145⟩,⟨(R Z2265 u12 12),(R (R Z6825 u24 24) u68 68),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7741 u40 40) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4794 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1194,(R (R Z6004 u68 68) u108 108),Z1194,Z1194⟩,⟨(R u109 Z2325 109),(R (R (R Z6862 u40 40) u64 64) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,Z7789,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z255 14),Z5198,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1490 93),(R Z6272 u75 75),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3647⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142),(R Z5311 u124 124),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u142 142)⟩,⟨Z1811,(R Z6544 u108 108),Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R Z7367 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4048 u72 72)⟩,⟨⟨(R (R (R Z1015 u24 24) u28 28) u148 148),Z5618,(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R (R Z1015 u24 24) u28 28) u148 148)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6690,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2964,Z7621,Z2964,Z2964⟩,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4816 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1267 29),(R Z6055 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2361 109),(R Z6911 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7815 u40 40),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z5226,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z6374 u108 108),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5381,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,Z6578,Z1838,Z1838⟩,⟨Z2778,(R Z7494 u108 108),Z2778,Z2778⟩,(R Z4242 u124 124)⟩,⟨⟨Z1065,Z5754,Z1065,Z1065⟩,⟨Z2156,(R (R (R Z6756 u40 40) u68 68) u74 74),Z2156,Z2156⟩,⟨Z3000,(R Z7656 u24 24),Z3000,Z3000⟩,Z4603⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4839 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z1335 92),(R Z6142 u108 108),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2420 109),(R Z7000 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R Z7852 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5249,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7285 u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3990 u72 72)⟩,⟨⟨Z928,Z5434,Z928,Z928⟩,⟨(R Z1920 u103 103),(R Z6620 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7537,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z4318⟩,⟨⟨Z1128,(R Z5804 u124 124),Z1128,Z1128⟩,⟨Z2229,(R (R Z6806 u24 24) u68 68),Z2229,Z2229⟩,⟨(R Z3048 u124 124),(R Z7675 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4666⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4883 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1404,(R Z6210 u74 74),Z1404,Z1404⟩,⟨(R u49 Z2492 49),(R Z7055 u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩,⟨⟨(R u14 Z478 14),(R Z5282 u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1752,(R Z6472 u24 24),Z1752,Z1752⟩,⟨(R u56 Z2633 56),(R Z7328 u75 75),(R u56 Z2633 56),(R u56 Z2633 56)⟩,(R Z4025 u72 72)⟩,⟨⟨Z969,Z5502,Z969,Z969⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7559,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4401⟩,⟨⟨Z1161,Z5868,Z1161,Z1161⟩,⟨(R u45 Z2299 45),(R Z6839 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7747 u40 40) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4800 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R Z6016 u68 68),Z1198,Z1198⟩,⟨(R u45 Z2331 45),(R Z6869 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3234 u64 64) u191 191),(R (R Z7797 u40 40) u108 108),(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨(R u14 Z261 14),Z5203,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1494 93),(R Z6286 u75 75),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R Z7115 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3726⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u143 143),Z5330,(R (R (R Z747 u13 13) u16 16) u143 143),(R (R (R Z747 u13 13) u16 16) u143 143)⟩,⟨Z1815,Z6554,Z1815,Z1815⟩,⟨Z2731,(R (R (R Z7376 u40 40) u64 64) u75 75),Z2731,Z2731⟩,Z4206⟩,⟨⟨Z1022,Z5638,Z1022,Z1022⟩,⟨Z2083,(R Z6700 u64 64),Z2083,Z2083⟩,⟨Z2979,(R Z7643 u24 24),Z2979,Z2979⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4821 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R Z6072 u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6947 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3317,(R (R Z7822 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u39 Z309 39),(R Z5232 u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1565 29),(R Z6398 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7176 u24 24) u74 74) u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3848⟩,⟨⟨Z883,Z5389,Z883,Z883⟩,⟨Z1850,Z6592,Z1850,Z1850⟩,⟨(R Z2782 u120 120),(R Z7503 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4248⟩,⟨⟨(R u93 Z1082 93),(R Z5771 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2183 u108 108),(R (R Z6766 u68 68) u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3009,(R (R (R Z7660 u24 24) u40 40) u108 108),Z3009,Z3009⟩,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4847 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1348 92),Z6158,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R (R Z2458 u16 16) u64 64) u176 176),(R Z7011 u40 40),(R (R (R Z2458 u16 16) u64 64) u176 176),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩,Z3382⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z5256,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7312 u40 40) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3998 u72 72)⟩,⟨⟨Z933,Z5466,Z933,Z933⟩,⟨(R (R Z1947 u40 40) u166 166),(R Z6630 u108 108),(R (R Z1947 u40 40) u166 166),(R (R Z1947 u40 40) u166 166)⟩,⟨Z2831,(R Z7541 u40 40),Z2831,Z2831⟩,Z4335⟩,⟨⟨Z1135,Z5838,Z1135,Z1135⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6816 u68 68),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3054,(R Z7683 u24 24),Z3054,Z3054⟩,(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4888 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z6222 u74 74),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u49 Z2505 49),(R (R Z7060 u40 40) u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩,⟨⟨Z528,Z5293,Z528,Z528⟩,⟨Z1757,(R Z6480 u24 24),Z1757,Z1757⟩,⟨(R u56 Z2647 56),(R (R Z7333 u24 24) u75 75),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4031 u72 72)⟩,⟨⟨Z983,Z5522,Z983,Z983⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R (R Z7571 u24 24) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4430⟩,⟨⟨(R (R Z1171 u24 24) u151 151),(R (R Z5962 u68 68) u74 74),(R (R Z1171 u24 24) u151 151),(R (R Z1171 u24 24) u151 151)⟩,⟨(R u109 Z2313 109),(R Z6843 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3180 u30 30) u64 64) u190 190),Z7754,(R (R (R Z3180 u30 30) u64 64) u190 190),(R (R (R Z3180 u30 30) u64 64) u190 190)⟩,(R Z4774 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4806 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z6026 u64 64) u68 68),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6876 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3246,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u14 Z267 14),Z5212,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1498 93),Z6350,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R (R Z7145 u40 40) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3765⟩,⟨⟨(R Z776 u75 75),(R Z5349 u124 124),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1821,Z6562,Z1821,Z1821⟩,⟨(R u56 Z2748 56),(R Z7383 u75 75),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4218⟩,⟨⟨(R u92 Z1030 92),Z5666,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z2121 109),(R Z6712 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R Z7647 u24 24),Z2991,Z2991⟩,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4828 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,Z6090,Z1307,Z1307⟩,⟨(R u45 Z2394 45),(R Z6973 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,(R (R Z7831 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u39 Z318 39),Z5238,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1569 29),Z6410,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),(R (R Z7228 u24 24) u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩,⟨⟨Z906,Z5403,Z906,Z906⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6602 u40 40) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2786 u120 120),(R Z7507 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4265⟩,⟨⟨Z1102,Z5778,Z1102,Z1102⟩,⟨(R Z2187 u74 74),(R (R Z6774 u68 68) u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3038,(R (R Z7664 u24 24) u40 40),Z3038,Z3038⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4865 u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1382 u28 28) u155 155),(R Z6178 u74 74),(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨Z2469,(R Z7017 u108 108),Z2469,Z2469⟩,Z3422⟩,⟨⟨Z406,Z5271,Z406,Z406⟩,⟨Z1712,(R Z6456 u24 24),Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R Z7319 u64 64) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4011 u72 72)⟩,⟨⟨Z953,Z5476,Z953,Z953⟩,⟨Z1956,(R Z6640 u108 108),Z1956,Z1956⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7545 u40 40) u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4349⟩,⟨⟨Z1140,Z5846,Z1140,Z1140⟩,⟨Z2248,(R (R (R Z6821 u24 24) u40 40) u68 68),Z2248,Z2248⟩,⟨(R (R (R Z3074 u28 28) u64 64) u188 188),(R Z7733 u40 40),(R (R (R Z3074 u28 28) u64 64) u188 188),(R (R (R Z3074 u28 28) u64 64) u188 188)⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4895 u72 72) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1477 29),(R Z6242 u75 75),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z7066 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨Z532,Z5298,Z532,Z532⟩,⟨Z1762,(R Z6488 u24 24),Z1762,Z1762⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7337 u24 24) u75 75),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨Z988,Z5554,Z988,Z988⟩,⟨(R u39 Z1996 39),(R Z6672 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R Z7577 u24 24) u64 64),Z2946,Z2946⟩,Z4449⟩,⟨⟨Z1177,(R (R Z5982 u24 24) u68 68),Z1177,Z1177⟩,⟨(R u109 Z2317 109),(R Z6850 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,(R Z7770 u40 40),Z3196,Z3196⟩,(R (R Z4781 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4786 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1184,(R (R Z5998 u40 40) u68 68),Z1184,Z1184⟩,⟨(R u109 Z2322 109),(R (R Z6859 u40 40) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R Z7779 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z244,(R Z4903 u72 72),Z244,Z244⟩,⟨(R u93 Z1487 93),(R Z6256 u75 75),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R Z7099 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5305,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1799,(R Z6538 u40 40),Z1799,Z1799⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z7342 u24 24) u64 64) u75 75),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,(R Z4045 u72 72)⟩,⟨⟨Z1005,Z5580,Z1005,Z1005⟩,⟨(R (R (R u39 Z2002 39) u40 40) u167 167),Z6684,(R (R (R u39 Z2002 39) u40 40) u167 167),(R (R (R u39 Z2002 39) u40 40) u167 167)⟩,⟨Z2959,(R Z7613 u108 108),Z2959,Z2959⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4812 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R Z6038 u75 75),Z1254,Z1254⟩,⟨(R u109 Z2357 109),(R (R Z6901 u74 74) u75 75),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R Z7810 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5220,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6368,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2530 49),(R Z7152 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,(R Z6571 u40 40),Z1832,Z1832⟩,⟨Z2769,(R (R Z7397 u64 64) u75 75),Z2769,Z2769⟩,Z4229⟩,⟨⟨(R u29 Z1050 29),(R Z5699 u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2150,(R (R Z6736 u24 24) u68 68),Z2150,Z2150⟩,⟨Z2997,(R (R Z7652 u24 24) u40 40),Z2997,Z2997⟩,Z4599⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4835 u72 72) u124 124),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R (R Z1329 u28 28) u30 30) u154 154),(R Z6122 u24 24),(R (R (R Z1329 u28 28) u30 30) u154 154),(R (R (R Z1329 u28 28) u30 30) u154 154)⟩,⟨(R u109 Z2409 109),(R Z6979 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R Z7842 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z347 u72 72),Z5245,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1594 93),(R Z6422 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R (R Z7273 u74 74) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3985 u72 72)⟩,⟨⟨Z922,(R Z5415 u124 124),Z922,Z922⟩,⟨(R u109 Z1905 109),(R Z6612 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2794 56),(R Z7523 u40 40),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z4295⟩,⟨⟨Z1122,Z5797,Z1122,Z1122⟩,⟨Z2199,(R Z6801 u68 68),Z2199,Z2199⟩,⟨Z3045,(R (R Z7671 u24 24) u108 108),Z3045,Z3045⟩,Z4655⟩⟩,⟨⟨⟨Z153,(R (R Z4873 u72 72) u124 124),Z153,Z153⟩,⟨(R u92 Z1393 92),(R Z6200 u74 74),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u80 Z2481 80),(R (R Z7037 u74 74) u75 75),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3488⟩,⟨⟨(R u14 Z465 14),Z5278,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1749,(R (R Z6466 u24 24) u108 108),Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R (R Z7325 u75 75) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4022 u72 72)⟩,⟨⟨Z962,Z5494,Z962,Z962⟩,⟨Z1966,(R (R Z6651 u64 64) u108 108),Z1966,Z1966⟩,⟨(R (R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64) u184 184),Z7552,(R (R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64) u184 184)⟩,Z4362⟩,⟨⟨Z1146,Z5856,Z1146,Z1146⟩,⟨(R Z2266 u12 12),(R (R Z6826 u24 24) u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7742 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4796 u72 72) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1195,(R Z6006 u68 68),Z1195,Z1195⟩,⟨(R u109 Z2326 109),(R (R Z6863 u68 68) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R Z7790 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z256 14),Z5199,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1491 93),(R Z6276 u75 75),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),(R Z7112 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142),Z5312,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u142 142)⟩,⟨(R Z1812 u103 103),Z6546,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7369 u64 64) u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4190⟩,⟨⟨Z1016,Z5620,Z1016,Z1016⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6692,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2965,(R Z7622 u64 64),Z2965,Z2965⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4817 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R Z6056 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2363 109),(R Z6915 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7817 u40 40) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5228,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z6378,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5383,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1839 u40 40) u164 164),Z6580,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨Z2779,Z7496,Z2779,Z2779⟩,(R Z4243 u124 124)⟩,⟨⟨(R u93 Z1070 93),Z5756,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2161 u170 170),(R (R Z6759 u68 68) u74 74),(R Z2161 u170 170),(R Z2161 u170 170)⟩,⟨Z3003,(R Z7657 u24 24),Z3003,Z3003⟩,Z4604⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4840 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1337 92),Z6146,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2421 109),(R Z7008 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5251,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7307 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3991 u72 72)⟩,⟨⟨Z930,Z5437,Z930,Z930⟩,⟨Z1924,(R Z6622 u40 40),Z1924,Z1924⟩,⟨(R u39 Z2803 39),(R Z7538 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z4322⟩,⟨⟨Z1132,(R Z5808 u124 124),Z1132,Z1132⟩,⟨Z2232,(R (R Z6810 u40 40) u68 68),Z2232,Z2232⟩,⟨(R Z3049 u124 124),(R (R Z7677 u24 24) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4675⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4884 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1412 u75 75),(R Z6212 u74 74),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2493 49),(R (R Z7056 u24 24) u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3496⟩,⟨⟨(R Z483 u12 12),Z5283,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1753,(R Z6474 u24 24),Z1753,Z1753⟩,⟨(R u56 Z2639 56),(R Z7329 u75 75),(R u56 Z2639 56),(R u56 Z2639 56)⟩,(R Z4026 u72 72)⟩,⟨⟨Z970,Z5514,Z970,Z970⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R Z7568 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4402⟩,⟨⟨Z1167,(R Z5872 u124 124),Z1167,Z1167⟩,⟨(R u45 Z2300 45),(R (R Z6840 u40 40) u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7748 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4768 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4801 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1199,(R Z6020 u68 68),Z1199,Z1199⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6872 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3235 u64 64) u191 191),(R (R Z7798 u40 40) u108 108),(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨(R u14 Z262 14),(R Z5205 u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1495 93),(R (R Z6290 u64 64) u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z7116 u24 24),Z2522,Z2522⟩,Z3729⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u143 143),Z5335,(R (R (R Z748 u13 13) u16 16) u143 143),(R (R (R Z748 u13 13) u16 16) u143 143)⟩,⟨(R Z1817 u103 103),Z6556,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,(R (R Z7378 u75 75) u108 108),Z2734,Z2734⟩,Z4214⟩,⟨⟨(R u92 Z1024 92),(R Z5644 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z2110 109),Z6704,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,(R (R Z7644 u24 24) u40 40),Z2982,Z2982⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4823 u72 72) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),(R Z6074 u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2385 45),(R Z6951 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,(R Z7825 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u39 Z310 39),Z5233,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1566 29),(R Z6400 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3849⟩,⟨⟨Z894,Z5398,Z894,Z894⟩,⟨Z1856,Z6596,Z1856,Z1856⟩,⟨(R Z2783 u120 120),(R (R Z7504 u24 24) u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4250⟩,⟨⟨(R u93 Z1083 93),Z5772,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R Z6767 u24 24) u68 68) u75 75),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3018,(R (R Z7661 u24 24) u40 40),Z3018,Z3018⟩,Z4615⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4848 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1358 u74 74),(R Z6166 u64 64),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176),(R Z7013 u40 40),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176)⟩,Z3412⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),Z5257,(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7313 u75 75) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4002 u72 72)⟩,⟨⟨Z934,Z5468,Z934,Z934⟩,⟨(R (R Z1948 u40 40) u166 166),(R Z6632 u108 108),(R (R Z1948 u40 40) u166 166),(R (R Z1948 u40 40) u166 166)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7542 u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4336⟩,⟨⟨Z1136,(R Z5840 u124 124),Z1136,Z1136⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6817 u64 64) u68 68),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3055,(R (R Z7684 u24 24) u64 64),Z3055,Z3055⟩,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4889 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z6226 u74 74),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u113 Z2506 113),(R (R Z7061 u75 75) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z529,(R Z5295 u124 124),Z529,Z529⟩,⟨Z1759,(R Z6482 u24 24),Z1759,Z1759⟩,⟨Z2652,(R (R Z7334 u24 24) u75 75),Z2652,Z2652⟩,(R Z4032 u72 72)⟩,⟨⟨Z984,Z5527,Z984,Z984⟩,⟨Z1975,Z6666,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7572 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4434⟩,⟨⟨(R (R Z1172 u24 24) u151 151),(R (R Z5966 u68 68) u75 75),(R (R Z1172 u24 24) u151 151),(R (R Z1172 u24 24) u151 151)⟩,⟨(R u109 Z2314 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z7758 u64 64),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩,(R Z4775 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4807 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6028 u64 64) u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 Z2337 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R Z7803 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z270,Z5213,Z270,Z270⟩,⟨(R u93 Z1499 93),(R Z6354 u24 24),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R Z7146 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3767⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5350,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,⟨(R u56 Z2749 56),(R (R Z7387 u64 64) u75 75),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4219⟩,⟨⟨(R u92 Z1033 92),Z5667,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z2122 109),(R (R Z6714 u68 68) u74 74),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R Z7648 u24 24),(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4829 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,Z6094,Z1315,Z1315⟩,⟨(R u45 Z2395 45),(R (R Z6974 u24 24) u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,(R (R Z7832 u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u39 Z320 39),Z5240,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1590 93),Z6412,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R (R Z7229 u24 24) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩,⟨⟨Z907,(R Z5405 u124 124),Z907,Z907⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6604 u40 40) u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2787,(R Z7508 u24 24),Z2787,Z2787⟩,Z4274⟩,⟨⟨Z1114,(R Z5780 u124 124),Z1114,Z1114⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z6778 u64 64) u68 68) u75 75),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3041,(R (R Z7665 u24 24) u40 40),Z3041,Z3041⟩,Z4649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4866 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1383 u28 28) u155 155),(R Z6182 u74 74),(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨(R u80 Z2470 80),(R (R Z7021 u64 64) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3424⟩,⟨⟨(R u1 Z408 1),Z5272,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1734,(R Z6458 u24 24),Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R (R Z7320 u24 24) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4012 u72 72)⟩,⟨⟨Z954,(R Z5478 u124 124),Z954,Z954⟩,⟨Z1957,(R Z6642 u108 108),Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7546 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4350⟩,⟨⟨Z1142,(R Z5851 u124 124),Z1142,Z1142⟩,⟨Z2250,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2250,Z2250⟩,⟨(R (R (R Z3075 u28 28) u64 64) u188 188),(R Z7734 u108 108),(R (R (R Z3075 u28 28) u64 64) u188 188),(R (R (R Z3075 u28 28) u64 64) u188 188)⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4896 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R Z6244 u75 75),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u157 157)⟩,⟨(R u113 Z2510 113),(R (R Z7067 u64 64) u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩,⟨⟨(R Z533 u12 12),(R Z5300 u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1763,(R (R Z6490 u24 24) u64 64),Z1763,Z1763⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7338 u24 24) u75 75),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R Z4041 u72 72)⟩,⟨⟨Z989,Z5567,Z989,Z989⟩,⟨(R (R (R u39 Z1998 39) u40 40) u167 167),Z6676,(R (R (R u39 Z1998 39) u40 40) u167 167),(R (R (R u39 Z1998 39) u40 40) u167 167)⟩,⟨Z2947,(R Z7604 u64 64),Z2947,Z2947⟩,Z4451⟩,⟨⟨Z1179,(R (R Z5984 u24 24) u68 68),Z1179,Z1179⟩,⟨(R u109 Z2318 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z7771 u40 40),Z3197,Z3197⟩,(R Z4782 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4790 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1190,(R (R Z6000 u40 40) u68 68),Z1190,Z1190⟩,⟨(R u109 Z2323 109),(R (R Z6860 u40 40) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,(R (R Z7781 u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z247,Z5194,Z247,Z247⟩,⟨(R u93 Z1488 93),(R (R Z6266 u75 75) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R Z7108 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5306,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,(R Z6540 u40 40),Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R (R Z7361 u64 64) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4046 u72 72)⟩,⟨⟨(R (R (R Z1011 u24 24) u28 28) u148 148),Z5593,(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,⟨Z2067,(R Z6686 u64 64),Z2067,Z2067⟩,⟨Z2961,(R (R Z7617 u64 64) u108 108),Z2961,Z2961⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4813 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z6046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2358 109),(R (R Z6905 u24 24) u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,(R Z7812 u40 40),Z3293,Z3293⟩⟩,⟨⟨(R Z296 u72 72),Z5221,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1553,(R Z6370 u40 40),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R Z7153 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5379 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z6572 u40 40),Z1833,Z1833⟩,⟨Z2770,(R Z7489 u24 24),Z2770,Z2770⟩,Z4231⟩,⟨⟨(R u29 Z1056 29),Z5700,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2151,(R (R Z6740 u40 40) u68 68),Z2151,Z2151⟩,⟨(R Z2998 u124 124),(R (R Z7653 u24 24) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4601⟩⟩,⟨⟨⟨Z88,(R Z4836 u72 72),Z88,Z88⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),Z6130,(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,⟨(R u109 Z2411 109),(R Z6980 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,Z7844,Z3352,Z3352⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5246,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1595 93),Z6426,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),(R Z7278 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3986 u72 72)⟩,⟨⟨Z926,Z5425,Z926,Z926⟩,⟨(R u109 Z1906 109),(R Z6614 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7531 u40 40),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z4296⟩,⟨⟨Z1124,Z5801,Z1124,Z1124⟩,⟨Z2204,(R Z6804 u68 68),Z2204,Z2204⟩,⟨(R Z3046 u124 124),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4656⟩⟩,⟨⟨⟨Z157,(R Z4874 u72 72),Z157,Z157⟩,⟨(R u92 Z1395 92),(R (R Z6204 u40 40) u74 74),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2482 u108 108),(R (R Z7041 u24 24) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3489⟩,⟨⟨(R u14 Z466 14),Z5279,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1750,(R (R Z6468 u24 24) u108 108),Z1750,Z1750⟩,⟨(R u113 Z2617 113),(R Z7326 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4023 u72 72)⟩,⟨⟨Z967,(R Z5500 u124 124),Z967,Z967⟩,⟨Z1967,(R (R Z6652 u64 64) u108 108),Z1967,Z1967⟩,⟨(R (R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64) u184 184),Z7555,(R (R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64) u184 184)⟩,Z4366⟩,⟨⟨Z1147,(R Z5866 u124 124),Z1147,Z1147⟩,⟨(R Z2268 u12 12),(R (R Z6827 u24 24) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7743 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4797 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1196,(R Z6008 u68 68),Z1196,Z1196⟩,⟨(R u109 Z2328 109),(R (R Z6864 u68 68) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3232 u64 64) u191 191),Z7794,(R (R Z3232 u64 64) u191 191),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨Z257,Z5201,Z257,Z257⟩,⟨(R u93 Z1492 93),(R Z6278 u75 75),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R Z7113 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩,⟨⟨Z724,Z5317,Z724,Z724⟩,⟨(R Z1813 u103 103),Z6548,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),(R (R (R Z7370 u40 40) u75 75) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4194⟩,⟨⟨(R u92 Z1017 92),Z5633,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6694,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2970,Z7625,Z2970,Z2970⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4819 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),Z6062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2382,(R (R Z6920 u24 24) u75 75),Z2382,Z2382⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7818 u108 108),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z5229,Z300,Z300⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6386,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2551 113),(R Z7171 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5385,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z6584,Z1845,Z1845⟩,⟨Z2780,(R Z7500 u64 64),Z2780,Z2780⟩,Z4246⟩,⟨⟨(R u93 Z1076 93),Z5760,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2170,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2170,Z2170⟩,⟨Z3005,(R Z7658 u24 24),Z3005,Z3005⟩,(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4844 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1344 92),Z6154,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2424 109),(R (R Z7009 u40 40) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3372⟩,⟨⟨(R Z352 u103 103),Z5252,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7308 u24 24) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3994 u72 72)⟩,⟨⟨Z931,Z5438,Z931,Z931⟩,⟨Z1941,(R Z6624 u40 40),Z1941,Z1941⟩,⟨(R u39 Z2807 39),(R (R Z7539 u40 40) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4330⟩,⟨⟨Z1133,Z5809,Z1133,Z1133⟩,⟨(R Z2236 u108 108),(R (R Z6811 u68 68) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3050 u124 124),(R Z7680 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4682 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4886 u72 72) u124 124),Z164,Z164⟩,⟨(R u92 Z1441 92),(R Z6218 u74 74),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2494 49),(R Z7058 u75 75),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3498⟩,⟨⟨Z524,Z5284,Z524,Z524⟩,⟨Z1755,(R Z6476 u24 24),Z1755,Z1755⟩,⟨(R u56 Z2645 56),(R Z7330 u75 75),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(R Z4027 u72 72)⟩,⟨⟨Z972,Z5515,Z972,Z972⟩,⟨Z1972,Z6660,Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R Z7569 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4403⟩,⟨⟨(R (R Z1169 u24 24) u151 151),(R Z5954 u68 68),(R (R Z1169 u24 24) u151 151),(R (R Z1169 u24 24) u151 151)⟩,⟨(R u45 Z2303 45),(R (R Z6841 u68 68) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7749 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4803 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,(R Z6022 u68 68),Z1200,Z1200⟩,⟨(R u45 Z2334 45),(R (R Z6873 u64 64) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R (R Z7800 u40 40) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z263,Z5206,Z263,Z263⟩,⟨(R u93 Z1496 93),(R (R Z6291 u64 64) u75 75),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R (R Z7117 u24 24) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3732⟩,⟨⟨(R u80 Z758 80),Z5345,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,⟨(R u56 Z2736 56),(R (R Z7380 u75 75) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4215⟩,⟨⟨(R u92 Z1026 92),Z5645,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z2115 109),(R Z6706 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R (R Z7645 u24 24) u108 108),Z2989,Z2989⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4824 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),(R Z6076 u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2386 45),(R Z6959 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R (R Z7826 u64 64) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u39 Z315 39),Z5234,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1567 29),(R Z6402 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R Z7203 u24 24) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3855⟩,⟨⟨Z900,(R Z5400 u124 124),Z900,Z900⟩,⟨(R Z1865 u108 108),(R Z6598 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7505 u24 24) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4251⟩,⟨⟨Z1091,Z5773,Z1091,Z1091⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z6771 u40 40) u68 68) u75 75),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3023,(R (R Z7662 u24 24) u40 40),Z3023,Z3023⟩,Z4618⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4861 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R Z6168 u64 64),Z1360,Z1360⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176),(R Z7014 u40 40),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176)⟩,Z3413⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),Z5268,(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6448 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7314 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4009 u72 72)⟩,⟨⟨Z936,Z5472,Z936,Z936⟩,⟨(R (R Z1950 u40 40) u166 166),(R Z6636 u108 108),(R (R Z1950 u40 40) u166 166),(R (R Z1950 u40 40) u166 166)⟩,⟨(R Z2835 u120 120),(R Z7543 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4342⟩,⟨⟨Z1137,(R Z5844 u124 124),Z1137,Z1137⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z6819 u24 24) u68 68),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3060,(R (R Z7686 u24 24) u64 64),Z3060,Z3060⟩,(R Z4699 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4892 u72 72),Z194,Z194⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R Z6232 u64 64) u74 74),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨(R u113 Z2507 113),(R Z7062 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨Z530,Z5296,Z530,Z530⟩,⟨Z1760,(R Z6484 u24 24),Z1760,Z1760⟩,⟨Z2664,(R (R (R Z7335 u24 24) u40 40) u75 75),Z2664,Z2664⟩,(R (R Z4038 u72 72) u124 124)⟩,⟨⟨Z985,Z5546,Z985,Z985⟩,⟨Z1976,Z6668,Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z7573 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4442⟩,⟨⟨(R (R Z1173 u24 24) u151 151),(R Z5974 u68 68),(R (R Z1173 u24 24) u151 151),(R (R Z1173 u24 24) u151 151)⟩,⟨(R u109 Z2315 109),(R (R Z6848 u40 40) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3182 u30 30) u64 64) u190 190),Z7761,(R (R (R Z3182 u30 30) u64 64) u190 190),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩,(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4808 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z6030,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6880 u64 64) u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3259,(R Z7805 u40 40),Z3259,Z3259⟩⟩,⟨⟨Z283,Z5215,Z283,Z283⟩,⟨(R u93 Z1531 93),(R Z6356 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R Z7148 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z5360 u124 124),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1826,(R Z6566 u64 64),Z1826,Z1826⟩,⟨(R u56 Z2750 56),(R Z7390 u75 75),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4220⟩,⟨⟨(R Z1038 u68 68),Z5671,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u109 Z2128 109),(R (R Z6719 u24 24) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z7649 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4831 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,(R Z6098 u64 64),Z1317,Z1317⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6975 u24 24) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3326,Z7833,Z3326,Z3326⟩⟩,⟨⟨Z321,Z5241,Z321,Z321⟩,⟨(R u93 Z1591 93),Z6416,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R (R (R Z7230 u24 24) u40 40) u74 74),Z2575,Z2575⟩,Z3911⟩,⟨⟨Z908,(R Z5409 u124 124),Z908,Z908⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6606 u40 40),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7509 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z4277⟩,⟨⟨(R (R (R Z1116 u24 24) u30 30) u150 150),Z5781,(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,⟨Z2189,(R (R Z6794 u24 24) u68 68),Z2189,Z2189⟩,⟨Z3042,(R (R (R Z7666 u24 24) u40 40) u64 64),Z3042,Z3042⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4867 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1388 92),(R (R Z6186 u24 24) u74 74),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u80 Z2471 80),Z7022,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3427⟩,⟨⟨(R u1 Z420 1),(R Z5274 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1735,(R Z6460 u24 24),Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7322 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4014 u72 72)⟩,⟨⟨Z955,Z5480,Z955,Z955⟩,⟨Z1960,(R Z6644 u108 108),Z1960,Z1960⟩,⟨(R Z2839 u103 103),(R Z7547 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4351⟩,⟨⟨Z1143,Z5852,Z1143,Z1143⟩,⟨Z2256,(R (R Z6823 u24 24) u68 68),Z2256,Z2256⟩,⟨(R (R (R Z3077 u28 28) u64 64) u188 188),Z7735,(R (R (R Z3077 u28 28) u64 64) u188 188),(R (R (R Z3077 u28 28) u64 64) u188 188)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4897 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1484 93),(R (R Z6246 u24 24) u75 75),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R Z7083 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨(R Z534 u12 12),Z5301,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1765,(R (R Z6491 u24 24) u64 64),Z1765,Z1765⟩,⟨(R Z2677 u120 120),(R (R Z7339 u24 24) u75 75),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4042 u72 72)⟩,⟨⟨Z992,Z5572,Z992,Z992⟩,⟨(R (R (R u39 Z1999 39) u40 40) u167 167),Z6680,(R (R (R u39 Z1999 39) u40 40) u167 167),(R (R (R u39 Z1999 39) u40 40) u167 167)⟩,⟨Z2950,(R (R Z7605 u40 40) u108 108),Z2950,Z2950⟩,Z4452⟩,⟨⟨Z1180,(R Z5990 u68 68),Z1180,Z1180⟩,⟨(R u109 Z2319 109),(R (R (R Z6856 u40 40) u68 68) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z7774 u40 40),Z3198,Z3198⟩,(R Z4783 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25867 ok25867)
