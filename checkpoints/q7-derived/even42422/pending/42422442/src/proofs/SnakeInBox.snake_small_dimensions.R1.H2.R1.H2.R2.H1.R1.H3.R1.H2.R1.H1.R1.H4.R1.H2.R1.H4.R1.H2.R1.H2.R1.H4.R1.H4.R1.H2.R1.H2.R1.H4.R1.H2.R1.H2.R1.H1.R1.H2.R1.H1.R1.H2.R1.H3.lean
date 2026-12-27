import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s24435 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954870333050617872) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 963849492611383312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117112149942421) (lf 792723703497785352) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 130857453863016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9740205138888510980100) (lf 900827139535339566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134152566636692) (lf 9297978762848117375020) (lf 134152566636692) (lf 134152566636692)) (node (lf 942181) (lf 8781587004781436207116) (lf 942181) (lf 942181)) (lf 140754603131118)) (node (node (lf 9731940489) (lf 1116998268757762112) (lf 9731940489) (lf 9731940489)) (node (lf 581699) (lf 9150449850652492824628) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 91270471270436) (lf 66528037642343) (lf 66528037642343)) (lf 3195173)) (node (node (lf 417827) (lf 6346436645261274316816) (lf 417827) (lf 417827)) (node (lf 1663115) (lf 9371954901322555981888) (lf 1663115) (lf 1663115)) (node (lf 1144045712696983726) (lf 15839133804) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3440993))) (node (node (node (lf 1335435) (lf 1144003925214478352) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 9297933724652820332584) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 1044931879700856840) (lf 135804653068487) (lf 135804653068487)) (lf 140204310192311)) (node (node (lf 13624254603) (lf 963869287243235380) (lf 13624254603) (lf 13624254603)) (node (lf 16510279830) (lf 1008900882047959084) (lf 16510279830) (lf 16510279830)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515)) (lf 1157564759124213952)) (node (node (lf 3556941843) (lf 1144024264971190339) (lf 3556941843) (lf 3556941843)) (node (lf 1026930679425286276) (lf 9371954894725486215220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 114360215797796) (lf 128108474212521) (lf 128108474212521)) (lf 3506479)) (node (node (lf 6641602578041397330052) (lf 7895981161854204739600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966988999) (lf 963886876006727764) (lf 14966988999) (lf 14966988999)) (node (lf 16577880275) (lf 13288128568) (lf 16577880275) (lf 16577880275)) (lf 3408241))) (node (node (node (lf 10000343173) (lf 1008913530189774888) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 8265006128515753967656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 17180983304) (lf 1827019) (lf 1827019)) (lf 1693419988264484920)) (node (node (lf 79174300680324) (lf 954863187500105782) (lf 79174300680324) (lf 79174300680324)) (node (lf 11511308769138242388008) (lf 7822284274044454305838) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15906709733) (lf 9932570644) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 5838659591) (lf 1117010363385823299) (lf 5838659591) (lf 5838659591)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 1062940778772758566) (lf 8389501035) (lf 8389501035)) (lf 3473729)) (node (node (lf 127005875364007) (lf 7379508356586416799760) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 1144031961552912470) (lf 6510223433) (lf 6510223433)) (node (lf 112434528969722038816768052) (lf 114362363281476) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 94568939651116) (lf 4765048839) (lf 4765048839)) (node (lf 864788446912544912) (lf 9371954888128416448552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 17114603743) (lf 1153011673955860492) (lf 17114603743) (lf 17114603743)) (lf 1711436586065756268)) (node (node (lf 11745222791) (lf 900825483422752832) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 1008901981559586862) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 11812388886) (lf 7449927751) (lf 7449927751)) (lf 3211543)) (node (node (lf 19059081228) (lf 1144037459110920227) (lf 19059081228) (lf 19059081228)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 134152230699064) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375445)) (node (node (lf 57728185999369) (lf 7822284257551779889168) (lf 57728185999369) (lf 57728185999369)) (node (lf 5839167571) (lf 1007672) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 127556637229126) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 756694357259911184)))) (node (node (node (node (lf 548883) (lf 1008885487811190800) (lf 548883) (lf 548883)) (node (lf 3020251147) (lf 9298167898639304491024) (lf 3020251147) (lf 3020251147)) (node (lf 990909030104334484) (lf 8707601867903835865096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 130857722298476) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13490004103) (lf 1008901984982138926) (lf 13490004103) (lf 13490004103)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 843811) (lf 134149814779916) (lf 843811) (lf 843811)) (lf 141304359002361)) (node (node (lf 114910844559501) (lf 1135014321366990912) (lf 114910844559501) (lf 114910844559501)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 96768029556772) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)) (node (node (lf 24741763391493) (lf 7822176171160722800656) (lf 24741763391493) (lf 24741763391493)) (node (lf 5033730061) (lf 9298276011418640646208) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695761) (lf 2097328) (lf 62129722695761) (lf 62129722695761)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 783718705078321192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 7084360464600666636328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 1044909887320424456) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372063017957968232630)) (node (node (lf 3020005387) (lf 1008913530995081268) (lf 3020005387) (lf 3020005387)) (node (lf 31339772813353) (lf 1135001672419770412) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990851) (lf 82473304375316) (lf 1990851) (lf 1990851)) (lf 3195139)) (node (node (lf 10182981059645083369476) (lf 116555749425219) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 56630687899719) (lf 9372062981116543303732) (lf 56630687899719) (lf 56630687899719)) (node (lf 1049465172316979368) (lf 134151425392676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424567)) (node (node (lf 1368103) (lf 9297933711458680799248) (lf 1368103) (lf 1368103)) (node (lf 16040681671) (lf 9371954912317672259668) (lf 16040681671) (lf 16040681671)) (node (lf 66528306159669) (lf 140751447654456) (lf 66528306159669) (lf 66528306159669)) (lf 3539313))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 11074117765) (lf 11074117765)) (node (lf 1071953480082833550) (lf 9371810772940340330536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16980386013) (lf 1153055654153191432) (lf 16980386013) (lf 16980386013)) (lf 141303956300009)) (node (node (lf 94567664820356) (lf 1008906383028650038) (lf 94567664820356) (lf 94567664820356)) (node (lf 1414197357364789290) (lf 9150449847353957941294) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 14429642899) (lf 1144031961552699459) (lf 14429642899) (lf 14429642899)) (node (lf 57729259986953) (lf 1008906379606097974) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1153029267886997542) (lf 68727060930605) (lf 68727060930605)) (lf 3195205)) (node (node (lf 8486322021408760414342) (lf 9150395787665754980368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 1144037459111051360) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320629) (lf 129755526299716) (lf 136905641320629) (lf 136905641320629)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 1135001672419213347) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 9372062974519473537064) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 936845488912203788) (lf 1843297) (lf 1843297)) (lf 141304224719069)) (node (node (lf 44531361898509) (lf 954870336271843392) (lf 44531361898509) (lf 44531361898509)) (node (lf 1040447) (lf 1116988373153480750) (lf 1040447) (lf 1040447)) (node (lf 6912794663) (lf 7674728322658879438870) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 157234323701774) (lf 138549404860528) (lf 157234323701774) (lf 157234323701774)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929839) (lf 936856486444400708) (lf 62129856929839) (lf 62129856929839)) (lf 3359063)) (node (node (lf 97318121824421) (lf 9298023783451228373008) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 13959651408) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 17181491270) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 79172353941520) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1143993478645940240) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 17181818990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11342585993) (lf 1135002771930857507) (lf 11342585993) (lf 11342585993)) (node (lf 65424633258007) (lf 9371810775139363586092) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 1153002877996924942) (lf 1892581) (lf 1892581)) (lf 141304358969537)) (node (node (lf 14027202705) (lf 954873085252239432) (lf 14027202705) (lf 14027202705)) (node (lf 5704851525) (lf 954862084565925940) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205487820840) (lf 140749300858916) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424553)) (node (node (lf 88255274414891845003001860) (lf 9297915697060171284496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315529741) (lf 9150548940839411433544) (lf 7315529741) (lf 7315529741)) (node (lf 1657386792662171728) (lf 1071986465498316908) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 819747502097350696) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 9150395800859894513704) (lf 61026049810447) (lf 61026049810447)) (node (lf 778323) (lf 1153029265873731592) (lf 778323) (lf 778323)) (lf 2039929)) (node (node (lf 139277) (lf 107214464221236) (lf 139277) (lf 139277)) (node (lf 66524279136297) (lf 7379508373079091216430) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 91269397528596) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 14295408773) (lf 1135023665269669972) (lf 14295408773) (lf 14295408773)) (node (lf 14430052551) (lf 8265006136212335362102) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 96768163774502) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 88858040197222780681601030) (lf 7379481334988652527632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040648847) (lf 9298276022413756923988) (lf 16040648847) (lf 16040648847)) (node (lf 68727597867061) (lf 16509747256) (lf 68727597867061) (lf 68727597867061)) (lf 3277173))) (node (node (node (lf 1105927) (lf 864785697394393132) (lf 1105927) (lf 1105927)) (node (lf 97318524526737) (lf 9298059825442386935848) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510338135) (lf 792714907673067532) (lf 6510338135) (lf 6510338135)) (lf 136905708437736)) (node (node (lf 3154255887) (lf 107214598438966) (lf 3154255887) (lf 3154255887)) (node (lf 1482925) (lf 7896107279136445759534) (lf 1482925) (lf 1482925)) (node (lf 16443547813) (lf 130851816718356) (lf 16443547813) (lf 16443547813)) (lf 3375377)) (node (node (lf 118209782145171) (lf 123152819290179) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874249) (lf 1116992771199991862) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 1153035864956862502) (lf 7315693613) (lf 7315693613)) (lf 3293511)) (node (node (lf 22542605918217) (lf 7379517363785671557136) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843385361) (lf 1135043453861691504) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028053) (lf 17181474884) (lf 139104933028053) (lf 139104933028053)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 1144008874291871788) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 9297942734051098345516) (lf 31339638579237) (lf 31339638579237)) (node (lf 193520556818512) (lf 9395699724) (lf 193520556818512) (lf 193520556818512)) (lf 2089087)) (node (node (lf 1225023080250851340) (lf 1008911880586788928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 175926223028280) (lf 819754095744565300) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 127553416003606) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 1581201) (lf 139651063988336) (lf 1581201) (lf 1581201)) (node (lf 936859236700815496) (lf 9371900858127027437632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 1044943977013116998) (lf 69826438291503) (lf 69826438291503)) (lf 3359067)) (node (node (lf 128104984289447) (lf 9298059812248247402512) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 66528440377399) (lf 134154378182736) (lf 66528440377399) (lf 66528440377399)) (lf 864770297587589136)))) (node (node (node (node (lf 1204359) (lf 1134986279256350736) (lf 1204359) (lf 1204359)) (node (lf 1351104630041640972) (lf 7084324435803647606824) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 65426780905495) (lf 882802293115224072) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1153055660595642472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7379454313395251101828) (lf 864790088998453300) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104730989123407855638) (lf 954857686519414828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 936845489046421518) (lf 1876131) (lf 1876131)) (lf 141304224555201)) (node (node (lf 3422740499) (lf 109958679560259) (lf 3422740499) (lf 3422740499)) (node (lf 125908377215173) (lf 9298122882434240004148) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 140748494667812) (lf 136904835915977) (lf 136904835915977)) (lf 3457325)) (node (node (lf 125905692598437) (lf 6715389541134645952528) (lf 125905692598437) (lf 125905692598437)) (node (lf 1495254455284219916) (lf 9371954905720602493000) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7986913395) (lf 140753864360052) (lf 7986913395) (lf 7986913395)) (lf 3359083))) (node (node (node (lf 2483200005) (lf 900812295390167080) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 8264961092519480180776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827037) (lf 8707800026287440527368) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 368653) (lf 1144013269854871604) (lf 368653) (lf 368653)) (node (lf 66524816023593) (lf 8264961095818015064110) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 1062946279015677972) (lf 7852630117) (lf 7852630117)) (lf 3482023)) (node (node (lf 3691175955) (lf 117658683834454) (lf 3691175955) (lf 3691175955)) (node (lf 14430036103) (lf 9371810780636921724982) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 1107982276497424422) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 9150368766067990708240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978771065159822) (lf 9298167937122211463254) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329169461) (lf 140753863868472) (lf 68727329169461) (lf 68727329169461)) (lf 3342711))) (node (node (node (lf 2617368583) (lf 1008900880973791267) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766697) (lf 963862686750916648) (lf 106114751766697) (lf 106114751766697)) (node (lf 778327) (lf 792723703766220812) (lf 778327) (lf 778327)) (lf 1040507)) (node (node (lf 96216999387275) (lf 1144014371850010678) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 90170020102166) (lf 7986815079) (lf 7986815079)) (lf 3522833)) (node (node (lf 1237129) (lf 1135030259721961507) (lf 1237129) (lf 1237129)) (node (lf 12101532530700077006856) (lf 7822320312737077985344) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 138554371817700) (lf 1153051258119880742) (lf 138554371817700) (lf 138554371817700)) (lf 3391821)) (node (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206673) (lf 140746616168456) (lf 15101206673) (lf 15101206673)) (node (lf 136905641074869) (lf 1153055658179723332) (lf 136905641074869) (lf 136905641074869)) (lf 3441023))) (node (node (node (lf 1122313) (lf 819750794189783086) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305041) (lf 8707745985290935238668) (lf 15101305041) (lf 15101305041)) (lf 141304358953199)) (node (node (lf 9731956877) (lf 105564055928896) (lf 9731956877) (lf 9731956877)) (node (lf 17248559281) (lf 7822284277342989189172) (lf 17248559281) (lf 17248559281)) (node (lf 16577781959) (lf 135249997512726) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 15033958544) (lf 1144050653250650179) (lf 15033958544) (lf 15033958544)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062963873080770640) (lf 16040943791) (lf 16040943791)) (lf 3539291)) (node (node (lf 128104447385737) (lf 9150539902853831098384) (lf 128104447385737) (lf 128104447385737)) (node (lf 1531287650685304900) (lf 9076437670186895654920) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 66528440148023) (lf 1153049061915164752) (lf 66528440148023) (lf 66528440148023)) (lf 900809545336029200))))) (node (node (node (node (node (lf 548869) (lf 963849490866397200) (lf 548869) (lf 548869)) (node (lf 1044928033423917192) (lf 9298122862643030704144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134705007206597) (lf 738665109437841416) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213253971786519593014) (lf 134155988795496) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 79791760605864921497911300) (lf 954870335063883822) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 827459) (lf 9076734909961325903884) (lf 827459) (lf 827459)) (lf 140754603131102)) (node (node (lf 97316510998665) (lf 1135012667535654947) (lf 97316510998665) (lf 97316510998665)) (node (lf 614467) (lf 9298023803242437673012) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 8560036937906308562980) (lf 66528037642341) (lf 66528037642341)) (lf 3260709)) (node (node (lf 1351843) (lf 6641584550441164013584) (lf 1351843) (lf 1351843)) (node (lf 15772246155) (lf 1116998268758130752) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 15973351534) (lf 62129856946281) (lf 62129856946281)) (lf 3473761))) (node (node (node (lf 1597579) (lf 1143993478645571600) (lf 1597579) (lf 1597579)) (node (lf 11879686285) (lf 8264925063722461151272) (lf 11879686285) (lf 11879686285)) (node (lf 135804116066455) (lf 1062946278210371592) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383)) (node (node (lf 13624270987) (lf 963869282075697204) (lf 13624270987) (lf 13624270987)) (node (lf 135252212498582) (lf 9150593961442522431532) (lf 135252212498582) (lf 135252212498582)) (node (lf 1990891) (lf 9076734911060837531662) (lf 1990891) (lf 1990891)) (lf 1157564758855778496)) (node (node (lf 3556941829) (lf 1144024269602144328) (lf 3556941829) (lf 3556941829)) (node (lf 8412670170696942895236) (lf 1116991671688364084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835670185) (lf 127554355527716) (lf 136904835670185) (lf 136904835670185)) (lf 3277107)) (node (node (lf 8412526040113757855906) (lf 8264916043329066860560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040730823) (lf 1008922872280514644) (lf 16040730823) (lf 16040730823)) (node (lf 135256306770130) (lf 13959299128) (lf 135256306770130) (lf 135256306770130)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 92369916395560) (lf 11074084997) (lf 11074084997)) (node (lf 96768768655502) (lf 864783494948585512) (lf 96768768655502) (lf 96768768655502)) (node (lf 1728715) (lf 1153049057083326472) (lf 1728715) (lf 1728715)) (lf 1693419988130267192)) (node (node (lf 774698310208405636) (lf 954863182198366262) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516139) (lf 7896071250339426730030) (lf 516139) (lf 516139)) (node (lf 16443580645) (lf 7674728321559367811092) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 5838921751) (lf 1135024764781297750) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 954863184077553718) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 140748628885542) (lf 68727060930661) (lf 68727060930661)) (lf 3506497)) (node (node (lf 6715398561535624495238) (lf 7822230214356251344912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 9372081014206750490710) (lf 7583965257) (lf 7583965257)) (node (lf 112434676557187076642734132) (lf 8707800059272789360708) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 107213927350316) (lf 9597689991) (lf 9597689991)) (node (lf 864788446912512144) (lf 1134999473396514856) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1827031) (lf 792724803277864972) (lf 1827031) (lf 1827031)) (lf 208915598884980)) (node (node (lf 783705509597364358) (lf 900827140743299136) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8523341879) (lf 9150593962542034059310) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 1107982275423682582) (lf 7449927719) (lf 7449927719)) (lf 3277079)) (node (node (lf 2326548) (lf 1144037459110920259) (lf 2326548) (lf 2326548)) (node (lf 114912455614601) (lf 9298059838636526469184) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371768492) (lf 135251742343224) (lf 138554371768492) (lf 138554371768492)) (lf 3391829)) (node (node (lf 10920724715757726105608) (lf 7896071233846752313360) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7718232147) (lf 13154345028) (lf 7718232147) (lf 7718232147)) (node (lf 9298276040563618513076) (lf 130855172161606) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 774698303698001936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 9371954874934276915216) (lf 3154468875) (lf 3154468875)) (node (lf 1098999269653364884) (lf 1153011673687425032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 134156257230956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9731907717) (lf 1008913530592428078) (lf 9731907717) (lf 9731907717)) (node (lf 65424767508519) (lf 864785693971841068) (lf 65424767508519) (lf 65424767508519)) (node (lf 876579) (lf 17181016076) (lf 876579) (lf 876579)) (lf 141304359002337)) (node (node (lf 11879456905) (lf 1144019869408149568) (lf 11879456905) (lf 11879456905)) (node (lf 1663171) (lf 900818889037381684) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 11812503588) (lf 62129453998121) (lf 62129453998121)) (lf 3260711)) (node (node (lf 55528894308389) (lf 8264898028930557345808) (lf 55528894308389) (lf 55528894308389)) (node (lf 7315480589) (lf 9372081002112122585152) (lf 7315480589) (lf 7315480589)) (node (lf 13577312605488510992464) (lf 1062977067220303976) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195235))) (node (node (node (lf 1089541) (lf 810740295393411107) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1062924286098341896) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150697582724241866934)) (node (node (lf 106507) (lf 98963563118627) (lf 106507) (lf 106507)) (node (lf 66524279136309) (lf 9298276000423524368428) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 738671706507608084) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 12147925139) (lf 116561319690324) (lf 12147925139) (lf 12147925139)) (node (lf 12027736542807803314182) (lf 9372080995515052818484) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150634525732254580904) (lf 135250937036836) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178809)) (node (node (lf 30239724216359) (lf 9371720687753653223440) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729743) (lf 1117009263874408532) (lf 13624729743) (lf 13624729743)) (node (lf 68727329415253) (lf 15570108472) (lf 68727329415253) (lf 68727329415253)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 819749701120606252) (lf 13221601413) (lf 13221601413)) (node (lf 130853629116558) (lf 7896107275837910876200) (lf 130853629116558) (lf 130853629116558)) (node (lf 16980353237) (lf 792711609138135052) (lf 16980353237) (lf 16980353237)) (lf 141303956283625)) (node (node (lf 1171471) (lf 1008906378532118582) (lf 1171471) (lf 1171471)) (node (lf 1581237) (lf 9298023799943902789678) (lf 1581237) (lf 1581237)) (node (lf 15906676933) (lf 9002947938064399990804) (lf 15906676933) (lf 15906676933)) (lf 3211535)) (node (node (lf 12282159239) (lf 1144031966183538774) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 9150593966940080570422) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194605) (lf 108862791794726) (lf 7584194605) (lf 7584194605)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 9297969740255699828752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 9298276029010826690656) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 130855037943876) (lf 139104664576213) (lf 139104664576213)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 1135001675037114412) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 9372080988917983051816) (lf 7717953587) (lf 7717953587)) (node (lf 193520556818512) (lf 11812306956) (lf 193520556818512) (lf 193520556818512)) (lf 17249050869)) (node (node (lf 44531361898505) (lf 963875879145439267) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 107762206408726) (lf 16040927463) (lf 16040927463)) (lf 3440925)) (node (node (lf 157236471185422) (lf 138551552344176) (lf 157236471185422) (lf 157236471185422)) (node (lf 128106595131529) (lf 954868681635692608) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856897071) (lf 13154779204) (lf 62129856897071) (lf 62129856897071)) (lf 3408215)) (node (node (lf 92919941079177) (lf 9371810759746200797200) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309215443) (lf 16375570548) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040562678857908) (lf 127557308317776) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 810737552788455440)))) (node (node (node (node (lf 1335429) (lf 107212048302096) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9298275985030361579536) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 8707610875103090622472) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440087) (lf 135256305746036) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13490069641) (lf 1135002771931029550) (lf 13490069641) (lf 13490069641)) (node (lf 65424633159703) (lf 900814490990870572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 1153003977508569102) (lf 1925349) (lf 1925349)) (lf 141304358772929)) (node (node (lf 7674638247921714299016) (lf 963880284506996808) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4899512325) (lf 9298113875234985246772) (lf 4899512325) (lf 4899512325)) (node (lf 108807456308923179341512744) (lf 11006312484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457321)) (node (node (lf 88255274414894044026257412) (lf 9371702673355143708688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315431437) (lf 9298122893429356281928) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792662138960) (lf 1099008063262589036) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 864783491727163427) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 9297969753449839362088) (lf 61026049777679) (lf 61026049777679)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (lf 66528440393833)) (node (node (lf 3020038157) (lf 1116991674574110772) (lf 3020038157) (lf 3020038157)) (node (lf 35737953542185) (lf 8264952088618760306734) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852597349) (lf 96766955814932) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 14295670933) (lf 1135023667417153620) (lf 14295670933) (lf 14295670933)) (node (lf 15503794375) (lf 864791191529979958) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261412394) (lf 11812519974) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391803)) (node (node (lf 88859811120685952419553314) (lf 7822203192758487072784) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071978771065159878) (lf 9372081013107238862932) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 66528306044981) (lf 2097208) (lf 66528306044981) (lf 66528306044981)) (lf 3211639))) (node (node (node (lf 1543577607) (lf 900827139401121836) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783081) (lf 954855487496159272) (lf 106114751783081) (lf 106114751783081)) (node (lf 8523620447) (lf 7231790286609372577804) (lf 8523620447) (lf 8523620447)) (lf 140754200477928)) (node (node (lf 3154239499) (lf 1116992774085738550) (lf 3154239499) (lf 3154239499)) (node (lf 2072757) (lf 8265042160611307880494) (lf 2072757) (lf 2072757)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845)) (lf 3408145)) (node (node (lf 963870385950048390) (lf 123158389456992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12101532530700077023300) (lf 1135007169977909302) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8389500973) (lf 127554489745446) (lf 8389500973) (lf 8389500973)) (lf 3342663)) (node (node (lf 57727112241189) (lf 7822239221555506102288) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 1144050653250650224) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028021) (lf 1153049061109858372) (lf 139104933028021) (lf 139104933028021)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 1144021519279570988) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 23623114832) (lf 1062926485121597452) (lf 23623114832) (lf 23623114832)) (lf 14093884496544902398014)) (node (node (lf 1225023080250851336) (lf 1008911876090257472) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 21475369022) (lf 9297978767246163886132) (lf 21475369022) (lf 21475369022)) (node (lf 16577847527) (lf 129752439291926) (lf 16577847527) (lf 16577847527)) (lf 3359007)) (node (node (lf 1843345) (lf 1135043456478969976) (lf 1843345) (lf 1843345)) (node (lf 1044945627757707400) (lf 8265105220901695832128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503521126143666995246) (lf 1098987172541661254) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3391835)) (node (node (lf 128104447402121) (lf 9371846788543219826704) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158341) (lf 9076428662987640897544) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 135253889826896) (lf 69827109511255) (lf 69827109511255)) (lf 864780748316999696)))) (node (node (node (node (lf 1335431) (lf 1134996725959720976) (lf 1335431) (lf 1335431)) (node (lf 1351139264859291684) (lf 7379472340983537303592) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12618104422856248672326) (lf 891809492369981448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805995245751) (lf 1153056760107286632) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1138699) (lf 900818886352986164) (lf 1138699) (lf 1138699)) (node (lf 93696104730988573316399126) (lf 9298113870836938735660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925351) (lf 140747018272782) (lf 1925351) (lf 1925351)) (lf 141303956119745)) (node (node (lf 14161191059) (lf 109964249923656) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853765) (lf 1008905280094470196) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 107763145932836) (lf 128108608430249) (lf 128108608430249)) (lf 3506477)) (node (node (lf 99517145063557) (lf 7084324422609508073488) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495254455284170764) (lf 1135017065582559304) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7986896947) (lf 936856480001851448) (lf 7986896947) (lf 7986896947)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 900827139132686376) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 819747498674798632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 9076734907762302648328) (lf 1810643) (lf 1810643)) (lf 1693419988264583272)) (node (node (lf 95117487743115) (lf 1144021519816441908) (lf 95117487743115) (lf 95117487743115)) (node (lf 11511308769138242404404) (lf 819750797209681966) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 7315693605) (lf 1098975076034707476) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 5838659603) (lf 117655261069379) (lf 5838659603) (lf 5838659603)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723322570) (lf 140749300875302) (lf 130857723322570) (lf 130857723322570)) (lf 3375425)) (node (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978771065127054) (lf 9371954913417183887446) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 112434676557187077582389332) (lf 140753998102584) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3424633))) (node (node (node (lf 4764852231) (lf 1008900885470511148) (lf 4764852231) (lf 4764852231)) (node (lf 97318390276241) (lf 9371909852132142661672) (lf 97318390276241) (lf 97318390276241)) (node (lf 1040479) (lf 738667308461096972) (lf 1040479) (lf 1040479)) (lf 1007731)) (node (node (lf 9731956875) (lf 1144014369366499382) (lf 9731956875) (lf 9731956875)) (node (lf 532543) (lf 9150548926545760272430) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 792724803948953622) (lf 7047274567) (lf 7047274567)) (lf 3178773)) (node (node (lf 1220745) (lf 1135030262339436640) (lf 1220745) (lf 1220745)) (node (lf 114912455614661) (lf 7896107289032050409536) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 1441848) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457357)) (node (node (lf 31338833158153) (lf 9297978747454954586128) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085524113) (lf 108863463317574) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 1153056757691367492) (lf 139104664461525) (lf 139104664461525)) (lf 3473791))) (node (node (node (lf 40133315338245) (lf 864786790262095907) (lf 40133315338245) (lf 40133315338245)) (node (lf 11363446580124630417428) (lf 810742498443296812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 17248821469) (lf 1153029266142167052) (lf 17248821469) (lf 17248821469)) (lf 141304358953183)) (node (node (lf 9731956873) (lf 105560633008192) (lf 9731956873) (lf 9731956873)) (node (lf 2105537) (lf 7896071253637961613364) (lf 2105537) (lf 2105537)) (node (lf 16577781927) (lf 17181098006) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 303139) (lf 1144052854756982908) (lf 303139) (lf 303139)) (node (lf 876619) (lf 1008911877164236864) (lf 876619) (lf 876619)) (node (lf 17114718439) (lf 1071971072335528016) (lf 17114718439) (lf 17114718439)) (lf 3318163)) (node (node (lf 128104984289417) (lf 9298113855443775946768) (lf 128104984289417) (lf 128104984289417)) (node (lf 1531270608053633044) (lf 1152999579059339272) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975260759) (lf 1153051260938453072) (lf 69826975260759) (lf 69826975260759)) (lf 900827137522073616))))) (node (node (node (node (node (lf 548871) (lf 1008885487810928656) (lf 548871) (lf 548871)) (node (lf 1044931881915957384) (lf 1008885488885170192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 121510330671253) (lf 90169080578056) (lf 121510330671253) (lf 121510330671253)) (node (lf 113038991888536552793096246) (lf 135255500439656) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9740205152082650513412) (lf 963865983540641827) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772796967) (lf 7822284272944942678060) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 1153035863212032012) (lf 942183) (lf 942183)) (lf 140754603065566)) (node (node (lf 11879456909) (lf 1135012670153392192) (lf 11879456909) (lf 11879456909)) (node (lf 680003) (lf 9371810779537410097204) (lf 680003) (lf 680003)) (node (lf 57731139051561) (lf 8707610890496253411364) (lf 57731139051561) (lf 57731139051561)) (lf 3309861)) (node (node (lf 1368227) (lf 6715371526736136437776) (lf 1368227) (lf 1368227)) (node (lf 5436432397) (lf 1135012667536048192) (lf 5436432397) (lf 5436432397)) (node (lf 62129856946257) (lf 16376004724) (lf 62129856946257) (lf 62129856946257)) (lf 3490145))) (node (node (node (lf 1335443) (lf 1144021517400522768) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 9297942731852075089960) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951430) (lf 140749300629512) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372063017957968363734)) (node (node (lf 111060205011083) (lf 963877534721294388) (lf 111060205011083) (lf 111060205011083)) (node (lf 135252212498582) (lf 9298167914032467279916) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925315) (lf 1153035863346249742) (lf 1925315) (lf 1925315)) (lf 1157563659344150720)) (node (node (lf 5704425477) (lf 963886881576763476) (lf 5704425477) (lf 5704425477)) (node (lf 1026937276495052932) (lf 1135006070466281524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129425608) (lf 129753378816036) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424565)) (node (node (lf 8412490009117514285188) (lf 774698308261478416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027382927) (lf 9150593983432754987092) (lf 14027382927) (lf 14027382927)) (node (lf 2007157) (lf 1062963868517138488) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 1134999476013858856) (lf 13221568645) (lf 13221568645)) (node (lf 130853696299174) (lf 9150449844055423057960) (lf 130853696299174) (lf 130853696299174)) (node (lf 122060556353738) (lf 1153051256106614792) (lf 122060556353738) (lf 122060556353738)) (lf 141303956300021)) (node (node (lf 94567664820362) (lf 954870335600754742) (lf 94567664820362) (lf 94567664820362)) (node (lf 1007679) (lf 8265006131814288850990) (lf 1007679) (lf 1007679)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 3260681)) (node (node (lf 10256777044238822162438) (lf 1135024766928781398) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729796874311) (lf 963870383332311094) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194661) (lf 7674728331454972461094) (lf 7584194661) (lf 7584194661)) (lf 3522881)) (node (node (lf 8486322024707362447522) (lf 8264952072126085890064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436416017) (lf 1117015860944175200) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028083) (lf 1153035866970128452) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1116987276527599660) (lf 10134560903) (lf 10134560903)) (node (lf 864788446778294416) (lf 1144006672785473576) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 17114587351) (lf 7674593209172499939340) (lf 17114587351) (lf 17114587351)) (lf 208915598884972)) (node (node (lf 1187857) (lf 954868685058244672) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 140749300744214) (lf 7986798663) (lf 7986798663)) (lf 3293463)) (node (node (lf 2326540) (lf 1144037463741677664) (lf 2326540) (lf 2326540)) (node (lf 128106595147913) (lf 9371846814931498893376) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 17181311032) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 10920940896786378440740) (lf 864770300809052176) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430150867) (lf 140750642700356) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 134153707094086) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 774708755769425936)))) (node (node (node (node (lf 1106053) (lf 79172353679376) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 1116971880479064080) (lf 7181033515) (lf 7181033515)) (node (lf 1098995421161226388) (lf 747672308692598792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672231) (lf 135255768875116) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11342520453) (lf 95665028186147) (lf 11342520453) (lf 11342520453)) (node (lf 65424767508503) (lf 9150449846254446313516) (lf 65424767508503) (lf 65424767508503)) (node (lf 942147) (lf 1153049057351761932) (lf 942147) (lf 942147)) (lf 141304359002305)) (node (node (lf 14026940553) (lf 1144019866924638272) (lf 14026940553) (lf 14026940553)) (node (lf 1728707) (lf 9298059832039456702516) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 1044931881579905060) (lf 66527500509225) (lf 66527500509225)) (lf 3309863)) (node (node (lf 29140078338053) (lf 756683909751963664) (lf 29140078338053) (lf 29140078338053)) (node (lf 7315529797) (lf 954873079682203720) (lf 7315529797) (lf 7315529797)) (node (lf 1657386792662171752) (lf 1071984266475061352) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3228003))) (node (node (node (lf 872488965) (lf 810740302842593320) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 8264952085320225423400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553853078) (lf 140746615619592) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9372063017957162926262)) (node (node (lf 1140957189) (lf 98966986162228) (lf 1140957189) (lf 1140957189)) (node (lf 35737953558569) (lf 9372080991117006307372) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 90169885884436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227907)) (node (node (lf 14295408787) (lf 1117009266760155220) (lf 14295408787) (lf 14295408787)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129196200) (lf 17181212708) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211577)) (node (node (lf 30239724199943) (lf 6641611572038928285712) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040681615) (lf 1135023662652325972) (lf 16040681615) (lf 16040681615)) (node (lf 68727329415221) (lf 15972810808) (lf 68727329415221) (lf 68727329415221)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 878301994438541356) (lf 13221666949) (lf 13221666949)) (node (lf 97318524526761) (lf 8265042157312772997160) (lf 97318524526761) (lf 97318524526761)) (node (lf 138553499295956) (lf 9076437672385918910476) (lf 138553499295956) (lf 138553499295956)) (lf 1153058410315284712)) (node (node (lf 1140973579) (lf 1008913531129298998) (lf 1140973579) (lf 1140973579)) (node (lf 1581229) (lf 9371810776238875213870) (lf 1581229) (lf 1581229)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901)) (lf 3244303)) (node (node (lf 14429642887) (lf 123152819290147) (lf 14429642887) (lf 14429642887)) (node (lf 44535120437257) (lf 9298167919530025418806) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501029) (lf 114360350015526) (lf 8389501029) (lf 8389501029)) (lf 3211591)) (node (node (lf 1384489) (lf 9371756716550672252944) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 9372063005305799114848) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706483601589) (lf 134153572876356) (lf 134706483601589) (lf 134706483601589)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 1135001672419401772) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 7084333445201925619756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 193520556818512) (lf 1062946278478807052) (lf 193520556818512) (lf 193520556818512)) (lf 17249050861)) (node (node (lf 44531361882121) (lf 963875884313002048) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223028280) (lf 7379517383576880857140) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577798375) (lf 108861718052886) (lf 16577798375) (lf 16577798375)) (lf 3473693)) (node (node (lf 157236471513110) (lf 139648916504688) (lf 157236471513110) (lf 157236471513110)) (node (lf 128107132035209) (lf 9150539929242110165056) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574767) (lf 1044942877501489220) (lf 69826572574767) (lf 69826572574767)) (lf 3424599)) (node (node (lf 128104447402149) (lf 8265042144118633463824) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430134419) (lf 2097275) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 129756331606096) (lf 2023543) (lf 2023543)) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 1116982327450206224) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 9372062961325334003728) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 1153012773199069192) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 17181868148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 110512261177481) (lf 819754099167117364) (lf 110512261177481) (lf 110512261177481)) (node (lf 93694038668630720082395158) (lf 9298059827641410191404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885)) (lf 141304224751841)) (node (node (lf 1543675923) (lf 1008916280780783688) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692805) (lf 8265105214304626065460) (lf 46734143692805) (lf 46734143692805)) (node (lf 108807751456828358694338600) (lf 1044925280483213348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309867)) (node (node (lf 99517413531813) (lf 6420241635954756255760) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495254455284219972) (lf 9150593976835685220424) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1657386792527921232) (lf 140753327489132) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 864783498371137576) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 9371756729744811786280) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1007711) (lf 1153030365385375752) (lf 1007711) (lf 1007711)) (lf 66528440393785)) (node (node (lf 3020005381) (lf 1135006073083625524) (lf 3020005381) (lf 3020005381)) (node (lf 66524816023605) (lf 810743597954924590) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 11812372500) (lf 7047258181) (lf 7047258181)) (lf 3416479)) (node (node (lf 954862087049461892) (lf 1144030862041055299) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1044931881714122790) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999913480043151502) (lf 1008923971792142422) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 66528305913909) (lf 140753058463800) (lf 66528305913909) (lf 66528305913909)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 954870334929666092) (lf 2617319431) (lf 2617319431)) (node (lf 97318524493969) (lf 9150539916047970631720) (lf 97318524493969) (lf 97318524493969)) (node (lf 794719) (lf 81373255860236) (lf 794719) (lf 794719)) (lf 140754200461544)) (node (node (lf 3154239495) (lf 1135007172595253302) (lf 3154239495) (lf 3154239495)) (node (lf 2072749) (lf 9298059828740921819182) (lf 2072749) (lf 2072749)) (node (lf 9003074085041038983332) (lf 17181081620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440913)) (node (node (lf 1237141) (lf 1117015860944044099) (lf 1237141) (lf 1237141)) (node (lf 12101532526851584983048) (lf 1144014369366868022) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127639725) (lf 129753513033766) (lf 139104127639725) (lf 139104127639725)) (lf 3424585)) (node (node (lf 31338833174537) (lf 8264961079325340647440) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206729) (lf 1144052852273938544) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 1153051260133146692) (lf 136905641205973) (lf 136905641205973)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 810743601377476654) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 7379508371979579588652) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101321425) (lf 140746884055052) (lf 15101321425) (lf 15101321425)) (lf 14093884496544365527102)) (node (node (lf 1225023080250834952) (lf 1008913531800387648) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 21475369016) (lf 9371765743541136310324) (lf 21475369016) (lf 21475369016)) (node (lf 16040911047) (lf 130851950936086) (lf 16040911047) (lf 16040911047)) (lf 3408159)) (node (node (lf 1843393) (lf 1135043458626453624) (lf 1843393) (lf 1843393)) (node (lf 1044949476249747592) (lf 963875880890449984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718443) (lf 13960085584) (lf 17114718443) (lf 17114718443)) (lf 3473755)) (node (node (lf 97318121808009) (lf 8265096187314162008080) (lf 97318121808009) (lf 97318121808009)) (node (lf 64327135158293) (lf 1152998479547695112) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 17181573200) (lf 69827109511223) (lf 69827109511223)) (lf 864770297789153296)))) (node (node (node (node (lf 1597575) (lf 1134986279256612880) (lf 1597575) (lf 1597575)) (node (lf 1351139264859291660) (lf 8264916056523206393896) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12617996332616565440534) (lf 936845488643768328) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323415) (lf 1153055660864077932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1006739467) (lf 900827139937992756) (lf 1006739467) (lf 1006739467)) (node (lf 12282282134) (lf 8265105209906579554348) (lf 12282282134) (lf 12282282134)) (node (lf 1990887) (lf 107761669537806) (lf 1990887) (lf 1990887)) (lf 1157564759124410592)) (node (node (lf 115458788458643) (lf 1135017065582231619) (lf 115458788458643) (lf 115458788458643)) (node (lf 1026937276696404162) (lf 9150593965840568942644) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899593) (lf 1153029267752779812) (lf 136904835899593) (lf 136904835899593)) (lf 3359023)) (node (node (lf 125906229469349) (lf 7379472327789397770256) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027415751) (lf 1144024264971518024) (lf 14027415751) (lf 14027415751)) (node (lf 111830139851395719213236274) (lf 13153894456) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 954855490918711336) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 7379562412976084877352) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810635) (lf 1153035862943596552) (lf 1810635) (lf 1810635)) (lf 13872496543863466164280)) (node (node (lf 95117487743109) (lf 864791194952532022) (lf 95117487743109) (lf 95117487743109)) (node (lf 11511308765289750364200) (lf 9297978763947629002798) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852564517) (lf 882786895388934164) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 47832446984211) (lf 117660831318102) (lf 47832446984211) (lf 47832446984211)) (node (lf 1646665) (lf 900819988549009462) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 11140530214) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 96218610196615) (lf 6715425569931664982032) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770662473870) (lf 1117010363386036310) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 112434676557187077582389300) (lf 108864805060676) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 1008900880973979692) (lf 2617434119) (lf 2617434119)) (node (lf 106114751733905) (lf 1008898683024703528) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101321431) (lf 90169349013516) (lf 15101321431) (lf 15101321431)) (lf 1007723)) (node (node (lf 11745239183) (lf 900825483422728227) (lf 11745239183) (lf 11745239183)) (node (lf 8523358271) (lf 9298122879135705120814) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 91269531746326) (lf 7047274535) (lf 7047274535)) (lf 3195157)) (node (node (lf 10067542152) (lf 1135030259721961539) (lf 10067542152) (lf 10067542152)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 127555160834104) (lf 130307833233580) (lf 130307833233580)) (lf 3490125)) (node (node (lf 57728185999397) (lf 9371765723749927010320) (lf 57728185999397) (lf 57728185999397)) (node (lf 123159329702032) (lf 17181311099) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664330421) (lf 114362497499206) (lf 139104664330421) (lf 139104664330421)) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 864786796906020910) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716797751741530148) (lf 7084369473998944649260) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17248821457) (lf 114358605185036) (lf 17248821457) (lf 17248821457)) (lf 141304358887647)) (node (node (lf 11879456911) (lf 107215269527616) (lf 11879456911) (lf 11879456911)) (node (lf 17248559281) (lf 8265006135112823734324) (lf 17248559281) (lf 17248559281)) (node (lf 15503777959) (lf 792724804888477732) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 319523) (lf 1144052852273938499) (lf 319523) (lf 319523)) (node (lf 614411) (lf 9150593972437638709312) (lf 614411) (lf 614411)) (node (lf 140203773452463) (lf 140751448440912) (lf 140203773452463) (lf 140203773452463)) (lf 3375457)) (node (node (lf 792726454291169416) (lf 9371900831738748370960) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1531287650685304852) (lf 1153003977105915912) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 65428660084791) (lf 1153055658985029712) (lf 65428660084791) (lf 65428660084791)) (lf 954852740864573456))))) (node (node (node (node (node (lf 286739) (lf 1008895936393117712) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 9150593946049359642640) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269653364932) (lf 8560027915313891016712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 17181769832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11342520455) (lf 1008901980485435427) (lf 11342520455) (lf 11342520455)) (node (lf 34638441930791) (lf 7896071249239915102252) (lf 34638441930791) (lf 34638441930791)) (node (lf 843843) (lf 129751768203276) (lf 843843) (lf 843843)) (lf 140204243271902)) (node (node (lf 14026940557) (lf 1135012667535679552) (lf 14026940557) (lf 14026940557)) (node (lf 1614019) (lf 7896107282434980642868) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 1153012775078117412) (lf 66528037642313) (lf 66528037642313)) (lf 3162407)) (node (node (lf 29140078370853) (lf 7084306408210998558736) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315480645) (lf 1144019866925006912) (lf 7315480645) (lf 7315480645)) (node (lf 62129856913489) (lf 16510222454) (lf 62129856913489) (lf 62129856913489)) (lf 3514795))) (node (node (node (lf 1597587) (lf 774711505823563816) (lf 1597587) (lf 1597587)) (node (lf 11611185293) (lf 6715425583125804515368) (lf 11611185293) (lf 11611185293)) (node (lf 999917328870719638) (lf 9127264264) (lf 999917328870719638) (lf 999917328870719638)) (lf 9372063017957968363702)) (node (node (lf 1155085) (lf 1008905279020490804) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 9371954890327439704108) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 5704687637) (lf 1008922877850550356) (lf 5704687637) (lf 5704687637)) (node (lf 1630279) (lf 1144013269855240244) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 130852890460196) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 9150359758868735950864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845521) (lf 9298167936022699835476) (lf 16040845521) (lf 16040845521)) (node (lf 66528306159701) (lf 1098992666072973368) (lf 66528306159701) (lf 66528306159701)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 1135014319756378152) (lf 10000375941) (lf 10000375941)) (node (lf 130853696299150) (lf 9298023796645367906344) (lf 130853696299150) (lf 130853696299150)) (node (lf 15101305045) (lf 1153052355618258952) (lf 15101305045) (lf 15101305045)) (lf 136905775554793)) (node (node (lf 94567463469188) (lf 963870386754863158) (lf 94567463469188) (lf 94567463469188)) (node (lf 417835) (lf 864786793483468846) (lf 417835) (lf 417835)) (node (lf 15638241445) (lf 108861583835156) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 12282159251) (lf 1144031964036055126) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 9298122883533751631926) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389533805) (lf 107763280150566) (lf 8389533805) (lf 8389533805)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 810727105280507920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 1135030259722092640) (lf 7584096337) (lf 7584096337)) (node (lf 136905641320661) (lf 127556503011396) (lf 136905641320661) (lf 136905641320661)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1116999921515298860) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 9298275998224501112872) (lf 3691421747) (lf 3691421747)) (node (lf 2089183) (lf 96766418944012) (lf 2089183) (lf 2089183)) (lf 141304224719085)) (node (node (lf 9346855575561) (lf 954868679756505152) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 10066788374) (lf 7986798631) (lf 7986798631)) (lf 3375389)) (node (node (lf 19059081228) (lf 136350381572208) (lf 19059081228) (lf 19059081228)) (node (lf 128107132035269) (lf 7896161332227578953792) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574827) (lf 891820490170613828) (lf 69826572574827) (lf 69826572574827)) (lf 3539285)) (node (node (lf 10920940896786378424328) (lf 9150449830861283524624) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16309199059) (lf 13288562758) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 135253218738246) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 878296495001272336)))) (node (node (node (node (lf 1138821) (lf 89619862257680) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1134986279256981520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653250196) (lf 91268592222216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672215) (lf 17181802604) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13490004101) (lf 95668451278894) (lf 13490004101) (lf 13490004101)) (node (lf 30239992635415) (lf 9298023798844391161900) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358969569)) (node (node (lf 114910844559497) (lf 1144021520621748288) (lf 114910844559497) (lf 114910844559497)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 1062946280089419812) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)) (node (node (lf 88255274378863047984037892) (lf 9150341744470226436112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436383245) (lf 963880278936961096) (lf 5436383245) (lf 5436383245)) (node (lf 13577312605488510992464) (lf 140753059053672) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 810740296400142376) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 810740299420041256) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372058511608756486326)) (node (node (lf 3020038157) (lf 98963563241524) (lf 3020038157) (lf 3020038157)) (node (lf 66524816023607) (lf 7084360467899201519662) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 8707601874500905631764) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 12147925125) (lf 1117009263874179139) (lf 12147925125) (lf 12147925125)) (node (lf 12027736550504384708614) (lf 7896071254737473241142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020815994978472) (lf 1153051257985663012) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3277113)) (node (node (lf 56628540203047) (lf 7084333429808762830864) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966907023) (lf 1144030862041284692) (lf 14966907023) (lf 14966907023)) (node (lf 68727597867093) (lf 16375513144) (lf 68727597867093) (lf 68727597867093)) (lf 3195253))) (node (node (node (lf 13221798021) (lf 864785690750451747) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 900812291967615016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1152999579327774732) (lf 1826911) (lf 1826911)) (lf 140754200477940)) (node (node (lf 1140973575) (lf 100066497790006) (lf 1140973575) (lf 1140973575)) (node (lf 2072769) (lf 7822320302841473335342) (lf 2072769) (lf 2072769)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845)) (lf 3293455)) (node (node (lf 14429905047) (lf 123156241973344) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 8707800042780114944038) (lf 68726792429613) (lf 68726792429613)) (lf 3260743)) (node (node (lf 31338833174565) (lf 7084369458605781860368) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750363153) (lf 9372081019704308629600) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028069) (lf 135253084520516) (lf 139104933028069) (lf 139104933028069)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 1135014320024813612) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 23623114846) (lf 140749300662284) (lf 23623114846) (lf 23623114846)) (lf 1153060609204256988)) (node (node (lf 1224988445433233416) (lf 963875879145463872) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 175926223028280) (lf 8264961099116549947444) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 114359276273686) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 157236471513102) (lf 139646433361987) (lf 157236471513102) (lf 157236471513102)) (node (lf 1044949476249747652) (lf 9298113881832055013440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438324271) (lf 13288996934) (lf 69826438324271) (lf 69826438324271)) (lf 3539287)) (node (node (lf 97318121824393) (lf 9150485859658302554128) (lf 97318121824393) (lf 97318121824393)) (node (lf 8929188018558074372242) (lf 792710509358055432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440377431) (lf 130855843250256) (lf 66528440377431) (lf 66528440377431)) (lf 819734301515366416)))) (node (node (node (node (lf 1138823) (lf 1116971880478695440) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 9372080975723843518480) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426781003799) (lf 96766150508552) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 17181884534) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13490266249) (lf 864790095440904244) (lf 13490266249) (lf 13490266249)) (node (lf 93696104730989123407855654) (lf 8265096202707324796972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 1153011674090078222) (lf 1876163) (lf 1876163)) (lf 141304224751809)) (node (node (lf 3422724115) (lf 109962102440008) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115941660810297348) (lf 963869283820683316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 1062939679261130788) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375405)) (node (node (lf 95119098552453) (lf 6641602564839673528336) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495239061718728716) (lf 9298167929425630068808) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1990771) (lf 140753461706862) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 864783491928686632) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 7084369471799921393704) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1558312547588390986) (lf 114358336749576) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 66528440295481)) (node (node (lf 106501) (lf 1135014320561684532) (lf 106501) (lf 106501)) (node (lf 66524279119913) (lf 7896026214343152943150) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258149) (lf 1044931880506163220) (lf 7047258149) (lf 7047258149)) (lf 3449251)) (node (node (lf 1237015) (lf 1008923970718318659) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 9298023804341949300790) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 1098975077242667046) (lf 15906726091) (lf 15906726091)) (lf 3522875)) (node (node (lf 88859811120682653817520134) (lf 783705507516235792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071971074081079438) (lf 9150593984532266614870) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727329300533) (lf 140753326932024) (lf 68727329300533) (lf 68727329300533)) (lf 3277175))) (node (node (node (lf 1543626759) (lf 963864889196724268) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783057) (lf 9298113868637915480104) (lf 106114751783057) (lf 106114751783057)) (node (lf 8523604055) (lf 8707529812508821061644) (lf 8523604055) (lf 8523604055)) (lf 1024123)) (node (node (lf 9961448974183116652550) (lf 1135014320695902262) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592311) (lf 9298113871936450363438) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1153055654958497812) (lf 7449944167) (lf 7449944167)) (lf 3457297)) (node (node (lf 10134659209) (lf 1117015865977405536) (lf 10134659209) (lf 10134659209)) (node (lf 12101532530700077023240) (lf 9372080996614564446262) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 139104127590573) (lf 17181229094) (lf 139104127590573) (lf 139104127590573)) (lf 3457353)) (node (node (lf 57728185999399) (lf 819734304535265296) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399313) (lf 9127813128) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205941) (lf 1153052359644790852) (lf 136905641205941) (lf 136905641205941)) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 819750800632234030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 7822230229749414133804) (lf 64325255864341) (lf 64325255864341)) (node (lf 17248821471) (lf 107761535320076) (lf 17248821471) (lf 17248821471)) (lf 115457101795695841518534718)) (node (node (lf 79724190736521) (lf 105560632983587) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581233) (lf 7379562419573154644020) (lf 1581233) (lf 1581233)) (node (lf 16040911015) (lf 134150485868566) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 15101075601) (lf 1144050655733727352) (lf 15101075601) (lf 15101075601)) (node (lf 1044949476249731208) (lf 9150548936441364922432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 1044949474571255888) (lf 140203773485231) (lf 140203773485231)) (lf 3490139)) (node (node (lf 128104984289445) (lf 954842293356625936) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135043605) (lf 792711608869699592) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440279095) (lf 8707908152260916215888) (lf 66528440279095) (lf 66528440279095)) (lf 878307490117713936)))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 1351139264859242508) (lf 774711502401011752) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 135804116164807) (lf 11812274184) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 1153056760912593012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 16510279846) (lf 9298122878036193493036) (lf 16510279846) (lf 16510279846)) (node (lf 1892547) (lf 108861181181966) (lf 1892547) (lf 1892547)) (lf 1157564759124410560)) (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 954873085387358340) (lf 9298167918430513791028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835899561) (lf 108862657576996) (lf 136904835899561) (lf 136904835899561)) (lf 3457327)) (node (node (lf 125906229502117) (lf 7822194185559232315408) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730827) (lf 9372081006510169096264) (lf 16040730827) (lf 16040730827)) (node (lf 16577896691) (lf 140750642249784) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1008898686447255592) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 7896071247040891846696) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827027) (lf 127552476479496) (lf 1827027) (lf 1827027)) (lf 1693419988264583224)) (node (node (lf 774698310208405636) (lf 864791188510081078) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511308769138242404392) (lf 7379562416274619760686) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6778560549) (lf 936830091722686484) (lf 6778560549) (lf 6778560549)) (lf 3383707)) (node (node (lf 3691175943) (lf 1117010366271782998) (lf 3691175943) (lf 3691175943)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194667) (lf 1044926379994841126) (lf 7584194667) (lf 7584194667)) (lf 3440961)) (node (node (lf 100617059360903) (lf 7084360451406527102992) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 1135024762163953750) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582258228) (lf 1153030369411907652) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3539321))) (node (node (node (lf 4764917767) (lf 1008913530458210348) (lf 4764917767) (lf 4764917767)) (node (lf 864788446912544936) (lf 9298167911833444024360) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1843423) (lf 8707601870102859120652) (lf 1843423) (lf 1843423)) (lf 2072701)) (node (node (lf 11745222795) (lf 900825489529700416) (lf 11745222795) (lf 11745222795)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 96767090032662) (lf 7986864231) (lf 7986864231)) (lf 3277077)) (node (node (lf 19059081228) (lf 1135030264486920288) (lf 19059081228) (lf 19059081228)) (node (lf 110514274869385) (lf 900825486107148352) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817644) (lf 129754184122424) (lf 138554371817644) (lf 138554371817644)) (lf 3539277)) (node (node (lf 57727112224777) (lf 7379562399781945344016) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 108859906113592) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 8707800060372300988486) (lf 134705544077493) (lf 134705544077493)) (lf 3539327))) (node (node (node (lf 9740061023700435124228) (lf 864786790463569966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363716797751741530132) (lf 8264961094718503436332) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1153045214564942032) (lf 8707800028486463782924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1153061708850118878)) (node (node (lf 14026940559) (lf 1116998271643877440) (lf 14026940559) (lf 14026940559)) (node (lf 565315) (lf 864790092018352180) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 747687701855387684) (lf 1908841) (lf 1908841)) (lf 3178789)) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 1925323) (lf 9298167925027583557696) (lf 1925323) (lf 1925323)) (node (lf 17114718383) (lf 15570698344) (lf 17114718383) (lf 17114718383)) (lf 3408225)) (node (node (lf 1044931881915957412) (lf 8265105194513416765456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 134704470319301) (lf 6125057697579801018376) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975162455) (lf 129757942218856) (lf 69826975162455) (lf 69826975162455)) (lf 954842291477438480))))))
set_option maxRecDepth 524288 in
private def p24435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc164426d8e4609b2107c715041d002e357800a8d5b1ab400546a78d4e002a358c6b100151ace359800a9de3018478144bb86123bc20c7c4bb031d3b1e0308ec698a700e462944b783ba12da751c3071d453a4e1838e929d230c1c7484e95860e3a520e3c185038d07160c281c4834f060c0d341a38306068a0d2c1830349070e0c281c2863f0c1c18f433b86120cea1f7c30d07dd0c861838320863b0c1c18e4f1b88ce3c6a039c4f900e539de03a8e769d1b0c1c7464f458052127c0e3451587ca10920dbc4dd02fa14540db4efb808a0c2477d4f438a6a15627a0c2d104c91bbe37782c90f0e1cd2387c7390e1d3c860eb8f209e6b13cc79a4e218a6a388279fc4650d0d3bbe0eb8eee9d93075c31b8ec90a2b3aec28a4f3d87f23cee3bf87638f921d8a202ce5905d9046e08d8444880310142004f3982fa08cc0da431785fe0c5a79bc17d036d3c860be84dd1e413cd633c86249e1313247844f3381be00a2798c53708893c6e2bf86868843108478d44238e1e123c39c8792875f0ebc2224073861201cc211833a9ddb0174776460583aa015427386350c093a862298ea09e5f07ec2944f2d84ee18d479543bb860e13140228320876f0edc22083ba9e5707543dac28b01923b22364c7c10d911e763da879c8e631f5439882c89e53117c23f4f0b89823c2a738c27707ee04a23dcc1851ce1181676485990c0a1ee4387440f8c2a0a8a206c40d0876103a793c61508550c8e18383229e4b110c22084249e47011c09a4f21851206da78fc30700960c82111c22301893b260be8ec89e3b04540a244a389461d4278dc41f08893c6623184449e2f011c0604f158c0e12b23e1c4670d0d1ee639c87b88f171f0c3c5848e839306140e44f1389de14a2788c01f018d3c3e0b98a609e1b05f402a8ec989ce3b22785c5350ab910b621685589e13167c33385e09e0f1ba437a4f0582fa139c14981b69e0705f427481b69e031dfc2364eff850610443154efd809a057277dc4cf06413bbe144863904ee032477744a38ef61c32216c4a30bc110ae215843f08593be61f284289def167c26784ac9de73bcc0a24e4b860e392a77ac0471d993bce371874e8d8f1dec3634ef189f201a419d44b782f612da777c17d1ddd145e0be828b03ae06dc75d85168d9b1ed43664eef89ba01740db4eed82fa045414481b7028a1c2c371c79f0dc53bae32c845305d219cc774ce3702d93b9e2318331084939c603a8e709dcb0d9c2628524834318443404049830601240d045eb85b6179622a8eaa8ac717ac24a85e48abf158c249855e9dc70874770c7cd0e331e9438c4edf8b6216d45b740a387760ecc05180e29dbb081c11c44018802111276dc59f099e178a76cc0b318fd3b5676a8dea9daf124424985808b0737bc6f585831bd9063e0bd8037042e063a76acdf10c72368a769c59f1d9d35ee04f80c28c5b167c2f346298c5212743164d779af235ec2c18d768397061427d81ca8e6f0b243a387369da30a643ec87298f7a1ca2767c4f30cf2189a766c09f01813b2e1f385a28f5f1f0c3d74e9d9d3a35fa764c28b036d3b1e274832b86020caa709ce130c7236c2762c7030f631e7c3d84ec38c6a36aa760ce470d813afe22f83b49d7b3af44e585af13853af62d885b513f53aee72387949d730fe43e587658f7a1d923e3c0e307691eee27585268d6b1f1c35a877f08dd1ade35b87ba98a700dc01e8c528e971f043a5470782f6063a330c6570cc112de13984b700720642064c2bd0e0e1f0439540c5818a003c0644eab9d5611ba75bc4650c421a0a75ac6910d053ace16c82f29d63176c2e584ac9d5f154c3324ead88e23aae1798ea98f0a1e1c3a14ea7849e091a3d0c5470f413a9623385750d093a8e026831e8d571b0c354c00b0d561aa2750c4710cea3a7e3e9877c9d3b356c31b8d8688070ffc20184449d3711a40bc4e9986120d84277833a9d2f1c04396472f8f3e1cba192c30706493a56262831c9d27132c18e4e9189960c9236ec7c30db91e6e3e0879a9d1f0b2c0bc4e8d89a6013c19047018f861c02745c47907b939ae07281788de739ac3794e85874a3a12740ce810de53a262b282468d7f1bcc35f8e878efa11c2742c3a3048d3a0e0c281ca9d031f543be4e7f825a04c40144e7d8946178a73dce6d08e139e6233857f0d0939de0c284fd039539d634786910d122dfa36fc79f0dbd39ce2cf85e08e931f0c3a44e7189fa07223b4c7d50ed139be374877e9cdb38fc3bf4e6b8faa1f123b6c6b70ed939a639287bd0dd5399e39287bd0f9514be27685248a5b14b4248852e9ccb1aec3e747a389e6189a35cc6b90f45398e3e987c49cc338fc72e4e5f8a12164a331c6570cc5397632b85b10cc5396e35c86d701e1396639e86e98f921ba272bce4d05dd3956185830d0889394e08f85a5081539462a4821c9c9f15243324e4d9c7e1cf2725c4cf0645392637f8e478f821c1a722ce3305e9390e3ef874585de1af635e87448e3f1e9438f471d8faa1c72720c3e508151e862c886650f4238fe3e487c69c7b0b6c179816f1c771cec71cc7d50de538de3ee86fb8f0e1bea3e9c7d50fa538d61798e338fa61f5439d4e3185e602bc717c74302ca1aee35d86ee9c5b02bc0b28e2b81e238a637487c90da5389e05c80b1134d389622a8e2385b605b2710c37f0765) (q (ReplayFast.packedGroup 6 0x1cc438b821a9f6f119c3424fb58c221a0a390c6fb0e4109f6163827c9ed7114c7b54fb3840e08727d8c5530cc1399e2dc8e669f5f0e0406d80a49f5b06fc14e4fab8d621dd27c2c4571f093ea62d286629f4f0b743394fa58a6a13242ac4fa38b72198a7cdc0bd1f353e8612880dd1f3f15fc1234f9d8ada19d27cdc0bb00513e662848d5c9f2f1c8c3e74f959cae198a7b6c45b1ed93e4e1778e4d0cc91ce639c83949f2306a414b4e679cce198a7c7c7290ded3e3626783209f171f4c33a4f8987d204723b3c6f10ecd3e1e35e87be9f0b17cc3394f838a1216527c0c3e5084d3dfe03680289efb0ce40a6842a9ef70ba43398f799c6e05ba5dec5f50c022ef2733ce6704fd3dde73087d69eeb0f942034f738b5e198a7b8ce630cc53dbe30086729edb0b8c7b5c5f50ce53d9e7b383969ed302e409381669ecf1d6c37647398e721f3a0d1c4d103453d9620584071ec701347574f61826e3d7e2f682a09ebb06ec1214f5b898e068a7acc6d70df13bee1b28efa9d2f3d1c13a8e969eaf13a40da45e78bce0b4c2f0424180da09027aac4610d0512d603684b49e971cec17944d389a63d2a7a9c4d3009e32527a8c6c700fd3d3e025831e9e9b134c02783249e97013c191467b8cf6064226bc23309ad349626283671e3d1cd61cc875b0e690ebe0f68d2486bb13141ae43ab87560eba7a3c2751e8d3d26261864b0a493b06271802d01ce3b027a3c4bd03213a5e74b82bc8cf719ec0944f2f80963bda760c23301063b040da4109821209921aec35d06413cb627e81c69e4301741448f369e3304cc7204f0982920472741c1f900863492695c3e51e3134a674b82c09a4f13ac2924d25898e32560d38b3f85a206923e0c4d303491e6e23184248f2b01a41b280988cf71b7c38144d789ba07640da4241848213dc74144b584821f0211fc77d08dd016e02d8c94836f11bc38a877e80b7342c02d8327036e019c0f7823f076d122e27d81c680b7016c6854225887e110c1dc405b844a18c40db806703de056c11f818500b62cfc68f8d13061213f431b8639011e05646958d291a5a167c312867b0772110c1c0811d005108960db806703de056c02d833d1a4208947908b3f1a3e349465682ff096a13f426b85870076056428781c719b21e541158057022a1e6c2b980cd09161a9a112c10b036e016c69081ef00ce0cf47908b3f1a3e349427e81c7045608946964d259a1608fc6934d018936156262ec2b313912cfe68f83651a4508962c384d7096a143c3ca879b071e15cc62e85311a4a089450682650d2e157a0dcc6491a2106de64a8d0100b606dc1b58365067a347c0dc8d1a836f016c690833d02b234040db8f091a262cfc66c41b782b20cf402c8f091a26348c66c8f21051206da790cd1f06be346a0dccec70ea61c3c274830100b205f40ac815b1a2633646568289007604540dc80d30d653c0e224866e9d931c340dc4ec380ba3c82727c5a11e691ef622384088f33167c3228f34836f12d43cc8d2b09ba06dc79b86310c72391c6948d2d0f2a167c7648f350b0e349a3c8c72f00151ab601a85178d5a035a02dcc951a161ef428b8e4f02b63c0c080803f1722347c02d83011d8632b46898d01022a05f41448ec709d21d4c38781b90466034c69386b30f2200ec2628d1a9d87056466c4e4f9c9e019c781803f020202640f78d0a9c9f145c3de81591a2633646808f0905123b0c68f4b3f85123b0a28bc06909ea1eb43d584bb0f7a056428b8c948fab0ee43e4c0a10181145e6908cd900ae0a8c68985171c9e2cfa28bc6311a46349c2c385168f7b34843de87c90fa92e460f9806701311f5669087d5098a0edc3c88d0a8f933c0c01f806917211b363e48d088d5b1b343564f039a423c0c68d838f18b91ef63de80690f56346c1a58d229e073c0c022815b0f4a3434190831f099e102a795c09d0d513c266898d2303ae3402781c069008a2e4619d849106412cfe5c88143167d145e6898d231a56145c6804efb80d21eaa77bc4c506413b2625a851289eb13d419d4ec39d8e128c7784eaf89960c82727cd230c6e34aa686c43f08860ed23eacd1f068a348a3e4cd0d03ae33f211fc23f0f8313dc0e347bd9a3e0cfc68d47a588721e923dbc6df00151eb627e833a8f5713bc19d47a5887a0ed23d0c35f1df5145e26e85168f3f195c3d0479989ba3b223c9c0551e551e462758f2e8c0b0a2c302478f80aa3cb23c6c3071ded1e1e3198ec28f0b195c757419382f6064a0c8c17b032106e60be81b8836305f40d8432d86020cb20dac17d036906ce0be81b28cef196433b46738cb219ca3bdc6571c9d0cbe180832e8ccb195c33246758cb219d23a3c6451e111bf63a386fc8de31d1c37846d98e8e1b62391c7870e451d763c387848e731e1c3ae46b38e721aca358c77b0d611d463bd87508dcb1dec37246cf8ef61b3a3adc7a50eb51d5e3d287568e271e9438946d78f4a1b5a3aac7bd0ea91c963de87248e231ef438847158f921c52357c7c90d5d1d663e487588eef1f543bb45338faa14ca399c7d50e651c9e3ea872684db1e7c13647798f3e1eda353c7c10d4d16763d6859c8eef1eac2ce45338f3214ca247c793091d1dd63c8848e8ee71e3c24747718f1a123a21bc779086d1cd63ba84368e671dc421b47238eee10da38ac773086d0b2639a82c88d5f) (ReplayFast.packedGroup 6 0x30360578aa497ff30345ff81dd1821426e537909b223702bc88cc6ed0e32087a88bce2901e944563dc83bc98cb074463251138662109a7d6c14b1f5944466128d3b03a2344263ac0b118e944368868bb6a21f119c34286830aea187a858c5ed026e42c2886c0b10796396a87cc4ed21f2189a885c0b102c113ee215806709f544262b28fba8b9317cc7bd45a387d618242e485a299cb056467251078afe092a774c2e908b63ba47dd503388b240ca71bc2e91c6d44163e98fba99330ec42154c4b8fa219825fbcbf7189603b464c4c1d97ee2fbc0748c1ca1ef04dc87b47a78d761e9a881c3312203118c1d9507788c641da340c5270f7613b434050ff80c6026400780e287df0fbc22250258aca3eda077c1651c5203ba306c4670c1a409434250fd88b20ba470981431dd143ee17290eca1f3125429350a99e46399485450f7823e0572683cd43182a076c68350f58c220a7a879c5650d0938de12182450196159471b90148917019c24550f180ce0722877c2eb1cd543b62b690731c6f38dc7dd50eb872219920e1cd0d084d01c60e28e77038601c421550e98c421a1a873c13702d9439639d82f4a1c741cc57150e18fa63d5a86fc2dd213d4376843873ca1b73c1c83950d98bb2420a86bc5d921ab04cc140485f953a116442f4fe5878a3f9283bd077084d434e2838642a1a30cc41b850cf9c720344147843502dd43365708bb52197423c864cf071e45431e22c8e3c976f2b8c8478bb6a18b066c14050c38bda3c6a860c3cb016238aa85fc2af209942f61579064a17717b432750b99f3a2f2285bc5230ca908160ac8204a16b0cc41db50b386220e6a858cee91ead42be7ab8f6102d942b616d8e58a1571cf417950a9a0aa2972852c2dd21493a267dd8e89202941fe83f8ae0a14f0b74840428f9c721c741478730a0e7116c83950a58f8a1f4481f8744a147184483a421b8a92081c10d50a1823e427e72c8162a13b056c140419f833e175c1404e5b9cb61be284dcfdb14dd42667ed8a7e858f0bb471d816c845f0b1c1178296a0d741ac81b509785ca05ba84aca891e673e745bd40e181c23cca849c5a5023e42468458162853708d4163829aa11f03441729066a11b3c8c845ce650cc5422638c86eca10f1ba40b14e599cb20bca842ce3b05e5420e140804f0819420683082f2a0ff3e74537507588ce1a0a4a9cbc51f3a2a8a42fca7f20ea2a7242dc85b10be12b24a7c94f12a612b283ec66520f7418c3e84f3f8c1e3cfa83cc37f0a750a3e11a828f02d141b62a986650f9e1aec7fd461f8c3e41b283bc443076541d60a1816c80db01b40e4507381a205ba809c495092218aa804c30b2011353e8098d4e8b431684256507188ce19fa837c57d095941b630c84aca0d7184478d50698cc6047c2d2840ca0cf11640b75065a0c20bc2831c6bd05e5418639e905f8dd23c8a82ec14320b711640b650599c7e415282bc11f081941562a38664a0a704cc20650438f9e1aec7914f9d8ef639947ed4f6f88c60ee27a9c33108553a8632c8ea09d8307ac7a9477780b23b0232ec2e71f3900be017900089af015426b465b8cb61dda299c65d0a65167632d859c84db0604136420f82fe083a7abc45b2085384e1718f6e8c1b119c30647c180c23d5a3d6ce130c6618dc6d7404f809e1f0203ac0750f5941461748e390fa6116c821816d0bda04dc214504f878e11c213ec27d04314136178904b9cb23fea824c47d07b9411e3e890458d7a3aca821c2e90ce541060dd829c9edf115c7b7503f88b638e43e9816d051a19ca81ec45308dd40ee2ec840aa0733f4c81bc6a51cf13d66228846e81e705bc7ac80f28f6f027401a87b6a06b115432c84711d421df42b28e391d4e40ce065816ea06311bc74f86729eff0914123809f1efd18362bd860d0cfd40be1e580f0a05b02c4815c16520531bc43e88664a04f183c32750258aea12b235fc6bf02dd3c8e05881649e2b183478a4ef580ce07bc04c40f981f23bd2788c0471e223c8a27dc4fb03910eee1b283ba885b13242164881910215fc491406b80d6054a811c15908511c1e01e84bf0e0d0d9e1b38eaea0430d6c757501f9cf6199224dc49b0ab919ee25e82790cf5407626381f70a51406e05c8996a03300fc04c408383a2020a80bc33d0101405622d816ea027074c6904f2d80ea3cb2808c2eb02f11ede3db8128a01f183c212500d89d20cba805c4e91dd9402618483b2a00f053c802c6150541400e05c899c8b8b17142d14f7b88b63dea73ece7d0ab54006029807e9ea33d443824fff88aa3f8a7fec2db05e13fee05c8164840b06ec1024ff9826605727fbc4cb0992101a7fac2d7052a0bc47f9c7290e7d3fc629c84449fdf0f942044f6b85c63daa7f6cfdb1fd739bc2374fe99fb63f9e73784709fcb01f407a4441888611042144fe382de3f86740846e9fbf1f4c71c82e91f7605bc2b280cb07793f761f2846306623b9c21385ed026e3baa7edc0af02c9310e1a6834b1885374e6e28c3106a2374a7ecc57f04913f5e3078fd588ca1a0a7e9c60f1e353f460dd82a29f9f18847de4fcd837609127e5ce3f1ee53f262fa8b2c9f8f0bbc7e2ce330ce5071627d81c49f870fb408e4fc1887610a27dfc56d1f753ef60a782a09f770ba422d86749f630e040524f699ed216e437887d11f613a260658e889f73))) (q (ReplayFast.packedGroup 6 0x43a2056c1bb04a602b437d87dd1f76159412240ad84a640540658f5c80db02b403686ab14fe0b840d681af1512452c17941af80da44cc53c828f015a01b43558a7f09ee06b68998a7904ce0b84553845b21fa2a7423191211c721f4c81f816d1eae399c09b85ed1df22a5a056c06d0d5629bc072911f02f22a848998a79051e03448998a7914fe099c170885d10b2195c34890251fae217c54e86f50df21bec3748e3f0d5e1c7c0b281630416083411b80ad024206bc0d686b107c616dc2d6877487c719842a187750bfa0f8c2ce46ab81ca4044036804915121bbc0dd913314f21aac87a828e82d705ac09b90408d571aac89046ef80da44cc53c911f0e2e0a3e55185b1211901b687780490dde1c6c7998fdb0de21f4414784f700d90a3e147907e8e37448c84a907f04a63f6c3738f9d22751bbe37790951fb61bc43e8806d0e2f184434890748ddf3f6c35586e6840b081482046aba15e42e2340c73d226903be6b080ef1abd01b6036909a89ef1a4473c423b85c618047688e128347048409186b282971cdc62540ef899239f2036ce5d12a50126072817921520bec0a5806d0092093c5528c0d01ca44a2024d133163e0b345528c0d030e31bc0248d1080db052c077824f1cf201b463a81a31fb61b9c37887d30fa2426c85c908b1eae39742d285ed0c9e254a077c14b059a35940368e79047603bc0ed84f703472a9c85781a289ef3f6c38d86e70a9238e480a8bc881df03bc71c81a28477032c12385650346441485c4235a15e458a0d1d1330dce1f147ed81630cc609dc53c40efa02a03bc553414b82960bf403681a315ca2f1c87d8bcf1d6e432c5dc41a380da052c17e81a3046a13dc11d86810d560bf40d180d11d6e44cc23386830c3244342d885091b7245746da46ab85fa3adc866468185fa428a11dceb7056e428c6088bb6846f08ec161823689ef068c57084f721462b8c2d885091b7236d4261868089ef068c15b90a315c508d6036814b05fa068c11a86ef14723c8a11acae71e46086685786e6834744cc559915b1d6e432c58a414b80da44cc166814b163e2b945528219040e034417282350e2d052e8998b212246052c348895321360adc2d88d61034634240c3908c82972c848918eb709ee052c3558aa3056e35920a5c61102960682590ca6f1f1e15245704a3985ca1b9c3788e390fa23e8c068908f20e605bc0b48bbb089e04dc5d486151df113de8998ab314f243cc590414b853e0a8427b814b038d08660c38218945b053c2318ef88ddf0b9482190c9179901b603686ef1472290416b91331cd228b2377c06d14be44cc51680e5059a0bdc50e86ef015e29742a490db0e3609e413a8cb318ce011c634406d9cd644cc16682f722ce0bdc166911b00da426488d82cd05f60bdc8b6806da266039453c80af22be319c0248c691a12003401f8c1d182e077c0e88d5d1a6213c4036511ba23639aa8b8c1631a3245be13c8662a23744cc16682f72236459e58f8b4d0552459a8b6c2a91ac9446e16682f705f63594899911b05522acc1478a78a15342a452f516b824e058a733c1271ccd45a639e9148a2cf2c7c5528c0d030e319c0248d089d130ba47445043a08639726bdcd7b22414176170905ca2cb12442f151638f8a39728b0c017001a03027bbcf771ed931d60728c748e3702bc38d509ba266426a8afd15f223744cc5779099969229fc84c8549030e446a8afd1330552426e53c8f9d16353e3e8998f8f156509ee375872504f53e3e53781872135304637a8a238dd238fc0b182770cc50a660a1845905323e3c0b646efa26628b450e8a2314be28e413382071fb60b7c32b86ee964344cc5598a7916420b94608515d8986178a734c2a720c909fe734827ea2b744cc59090fb163543862ea84aca1b7436c0b245c38042004c06045bfa1c21cea240c5c3090216fa837c57720dd45666508c7d01ce30da63ac0c518e9455e0118015017d4556171903f0dcd454e22d82e902d945460628c66a29f0ba481f501585d2405238dc71b043d4536857873aa2971cec81c8e3910bd445688a824aa2930b5c17651478d02451626384c30501450e19881c2a17342e455341c388c6070a124c565019609228a0c185048944fe1bf8d2aa27b357c684821718cd3de67dd82e908b63de289dcb49179235ee3e9910905c238e480a80cb048d0a46171845b1eae0a440b64c699af602fc00b8c1d848e090c27b81c897ef30745fb80e701d631a2871c3ed088908d671c871d02d208d409b81a905392f368718bcca15f116c1748e390fa642ba217c5ed085d3b8610e8ee10cc144e62a38660a23f447c53742c98df60b2238dc71b0d763f6a89bd0890439431609790c4a26b0b741794fab835e06b47d54219815e081c10c5133859639aa898c611054144be8219054a0ff41fc572512d8a9631fa895c5070b2944a65e380c50abe449e2a58c8ea24b188415050f3840e034489082e51c721c740b78239089e43ca728c6bb0fb91aae10380af1fb61b9c3768e390e32423c7288bb4851f195c17280d1040e02bc7ed86e70dda0a3c38c8e51169102163558084a247447c1728207015e3f6c37386ed1c721c648398e51179144863738f22a11b4234552511f954e43ec550508ba1163f6a88ed089043134d60ee8d34a1b71bc462540ef815e03ba608d0db1fb5) (q (ReplayFast.packedGroup 6 0x56c2068d95049e03146ac8dfb191e0f4c1e690029ab301244fa89c51ed2268a0e3cd5900ce071a6accdb71a5e073c6ac4e1d9a5e076c6db4d299b6634b40ed8c40944b147c26284c1098e191c3248a251a52383c6968e151b66154c13a8a1f05a228ba694c54705d618c470e8db71a5e375413a803d1a523d1a8afc3111ba144562a38e0e944b191c26086490a3e1314263851d02ea0b3c5288a630c62289488a515b8a96288288ac3c31a4237b46f88dc11b46152c13a83110e0e3b142404a25859e297c53183dd020e044488a822914d6288473c8c75144944562f682e920610e8628f851d073a0e941d091150496185403a5151888e3902798cff71e6215628a5c16322833c1c0b6503da07a40c43bf87891c7e1af4331863505e144ee2a4907ca257164435c87829c870ad4721512985d23e126b3c2e72061306e60d834f0692359a769c6451da5037e06f8fb08af315e483c503585d240d27bfd1411efd3f7e22d8fde9f17114c7c5846e946f292487e8a36a24730bc1a58c3e9e4f053c79350d9826643621d9c43d07653d160c28f449e133fec53e4405880a0592095c12b1e1142560689094a12f034484b507f88c6109a6b8c43f20fd35b600b800d017d33fe67f847098430ba47504c1b9ada0d0c6b84c19984230641a08c1a887b110c21e840a9f173e2c3be511f869e370288dd11b1b8e0d0c6f0511b86920d3c6de4f0987da3c2288cc14f0539445e1c78c6aa21b1314191510585ba41ea6d8cce71b620a4c69e503188a640c2879c137180d42c60c190b0a1df0c8400984aca1c3417447645618932129c2b050cf85b60bca866c00f001a038a59fcb3f0501432e8428168a1833fec54650b9966e41745bc50b1830a07f27f0c6e91ff53a066ee8deb069230da69fc9531e2e057268ac2d90bf9340e0a18c0699ff3a040b64c299e9a0a02603c4551fc205b2601c2891d2d2ffe8098e7283b3301c0f081d903a6077c5ff41e1980e07840eb8bfe83b3300c0ec8cfe980f301c61481cf03b62ffa614cd3f03a230a2603cd151a06075460350a9a0ba273a84dc45508e141ee83d86629caf395c7b9509988aa0b6c35f509585ca3ffa846cd3305123382845c2db211305bc71c90e49fc7115416d8fe2a0ff110c1de507388a2106a744c7d31c7209447445061a2d64046783905c9f730b9480845c78b8e4382770c3c32255390e16e8e431f093a9622584671d4a19bc758857b0d0906be22581ae99cb02e42a591191ff531d605c854b0359187e0c38d1084f7049c13d916a829705c40a5427f8dd238fc0b28665014e31d20a5cce508ce1a142ba8e79009228144da814b13aa271416689a320c2081c16f82670cae15243988fb90dce1f14330827902c5086e2da827e8297202c40389c50d063ed430f8a07059a268c1728207059e282432b85b10ef6152483987cd1dc21c640a5821aa0e716c42a48db9099236da672c17119c9404671c87270e6205a4116829499cb33940248a0b138a28144ea901120c30b3c5045011a1fa27fc2319010a07f1974812d0590fad404616689a316421dec4fa87c507ca4142672c049059e0b340b88ce49feb06ec06e82429af7398c3324ce59416281450489a30ef642bc3e2464d89821324326427184e235ec58f42718b6209c2035c28919c9006600c806a803f16246be4019803e006407145a19caa16842224ff383fe07f404b8524997709d41398cba8337066c04681fc85330b8414c4fcd8896101a7d9c147208108ee0a1823a9f2302c488b8f229f1f03440794b0f85ce41ca138c5af161d052e109827504e2052a211c46320a106ce0be8423036501de19c80768c1318241f584249e6717b431f4ed183760ba422d904121620a7a73ece7d154a152c5e34e7d8a8e154c5504e7585b6420214bc26705ae45247f982969cd338ec8a44e67a2de058a72cc4cf0bcd09fe13f916a9ca3008400d80e28ad7119c57785750d0d14062b585010b2538de3078ef89c5f18443434e2b8ef2180a6bdc5b5174d31d629e822895df119c256861f0af61a1a377c6211df101260248e6a8d571aac57e86ef15dd1aae63a86ef0d5531d65be82ab166131a612681bb1c6d312e1268fcc983b099c1538ff48023007c00880c080930b340244c11a242303671c87d31d112f36728815e976f3c8c06890c089ef0b9427b4ba986620dd25a5c6e922d52c868b58e651f451a0637486808e8b1f5c3ef8a230e892c560c1818503fd28e630a865292b7288c39e427f824e09fa4a9c03f0181217e15a871da0c20bd238dc2dd0e2f0ad417842e38bea0b8a377c2a7055e2c72355c2b51695186604b815c8bfb39647fd45a98b5219da2d9c5d10c9d16a62b2824a85c70b8c15582671eae3dec3ec80cb0e523e44121459d8b3e189a2a1c0b11e460f2c71544f7a19241ca024c0e5009205e21f1c5cf0cdd01261678048851f16a42d9848e84730b6411bce2f05e508162e88654835f174433741ad9f6642247fd404981ca01240bc406d9c764172024c06d154a44cc606804901ca06b457281af040a2d3458f82eb1cf239d45e582ab04a64542102caa5035a2b944af895b0376094c8208205053e09140ac861920de131c0fe41af954a06b45728253179e02b46bd8b4c835b081c06882e5224238e438e90cf211e40540b78239169a2ee45e7844f0aca) (ReplayFast.packedGroup 6 0x1924263851f038a04242578a1b09da13146e8833f02061bfc72386311b1234b401e826304563a5c3e082830c3d040e3248647098e13140848dd1020634b401e8d651e8e3612081c4af021213042638a4f021e040c6908ded031e31f2527c649098e131428f81c50212374413282110e0e34b2257c4c50c9237443248c410c92147450d8db30212147c263864700660d0c3188d2d1c2a3a5c1418b18821319242608a4f0212131c3248d28890339e413141098212120456a8a1b038a13142638647185612bc5b78b030622346c13a8dcc95ab286c0e284c5098e191c6d78c2b095e2dbc5818d13062209e40ad8cbc8903120453ac6491b11120650d81c7098e120453a83c3182529d608584810212286c0e384c5098e191c53a815b228a103458982b3081a27ec1e88abd9a42369c53bc279197d29d60ad8a748903192428e84c7090234a40878db31a5a073c53a80411722355a53ac4c50c8e19246e88e1514a30fdc66a44af898e191c84e44818c92191c5288631098a131c257848087430e8c1d044819a5a374470a8db3007a09d42408ec5032529460e38a1b038a147c26084c704222944132854b021604441e18d1694a3071c260854b1b01042650d81c7038a147c26284c1098e191c32482d3035e0b54337844914a229d405c83c30a96323c6fd81091b2929d68af8a9714ee0f341598d65188a04441324a5194a229cc54283111b9a367413a8d1a94a3294457c8a53830e3392528c54b0622372250dc1c7038a147c26084c70a3a19245298a1b16c628f416981af05aa2bdc5ac8a83024e061c05c854b195e3c4462f4a1b94a6071c28f84c10a3a192453a8a5105aa2cf450d4a758c92191c28e84c70982071c529851f157a29d41698db314a20ab457685ed0c2a184456a4a75961a0b5453a8b3d8a96383a56ac2d305022e4c5cf811f15a92bb65a082d315d9294e32484c1149f44540e3471f823e437a18ac2dd08ae3f1489a41c7838a147c263851d0c8e17b40e38281023e289418a8a4f16be0ab459e86150c222e3c56a8b9c862b19242628dd1062a28940e386490a3a131c28f81c509da1c7c30a81db1bd234a419f8d891bea043c7a0471f9a5a34a40e7861fa1e2355a18ac61f062a289432384c70c92147428f871f18820d0c5298a3b163337a403987b9153333ec1448d5694a718c41418e151d2e34b238fc647098e42740e3461f8c92191c26384c10a3e07140e38a250c3e0a0408f85ed21ae294c1568b430c2a18445d08baf05a2115c54c871f1c1e3e9c10b8bcc8c3f435c5b541c78c8e131428f81c5038e2bfc517861f144a103408f85ed055a2bc430a8611162e2c9c56ac4571f4e296684387d6944b19246d9461f838e192428e84c50c3e2c2a0e3c6490a3a147c0e281c7149e2af45af41c78c92191c26384c5144a071c206815b1a51071e0e386490e3e09d46d9471f898e34b20e3c51f038a290c26286490a3a131c260871f038e17b456a82a7147618543088a5914ca115c3318e631f4d2b5632486471b71289632486470a3a131c26084c50a3e071438f81c7144a2dac5298abd856636ca512c5b91a091c7e16981af05aa1c7c57f8a8b16be290c5b58311030e346a38fc71f149e2c2c5c68a930566049c0c380b919563c4462d471f8e3e28bc5298a1f024e02e41888cc51e2231da38fcdb30566187e6e883111621076e03980750539071e32486470a3a131428f81c5170a2e6c53184c71b660acc592828121ae2eb40ad8a63062230bc0ed8d1a838b07140e38647059e147426384c5144a05c430f8abd0c222f5430a8bbf08ae2e6c507871f079e11b43bf86e91fb60b345544abd9736283c03e8b5305522c9484e90d7185e0c445d6471f82ea2f1a30fc1c70c8e0b3c28e81c5173628942638171141e01f46d78d13184e4274592827902b6330214dc447080d071630f81c50c9214742638a25038e0a6c0b882cf02ea28241e6871e8c3f07143248647098e28940e38171059e34b40ed8c41213a385413a89ca838b05d432486470a3a131c28f8a25038e0a6c1e8807d0c3e18443078ad5059e071484e80491cf22c641548abd168e0b942288f8e838b30140e78c0f1cf2071258ccb1915e62cae228846d0efa38e482e4ad58c9214740b8871e8c3f192428e84c7098a071c3238a2502e20a6c1e880490c3e1c7c1e8807d059e310484e8b2b05522d5c30a8bc308a211b43bf86e922d6058c82b8bb28e3f0f746d4461f8c92147426381c7144a0a6c02483d10bda350214dc2cf05360b341658a950c3e2c3214dc2cf02e227c42f68175172e0f4c6a08b9f0c22183c5a08b9305c2050c82e86f50df21bdc374871f0e523f6c54a824f15aa03440d5829a9a8311542388e9f1ead304e6908c3703b6368a0e3cc13038e1924262915e9a0b0c446ec41c78a3a071c6a082cd0aa62a4a609ca25098e19246948171038e289428f84c70a3a191c324909d1a0a2c4416689f71532304c0c380af18c1369622e8f809adb10fc23f4d418c9213047074d179a4236940ed8c389a0b13143238c2b82b61032609cd6d203130266828c091856073c6094d059a2e076c0ea8d049a2f345c0e88d409ab3076c68741c78a8e071a622cd211bfa09d46d441c78a3a05c40e3817507b9071e3248647098e147426084c50a3e289470e8c4509da05c40ba81c7213a)))) (q (q (ReplayFast.packedGroup 6 0x1afa65fccab061232be1a18d6e8f27373c3c98d46917745ac45d4c5f99560c241838ced068633aa00cc019186b32ac18483071b420d0c6ce40199856006462f8c34803332ac00c8343060e35aa62fc1110e71006624b8307061232ac88d849f067a149400c8307061232ac88d849f067a32bc62f8de4995f0c246f38cab060e36f4019849f22360cf40e68d6f03e240746a58d1f173a2b52084c3070612042263cc5d118f132ae19e873918560f740888c1e98f30c1c1868fcc98bf3d24084479b86120c343cd4c4582e20f72602c467180930d6024880a98572e3439cc309060e1ce46178c33067e30da39cc309060e1ce418483071b820d0c6ee4bf588aa0b8467f461f92d60f4c40f447588be40221fac29b07ea0c241858307061a2f5430f847908ea11125cece491e8d0fd65fa829b07ea0d2c19f834d173a0c246198de103f635ba1facbf5173a0fd414d83091bba0d0c1a08c371bd6309e0fd8d7498330b6c83d4bf5860e0fd46e08309060e36f45ce829b068a0d1c1838c2f1b8e07ec6b54b9d87ea0a6c19e849f092e0c241838b9d1b8236f41a285291b8d2e7619e849f092e0c245ce833f069614a46f04b9d867a127c24b83091bba0d042948dea8e730d341a38dbc87eb0c1c1fa8739124e2fd40b888f505b62e748554c0fa052058a5c9c4591c452d1e60c8f228e730fd41df8307168e2e4c3bf8b9d0e7224aa5c9c3bf08e52d1e1df8c0f08e51cce0bf81810d5d0fd61df873308e61dfc3748e3f02c6198c1fa8e3f0cca1ba40b286570716115438a428585ca0a12399c73316420a6c252849f092e12a45ec88a9020e0444086894f0cbe129424f849709520c1c2a38559168e31e461580b910b52d1e24b849f067a0c241838529168d1cce188829b8e66300c14d8b93124e2c845cdcbfd17b12e4e5cd8b9308f211ec6fa4b9388be395214dc29b172610e46134b93860e0c345c94c2b84b606541144c2798062fd43998c1b86120c2c18383d7076a03ec1b84c0586120c348074bfd86120c1c5fe4c0398063014607c77f0dd238fc0b283930cc930165cd909a98072e6c3998c03181e0f5c5fa873910263c8c0588c04983302c47b3437386120c1c291809706e5303e5cd83071b81301637686e90eb61dfc2388433072d1ce638290550a8e10cc39c4c0398062e3623c8b8c98070c1c5ea8dc497fb0f5c5c74b9b97361cca5e6c2dd05e12ece04b852697370efc183830917660dc4049865f094a125c00a80230ab203045cd8bf508be2f325fac4a5093e125c254880b225e253a5ecc80b226622a25e6c30717b20e445e68dd497b30c1c5e68c7a97ab11dc5e6c47b1ca92ece1df8baf860e0c241b883c70792024c4094b9d8dd238fc8348162971f024c1b84733971e24545ce909b171e0c1c3be877f0dd238fc0b181650cc6199408f85a5081a24441fa873297431ba471f8b9fa1d605925cecb8f122a0f1c48d4b939726101a5cdc38f071a40aa5c7c173171d0a6e183830d088e0a6c5c9d09308112e3e3fd912f12350a6e183830d05351cce1f8865f0cae113472a844f07161cca5c6c4751ca92d5e6c3841919c1126e248849a968f306c60c4b4188123e342054b3d8c7228c2586c6391d2d1e3627c878c95ab07547864a7582ea1a7a527c35f064120c6033804303d602623e0c4cf22a11c161e38547203d1b1e2a58553141d1afe02f8419065d170627585288b2f0b6c13382ed1f721cea242c2dd20790a1e2b68ea0850b0f4c06881b8845b0b6c22a8eac8373115435f4191855e452200cc6490032293c53a81f11aad04264188de8803318c43248647144a293c00c81cd067a13b46e88e1501fe20c46208de9006601cc67d82891b123a5c80e8d2c8033293c324801900ff2c646ab40198c92006403f8b0d149e03fe0fd8d8880ff19243238e1500fe293c69681f71b1101fe5128649067a01cc67d8289149e0734081863104ea12f403f832307e20af4396872b0f5e391c084407f80563a5a035c04d006f01140ae4019867a00dc00c83bb067a01cc77e403782060c8200ccd25149e192400c81fb18de006452781fb0c922c6469d8019149e07e40fd864900d600dc688406b8032293c0fd86490c8e28940e6807f1b3218c40358e9680ff293c0fc81fb0371006600c86490c62191c0818a25149e073458c8d571c2a0c1c19e84ed1d2a0c8474683f1005601346968e971e8e2b5421e84bd05061bfc38187051c8e1ec436385c1090a165c877802b00aa06d403f822b01ca0f7422f91510c5e15d486683bc803319243238e150c62040c5128a4f163234940e6833d09da2f645fa8c15186a309480e8d2d04ea12f401b80c903220a0c142828705121bfc3818bfd1c8e1cbc3e082c104563a54190804d087a3acc088873b1d161cc4695822d17f603fc00c40c981923bc258cc1f11b112c366208de9068e37d2576cd0703aa073c605461f8c3e37a256ac27304ea335a527c10309da0cf42944a1b80623a5a418cc410686374230fcdd1067e37d21d0c831106a0a9c41641c7839e34ea041c03101050716110804e821317042428f20820719246c484af021613b428f84af02063bec30a90f10a3a01cc0848a1b038e071426386470c62098c3ca83a100560f0c6d18d211be233bc6018d4c8207040c3248de8820719246d986490c8e12bc6c4810b1c2a) (q (ReplayFast.packedGroup 6 0x3eec3ee875d012a11bc08441c982e20254084824f0032072449183cf18410726184830706e20dbc29180950212093c184830d02b241fc1fa884703921cac4124847812a042412789710e570ba47c541c9812a04241e98c21012a04241e9824f12fe1a5c0e48d7c8d7f025408480191246246c17483c71d4119a62b28e0f1c16162c33c86331c19120624083708c3f04dc5fa4481893e125c184830717660dba236c2a705c739a482e424f980a093c49e83f512d61a24228801912360c2418382e308da0efc5c7866885c7093c17188fd180a24f43be8e3920ba3894468813722610b8e602824f127a0fd44b58c7912561a2422882eb0d7e45ac0b886e90cd23c0215dcfe722d5093e17182cf0c3d072622a8c790c6211bc3bf86e9039224948b582d3114907261758497004e005424083e117da36cc0db824f03920aec1378135034e33541398d2c8393127c013801d050607240a98a98849f0c246f48019004e007400a80230e561d2c423824f1e8a3b1c6ab4847860e37448ab8389191512063bf86e90efa38e44008fdb211e2154127888285c7187c63c8c0505c62494474845106e711bc3c486bd219d0b8e30f89150032301418382e3122611442378dd10efe1ba48b58163113a0fdc2e98e1485c724541b98d8909020c2418382e28c3f0fd442388f502e230141fa894508a2187c236877f0dd20b2c458484787ea006448f8373108e30144a28451122a0c1c4998475116e233448483f5124e1b9c71c83f5180a2514851905d11ad249e7918171103d24561fa86910d1223d62f58908919b0acc17a87430eba413a462c689214522c68b588b69153246c471888b878e08b2409c4510e090f3e4458813079e246a445c3d3079a1fea431c0cb077e4262420cea905e1202e40f8fdb10dd1fde7f0877e8f370fd44ba47678032238a14dd16b0ece0ff2084c10911ea0a6c302c2db213d0b8e085811106e10426302814b0952125c24f84a5129e04244af82e311161a344b282e702e243b440541098cbe0422171c2e312ca1fdc1718e7912c90b8e171860502950b8e30288a9094a127c24b84a905c6210417e879b12ae0adc4a785271f310b8e302879b015a255c12988a905c623323fbc68d0211181613786048f8f39347fe47b18b4a3cca14cc267055617e414c479b8d2e042214dc0190f360a6c4af479b823e1e4c493812700322e6c48a4793860e0c343c7c44b08111ce66e2839319091cb60ca82808e073fec73784728d7f23f416588b08cd30c2400e830b00460efc2338e790f8d18160b88bd8897b04dc71244758bb2414a235c46d084f417c3bf43dba1ce0a721d7c2cf08720ebc00c8c1b11c50ebe04a88f50032300c484844b11d2005418380230fee03041e480b108e6322c63b877f0cd21ba464483f72215025604a845f06120074185802308d60f541da8bd5075e39e407143af88d60f5422f8bd508fe1124184830b076a032c0ba83f512fe109c484409588be0064252849f06120c2c18383d9012a0ed423a80dd0b021a3c23f80fb06e20eba04ac4bd093e125c18483070a4a149c1ed809506e1139622484610d1611fa25ec309060e11ac25bc3d506dd11ae00c846b02ea238a235cb8d06120c2c22f83b5019611d400c801d004605cc071857f1246109e22d8e3c875f11241fa891e8583151c2a98862857f2d5c6b7410f88ba109a084c3f512bd006600c8307021e0b041d7810903f60afa209c45d08fd0f760ac8cee875f0064086833d075d0b0600c810f06120b046a581ef1add0b0618482c11a3e043c00c8da11ade07ec6f0815902b633b46638ec31c9212da1d7cb8d07b90b06184810f003207d46b7410f802a007419e801901320c24087810b1add043e00a801d067a006404c8307058204240878d7f068235aa160c33d092e127c29442bf9aea0cfc6b54109821237041a08dea82130d1419f8dc680330cf424f849706120c1c655911b0a520c1c1848cab2236125c24f833d0a4a18c461a81091e92192400c8671057e07c46558309060e32bc6b542bf99560c2418382c11bce37946a5859915aa0a2c27382be85830d0c6e78dcd1a8e13942cc8ad505160afe715870a80330c1c1848cab2236125c24f833d0a4a042439c8c2b003231e462286a080330c1c1848cab2236125c24f833d0a4a04243248f49186a006431881cd18560afc350865f05820ebc1a18de71bca166425e8d1f03ee35ba1d7c307061232ac88d8739077e00546de8dcf1b9a166425e8d1b075e1e4c6a38277051618144628451082611ac79d83fa897b00c47a384bd04ea1c0c3d885bc85830c1c1848cab2236125c24f833d0a4a04243248f49186a18c40e682830582373435f8a1b1a351afe1838dcd092e127c2928631002a0ebc151879304ee055466242c185060c1c1848cab2236125c24f833d0a4a04243248f49186a18c40e6801500660d0c6f38de51d2e347c1d782a31a961e3c0aa8cc6857f0c1c1848cab2236125c24f833d0a4a04243248f49186a18c40e682eb05820a0c15f872d0e561c0472386bf00660d0c6f38de515aa3d1c6a581ed1a3d1afe0e68309060e36f46e68ef11a8e07b468d80311e8d0b0624b8307061232ac88d849f067a149408482eb0c9230d431881cd004e007400a82fd0f36054c62f815d026a09bc160872b0e9632fc6de8dcf09ca) (ReplayFast.packedGroup 6 0x78441e845b05d2163c42888bd015e0d9c3738e390fa6454c80a8b0f051a032c2d4887c8b1f0a9c42580af06ce1ba439e858e86cf004c460815f023e0d9a41ec90b054e2362412c2a9056622f20f0c013103e05d434a8185053a0a7c0aa815906ce243c0098021017e06140c1826512220784412883d024e3142488c449094212644058528921f1a5422484a7093206140c182030c8e1574337481f82ea061400987f310420a9c16d845b0fda0a7409b815502da0d9c40f48e5a1c222f240fc6f51c721ba439d82f3103d230640f82a722d6230240fd16b11c9163e86788bc881f053c20744ff89fe163c40f82a711f123f60ba8897215a23f2484c73d219d23f60b98f230fd523d62e88e4086cf1a5422481af0ba2103432a840b06ce35b2474c4651c6d238e0c2829c90eb034443a48d78c423c6a412c0af104d187630e882491a3177478c48cd8d8e26942a389a89177115438248b7a26627b20ffc1ff034a209a458c4751d1a435a454c13322a1229632b8714913b0b6c8429096903f220c5a2868f02e6275c864908f103d220e3478fd691030b6c71a4873879208b2437c1c3076e04dc2b28ee890cf130c73948638afe3a9a30bc61d0c2e125a42ac455212d214e198907e909b43745e64847823e421a41dce391c492096232867e903f39e455d480b87aa3ca2403c44908ba11fc0d785d122a23dd47c0804d204120063748e3f02c6394c33147fb87aa139214dc12705351f9e2bd8575092d1ede14682891a711e6e671828b19b51e4e02488068113023c04480288ecf3434773466b8c223d52183c2d10cd60c1a395c7d70fba1ba437d816f0e07058c3db81648c8b117428a462b8b3e191431546cd88ce0dfc2ba83b8802b005487746bf802a3a922e3c0150b8d19f600a8aee8ad700542b54669802a41ba306c0150c1918d600a910e81c300540704633802a3dfa257c0151e2912b600a8e7e894b00547cd449f802a3ac224bc015095900a600a802889031194307867e87eb011452743cf88a619f2186c045063d0c2e26e8eec861319142b18edb08110c1e325915c821b13042ad4083821a0ed202ac0550105041e08380c48583289c51482af14610a1e16d8236843f3acc71d8b0e83930f4c75641098a5a13b42578528812b061c10f4027804e025463e838d18ed02561c883931b81009e6f68c87071e372200ac015012a04247f180cb004e072212bc2b905e9072600a81c905ba02542f28108839318cc04a828704ae0254084801503920c2418584632206218c1de428797fa18ca12bc94b0212095c7378f5884af18d40b2401584ae2ff400a876684af0054186424f84a2091a013c1c906120c2c23383bc803b0b9c1434015859a005200ccd5f1ab2308a00ac171002a0efc04a810900321c0c3f34019812a042400a83bf003a0064127401d812a04242298015077e11c43bf86e90efa009c338801c849f21cc22a8fe8804f0b3c01341a58d9a030e33481cf1a69009e04a8015077e05c4084824f0212120422980c28033009c0e4801881870fd47f3880a803b3f6c3e990af0039009e00a8171012a04241df82c1004e1dfc84d40278dd238fc332880a804711546068e86803b21cc4338f6b109900663468fb6802b025408486bf079e1afc24f8497002a14a400c801d002a008c0f88d788047006400e8015004607ec6bc402380460c1c00c801d1b860c246ef86bf03fa30e412e83430185008e00c801d002a07dc6bc401d894a125c2ae4015894a125c2ae80190d7e0c241838ddf1b8637dc1a080c31af20c246ef83071b860d0424b8027003a0054011825704ba3d140d28d4f1075030e42980150046030c76c87fa80331afc00c88530a96246a35fc4a5092e157435f872b058237b2395c6bf0e56129424b855d0d2e005418380231bf6031c39c46bf812a2ebc084467d8d6a1992334cd3103a6357231ac0b1104918ce00c8922895335ec7dd444d889a12a470d86351b6912a631986391b7511366dc8e1f0c6e3862160c2c112d6152c43743f38196029c08943af89fe164a1d3d12b08e50e1e6218dd2861b02540bc41c9812a0c340bc81c9061a0254084801907ae22a2186c1c9077e02540848019061a0e1c1d383f308e21dfc3748163023e1e4c48883d7075d0fce04a845502110ebe0b18f23023e1e4c40043a787ea0efc240891f08a60f5c2388427103d0e1e1c3868d061a05c40e48015004603041d38c8b1caa02c42258800870f0fd404a810903920efc22a84710efe1ba4493430d812a04240e483bf094a125c254830707e20c3412783af0ab211342f0879b08e611543bf87830d720fd44b586690cfa2fb46e88e15070e0fcc38a467d8cfa39521d7c1c9074e0bac1d78e54861b025408481c9077e15941d386bf108e0f5c412845508e21df43bf86e911763f6c168830c908f025408483bf184112061fa897e861b0c241858fdf10e507260e48309060e12042b281c9108e0254084801908aa21543be87d3061a3eec172888090ab02540848471079f05c41e74847812a006439588e312360b6c186877d02121154827472b86120c1c240430d8fa638e404a810900320c24185830708aa05bc7dd80cb076a119c24089228393025408480190aca0c24183824f03920c344b88923121e0dbc16d84ff05e61d0435c83c70b250c3604a810908aa))) (q (q (ReplayFast.packedGroup 6 0x1c7e16681d48e3b39147df455b859e156a363c18503062fc46328d208c4f209444b82ad112918160c2818318b2318c0e78c668ab7156c73545c386621d9a2adc605016203942e18c6f1cea05d447c80e50c0a170c2ad82d510a202bc893455b8ab639d40ba80e50c0a170c07284a70932157412680b110fa3944313455b9cea156c0ba88ff11f2039430285c30942126429388350a1202c4646462781a2313a302c47d0d161a642ad84a1095639d447c88ff121618147ab8f7b0fba032c37d9153026e238c31388e510de0cc446f83d11be518160c285ed0bea17cc45e88ed029e0a922f1c8f910fa15b4485455b85a600521f7c0d11cb50f6e41a839f9086222c41f43159112222c44742178b4a1fb202dcfc108fd006602d801903fe0c5410b8972862b016c0ff801902e60c5410bc2db042d0c5645a885f103508760b987e0842f126425585e305e641ec39e871d0dd221120ffc05b00320614168911905b607844b988d5217e21aa0f0c2db03060bcc1ed907a80b7006400a82db02e6220c168805b10d638c440d405b83061c7c46340198032078402d81ff042e016c49c82db08b20b1c7c981370286238c43b421780b6085c16d8f9505a2181210bc05b03ff0b6c061c5471f25016e02d893f12ce030c43282d11166288c15386f511a6238c09b8b9280b70abc15c82b500b607fc10882171052210c16c913a842f0bac2508499030a060c7f9817304c107fe02d84a1093206140c181ff1fe6085c424885710960b64759829d0e7604dc71c905a842f096c16888a10fd621d486341ff905a0b44413405b80b607fc10b82d11059085e2508499030a060c1268ff283ff061442b884b053a04dc16d80e388b222b202dc05b0186203c16d8e3080b7016c42180c385b644ea02dc4a1093206140c182551fe5006618a868f08c21a14175801500360b6c0c28013030600841688173017e39e407182610392087423f87a50032016c3ca80c303fe38c43f04019894e12642ad8183042e2fdc36380190fc108761cf8015004a12ac0c1847921ae0fba10bc185030620f20f0c217002a22d44b982b503c23c8c487421785a221ac7fd80b90bfa1bb41618719042e08721edc5a50e7a211c1404315862a061447e8911128e05cc41088d905b6116479186e71c720f6a46cc01511b20b5c463c96d2276231a488c31511fa00540c1871fa20a169438f828091fb00540c2894312f6115c16e88fd05a20a74435813702da1bd43748fdb121f05cc40d48fd92f6250c87e88d4918f0b4443842138e761cf439886e90426059218ac315095612843128185053d0c5618a894711b225dc036c06d03210c5616e8315179a1cec39e87d30dd238fc47e8f851286059472e88a105a202e442b4315918e24fc46986010629231e15788c70be60c5247ec93f1c26234a467c1850306342417d827902aa32ca464c73d03211f1e15a87c71cb923067368f58915b42140b6487790ee212a124d01504923eea44fc45505e2101439d8743014e38e43ae816f08e2032c1df8112908b058c3f6c11f22a1078637481e08f6f32a467b827919b118fe31f8f8705e907260c284a1093207240c18ff28f3716fc5e641c981822c546c4864b0c9242c40ea81850306056c0ac828105460bec3cd8015112a22f43f688c90f6e1a2446c82dd08a607223dbc84b094e12640c1855b10ee364c68782751abd1e6e0c282a305f6233a2b0c8f1117623e20abc15705f70bec2b0879b19bd158614987b71a610bee6b187b719c5071e0c281831a22071c6b241d5859e15840ea886b0a8e21820ffc185030607fa10bc5530a9625a20eac2fb03aa1584422821690ef23542a488ce842f31bc0c182171a2121160098021020202fa0eac56105f642c40c2818303aa20f6888882683ab42c40098021107a07544228171017d07560c28183042e0752422c1850306318c5f781d118b120f6422854910851c7638e8973116a16d4498471d8e3a227c2d788b2903f129c24c81850306156c60447fd8c920a7a0eacc011a12075467e47f99a12305c0e88d308e3b16c42dc892c8ac3158417d8d948c0b22b44b385b112d116a62508499030a060c0d28d091a6214a40e88093182d030604890b0802b03040ba811f02e6005430287f2802b05d400a85a88df30a9c17a45a99cea241489788f8818305d40b980150182241473a881a8b1f0a9c13f9168818323f40b980150df20b6c2c785a905e61cec71c9015104203044b645a983061a3c73c8e510b51163e065871d0d1e0b6c0c182f30b1e1cf238ec2db05e61cec39e86e90e3a3c8c410471d9c7e1ba40c1858f1c72454c09b87d31f76159422f818308fa08948288e6700b605722c7ce3f0dd2163a37cc7f3018223e22d4cc9b192209cc64b40c1894e126400980210a8e02c4060855918e6315c13b90da8b1f288c8b84205874610aa0f0c73d1ff9005634a81730892078447e84a70942126400980250956081440580150ff2163c09a87fd024e0c4465e420583c21c74102458f894e12640d784ff85aa1572102c17302ea1fcc0098021018202c463841e191fa1a540b9817503c211843358fd70d0a159410288e5054e1fb4463908f1cf221da102c4e5077e1a5433581750dea1be437486b9118206bc102853d09fd07860b988fd05aa07821b3c13722a5078640f8175030a) (ReplayFast.packedGroup 6 0x541568876818f00640c280c1030606940e684a1093214a205fc013003203040e685a8802700640098d5b004300541758019030a03040c181a5031e0ae415986270ffa22ca009c0130ab6005417580be802700541758013004202fe0ff81788043005400c80c10fd60acc6ad4013831e005406080190026060c010866d05a60b543f580bf0fca0acc89e4015802a00640c280c1030606940e684a109321c7c07e82d105a621440a9852b0126031c40f415380321c7c07e82d3120a0b4442881850182060c0d2818f0c92192c14f8281117a054c40f854911f1054e00c818502ad03f600c871f002a06140608183034a063c0e68499112e03f4324829f0c4e22f43fc80930b82091469881ab10f903f600a8019030a03040c181a5039a128424c852b11fe024c15b87f8802b005407e87f2802b071c2ad818f003206140608183034a07342508499095603f41688307112e005429381530c92189c45e88cf1ac1071e0608019002600840ea8851017e1fcc0578604835b061c13e418f818200640e34105807219ea060c0fd003204140c780c102f1063e0828019094212640c281831fe6006408288950391041600c81050e3e20d2082c39f020a156c10e410583a203f600c871e818f154c48240558566413200dc0b9035900660e984a70932006408881050036096c063855d00aa03f41c8838d18f503f6647838f1ba9031e009849906420064192884b03a6006c12d825504ba097a02ac7391bf5006e0e981110216006400d84a10932004c02a83210a5220e46e983871bf20d3c61e4055803600640e98111020a210c06380fd021603940c2833d10ea20fc1e38d51190a329461e80550eee1b0c380818f074d031e24c80130306348463083c3071e0f1c41c8d1d107e212c192401985fa031c00d81d30032096c0e84019818e006c0e981d9062a0064350825305ed0c560e98835102a09543c941d9818e074c23486a104a60762063c1d3018e094c34582d504bf0bdc0ecc1d905b6222c2fe886084a7037412941d983b223e2063c01b05aa074c0638255106a209c16d85fc818f216c16a8875018d07664288c7510f9031e35183a105ee129c250858104be008400980c707b6205416d831503b20bca1edc1d3030a060c0888c81078e0f041018523122d0e862f182db05e620cc0ecc73b0e7a1f4c3748ffb10c23efc43841d1906a00641ed40158d3e0054350401b83a6042c00d4153830a43d2012c115006a145a00dc1d30222074c07e8185039a07440e9884905fa158412f8253030605cc351801b03b2128424c85290c92170a00dc6a105a61a8c0e68185003600940c181d90c920a7c0a983a102ba1b1c08f82db0bfa213443846c791f223c440a83c70d8d15860c281830ac2076243ac17303a515860e881cd0942126429385290c92170c0e981d105aa0bf40b988750ac2241243ac2d505b6061400d802503061a9484f811f03b20574324829f02a507460c2818310b62bb46a18d1903a230b242dc10b03a5212608281d2906717f44244815817221423c9c87d10a2241410385531dc61e1217bc4a70942126425588f110b634544444253830a441a0e9c1d308d20bda0e9c1d305fa05e40e982fd04a6006447c82fd04a6006441941d38f2621d440a81d304a605d425384990306006447c89050ab2151c6974815902a09341298175111d074e3c98175102a21d412681850306074c6a18aed02b20a7416883a083a7205443a824d039e074c25084991b6a149c44ac2d10029223e00c883490eb094c0ba801910a223e43f98f9d1209205612982f7003205d43f988f9225e205412982cd120920ce3f9912f12090bde17b8178905f2e7c238481585ee0982409c5b120f5203e73d8fa28fd33dc4894442f826e10ba3f0c3d50771094e129855b05ee0b5441787f284a7156c40787e110261fcc12982590fd231d43f248138ab60bac16987f30fd60ad440988148fc3156c3f080130306008417b82d505a61fcc3f280bf0fd60acc0c380b918b520be3f2882ba0960bd23fcc18503061fe2409c01502f10d66285807d06b11e4602184d189a232523a2c11500ae1a9a28bc057013a145a395c66708591ab626384ef06ca14a233dc1150cf508d612882cd049e15947ae822b046a1cac5228fa114923ba45249007147e0ba422d88371066039409b814102760a842f686770fae1f7437486fb02ca058c80a809d0d591cae11a8251049e159416a8f5d0e563e8453582db1f1605cc52f472b9f42094412782d10aca3d743a2872b14d11d1616d82831dd23eec85787dd0e8a1b9c39d86fb105620bc0b28163179a405404e8115006a0af402b87908e5709447ae900714b629944098f0e846b08d4128824f05a2159416a8f5d05b63e8443a87c7146a20ac417845b0cea3ba485787dd0dce1f140b186fb1ee6045480a80570e5521d65198a6b229a1c6a11ac251059a0b4416a8f5d148e28a411a8fa1149121ae232860f0d121a0a3f6c2b50fd92196093884c8ddf1194377485f8c2a28b21d0c62707411bbe0a786ee90af032c5fb4413888e104a425c4471015211622588f49083111c7ba466b8d1e19aa41ec17d1f550a5e1538296905b09547fa482981663f92117c2df045d209623286170d0520861f2885290371a447eb47ed908211ba3b3d10308863b9a11dc2670475)) (q (ReplayFast.packedGroup 6 0x28c1758e2502c605e409b83ee863b133c18e448386622482149c4ad07c606dc255855d0ac20fc41f184ab08aa11bc162877d0ed212b432f81b7091a0c14243848306020a4c83986030f661ebc2dd856b12f212842d0ceab120115ae2e88bea8ac30f8c255845508de1dfc37481630ec61df43b484ad0cbe06dc2468305090e0c042b0829320e6180c3d986dd0f5e15ac8b58935125e2314461456b891a0bfc0048003060a120c09485bd07f115860db855d929225043448bec8a570b4c44c44ad87c61154167852b11de0b6c25682f10e861d74827893a8a570b3c1f18455052612ac162852b1d5622fa295c2cf07c6115425582c51eb21e2435e852b0efe1ba40b1811f06020c143be876920e617b460381370f061d5c71c82d30aba1c5c2b087f5211e3c6c43f45618bda0f8c15183a711c215841e688fa8ac30bfc18088e100ea0d4c31b8bde8abb0b141f18eab113114ae0db890d0e2e12be16988b889431a345f644419f7640548a98f570aca11020dbc3e308a60c141818659036d110606581370bda11021fdd16b024e1bac3b283fa88470f9421143e3814612bc4b1845b0146128447984af12c60b7432c83e2894305c405184a0895f028c2ae895d0ac2255416788f30d120b4c45384af126e11b42954561814615744ae82cf11e60b6c2b080a3056a1682257c0a30aba25742b5868d11e61a244aa84af05aa20ac42e456b8ad63f5210dc2670556086a2d0c2d3114d15ae0518621119615744ae82cf11e60b5c3078955095e158682682d510b91576051855d11e60b6c32f8560833f168c0cf80208abb195c0518305060615ac4aa881b126e116438a86f50146206c49b8691214615722b5c0a302e220248999043114d1586051895111e607644ae455da0ba232a2adc08d1f66021c00c452ba146232a220c4411edd148e19c907e87f70bfc18283fa895f028c1578fcf119512b615a82d3114512ae182830308aa06da253c8c11cb912961b58de08943012440444998d1639e224bc5070c75091617f83010a0e0d4a051c17302ea091405184990fe91076068902e814705d412280a311c20f1420e42179c7e1ba40b182170cc50f6e22e8ef8848b09141ed444f864221021edc0a31232125c1e28498872b0c7474984cf0cdd091624f8245095a0e5416d908102e6208c32c845b09490e5616d82ff0606139434583bf031e14f41ca90630ebd091605183db0956116422d844f0146091449083c309321282122c44901460bfc18084e50d160efc12284991b7e0f64401839d0746108433f43db894e0b6c05182ff060a0c0c256868b048a2f941ed44ad814612ae48e83c3093205cc40e44a785b6420425286590941129616d83e2894305cc411449f8a8e0e8616d907c853716d414d4387855e395a051c3d501460e841c3844909ca243434c880a870f028c3fd838689330bfc1818b46870f0e841c3441d82e61fd21d0c0a30892202c1d083d508390e8605186950742116c32c830506061c543eb8173102e44a4401449782e620421d0c65908b60c1418183a0883b116c174838f860e032c0b78f7b0df617b43ee910907aa1d9a1c3c1731cea208a14fc60f1dcd09f62d7907a8483188421540a3814609f405181731cea2072051c29f05fe0c04120844708be028c1c783311f0236f4695814d02920c6c1c0801884830e1c14f8241083a05d4477441d86620f541808de902ea24043478497121909061ea82ff06021074590838f066236f46f484970932032c24f8f5320ee33b433c89791e4e090446d8da10512352a24fc2db026e432a24cc3310b86070c1db8f4d029e055433c8ed3050222e224bc3050606116c43788a501961bd480a438f85b605cc8408802870f0e1c1c7841d82e61ffc897892887df047c1d3c09302b90e3e14f83ef089e0e3c60c85a50b62125c20e902b0a8e0e9a24bc3e522a20554889441d816205cc40143ef871e0b6c32b83e3860a0c0c1edd063086d0e9e49d88a9115d0e3e1c780a38146195c182830302e605d43fa83a1886e0e7e3788f2281470bfc180844f08b60f54425817302ea23bc48683e506623b9c7c08dbd0cf205340a4831b076e0384051438f870e05d4473438785fe0c1418ac5af1d723dca183c33110dd0bde230868f08fd0a7e22c8173053e1ba417f830506020c0c38a865717ce2f8c40e816506b60d7c5f480ed17ad0a7e0ba817308b20c1418086f50e7a1dac82e841d083604dc2f682a10fde22fc84b88791e3644d446d4293860a0c040a1841d0ede1bf482e427d82ea241a138c0b107de425a12fc303060a1c52037c06f0f5509761388b1d174a16e45e54253849a3d72122c4491d2608741f1831c843b1124749866f05a6133c3168f54842b0b0c10a823683ff22dc58441e19aae0a4c67d41d98a8e41f20eac3d31fd1074e27686490a49004e00988248113004c04441d180261f9a0e4c0130c2d071e009878c834b004c2d0418f80261afa0c2c0130b8d060e009867c82af004c2b54153802619a2086c0130c1903f6009863481c3004c07040c7802612ba060c013095902fe00984a48053004c24f40218026125a00cc0130051005602e8f048027063c0608019030a060c0d28015017e0ae401082d300260a7c32481e112e5004e0c180c1003206140d284a7017e008416982d1021a004c06380931812) (ReplayFast.packedGroup 6 0x3fdc00447e58a962e123f0c16502c6048c09085168f7712ac360476781ba1d9a0b3c167061e415a3d9cffb017244da3d7c13722811e76507878513491e4e1eb9142885f1f4c71c84631fbe454c7ab8443085d1e467fd89a48f1f1154162478d816202e44d5435987a20d623c5c03b1ce1184e309852c894b0d7c25241eb83d61e42305c695100d171630585c48eef191c43346ad83f21ab22cbc2a70b2d0b1e16d82c68eeb077458647738196089482844418fae1bd422047719ff62a423b7c1150a2d1dae59b878514f91b7e36f800a8ecf0f5c85a47658172266a2ebc5a30bae00821c1c3830a751d8e1668e9a8ebf0554410475d89de10923a2c7ad1c051d0e2a389fa864b01141924739999a075c65841cb80ce05640e5430b83ae0c2a0a6c14d0a450cd619a85268e07052442946b184ea29da1d6c463075a1ac20e0c1c10e051c8e2258d2a80e33cb40388241829e090238fc3e50f1d0cd619a84ed08551c5e1ba8371098a1eea381c6230545102623190e90c423262020c04500821022032c06500d23e02102c46321d218841024199833213520a8c1511f850c26184840a8dfb10ac1f58ece8dd7356c6bf81d71a65184e30981030a511b1e19b84eb22011b162488d008d7f3c4c21541cb9cee072c215461d8af6187235ac44b11a11ace1e3801c8d63438c07046a98bae040c32a46a7866241da218c43108dd1a66277842a8d2f04dc47446838c420a8a33fc4650d123ed233ecb5922d62bda33dc9bf13c22c844f4466996e22c145908b8a8cc30e2c38a464b808a3aba31bcebd0c6b27e44e48b21142518b61ba862786e21314192461785b61c5a0dbc331220643440db83748c1b0b944d745c18c1a17044c1460d85660ab44de4607990630ec0738ca2840739dc10182628c0b18145808b890b722db2302cedf160616bc57c451d8d42193a28cc5190a3a00822f1c3370c2610aa2e3cd7120fd05260a681490031170615389848b7f03c4167859088d703c42c8868d0d320a4c17e85c108d630445dd446b8d3211542df846a8b83164407886970d1a1a642e082928b8704540a281230aad17062e084550b7e11c43be8e390fa6215456d8adf1ed642bc55b45c197762ed487d8ad88b7f0f2c1e48bb48b230a4c73a829316ea0f2c0bc80f105aa2a1c059854b0b822ddc7fd8e2d0dda032c3ad86b907320de422f85911dc215942df45c196ea0a4c078817905aa2a1c2a580b30796112434a82d315f603147918ce50dda1d6c1cd880b16b60c445b38c710ba209d464445bf8fc22d6a1bfc37f005116f608a81450aaf1b8c00545558c0e054a2a2c5570aaa0082281c5030a8a16522d4c5690a7e16422b9c5bf03210a165e08bbd168907564408f5681e30a142b980f1052607545dc40f181e20a160ba857316f239d414940f18ae62ee41498bbf07a616a41428add206a2f0c0588f230dda1b5c2de80f08b532ee44398b788ae716a40ba82931cea15ca0d6c2b7035916f606588628b530a4c2d480488b770fec24745a9852616861e4845508d5083e1fd820e8ae744bc5ba456b8a120adc32145619e0e3f6a2aec45b05b6076483e907b05e615342a0873b0fa63e9c7dd84a189be16642b9879d0941000e00187448a2f000c28b452b80061c0a0d9c003036502160018084851f000c14741a38006068a257c0031079002e001800a895b000c35944ab80061a9a250c0030ee1123e0018774891b000c3c544878006123a241c0030ee50fee00186b087f3000c35443f58a0e19021f7c5b90cc10f8e6f68e931b810d5623e8dd0860b1a3c73c41d588aa2efc0ea8a9e82d73d74065816a821b119c08642c38bfa152c05c8ffb058644da086c6830c0e0432181c2dd1c6a197217fc6b51ee50a4e14982d514060bfc4f1849f14010bfe181845505fd0c0e501830313fe28040ba849f13c50c0e501870514010a4e14989e305b617f44d04293859e0a4a180d0251f7d0a4617486591c721f4c148873085ff05d44ff4025804a0592162c7f7209d0a4e4d0906d14050096001802502c5097e174840522aa0592122c0030b62015c72e90910f9e045409186bb028a059479586e081471bd43eb8f571ec2454a009c1370541000e1f184ab0cae000c009881d048a028a009c00307c612ac32b8245120e0b147ff80cb08aa11bc3be8e3900263fb442a886d10c6224a122c5eb07c506de26281d0814705c4483401380060f8c22a81b7060a0c0c4be8657086e1c8c12f86f10f9e1dfc417400380060a4c1f184ab08aa11bc3bf86e902c6047c1628c07026e0f9422582ff06022f9c5f1840b0bb60fd40ae400588ca0012004c46507ca112c33785db000b004c7f886848007000c1f182c50955000e1f1845508de1dfc37481650f121af460381371ffe121c1498245091a1a24250800311ce064489288c280070f8c2558be107f6000c15c852a80070f8c22a846f0efe028c0bc80e50dd2058c08f81370006120c41b400387c61154237877f0ec60c1417f83f90c720fec3c486bd0f061d5c14984110012001400183010322051437186c520020d541f782d311350fbe3bf86e90efa38e41f744a18b420f8a246c1b7126a0fec257448381220572122c3e308aa11bc3c1875709560a4c0db83010d2e1a340b882fd12f2208c4b780e9048a120c5ed448787c62fb425543ef87c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c17282670556086c3988fb916d204dc4108ef916ba17b4117858a83572dfc2ff8b7a8313195c13381210b5a09dc2db86af052a083425741579f422b141728b7f16f6151c8518eb716fa3edc5b99055205615943e287cd014e38e435c90670b16032c5ae83d70126044c12d82391481004e7d08ac516fe2dec35290550f8a38e40098b3103a2020e82a87c51c7241745b982e50cae099c590873116d20f94474829f026e2d740b483c304621e7a009cfa1158a0b94308829716e61164009816c805f002404a802f179e127c5e4402f82ae00bc5e38189169206ac5da80831fae2f120d5c2d108da2c6a0c4cbc7214603f65e280838f8e0622017c15703563adc16d8fa1010600bc5728ab915c6151c40f402f9d6e0b6c179873b0e7a0dec3748e3f02ca058c82a80b701562d345e583a112b2039409080fd14be096c0488bdd184a00bc2cb41ab82ae06ac16d808305e61cf471f905517722d340368bca83573e8407290a31f6e06ac2b282d905e61cec39e87411c721ba471f86b902ca415405b80ab12b22ee45e5845920ce08e40b680d514be04ec12d8091041230920abcfa10d4a020c16d8ae1178e055c5da82971692062432b8267054e1be4590873b17461a5c7dc415782ae2d24842905c82af055c5d18b210311055e30884670d0e15d42bd81851d9619440ab84c521421032041cfa101060a5c16d837f086b0764572437f85b6020c179873b0e7a38e43748e3f20aa2d341bf83a185a22c7a1bfd16b174e10d447442978c1e3ef2041cfa101ca06ac16c82f30e761cf471c8e3f010641545dc905d1699020e0728fa10356119c30886870af615d4168808283572b9456c88870a8e4154815845905b61f1405b8e3920ce176c0b6408385b20bcc39d873d1c721ba471f816320aa047c5dc8b1f08b2419c8b5816d01962e9c09b83a7030a10f4151815d00ea020a04ac09516fe41b454440959cfa025414b903903550a5e5e78bc905b644ec55341aba0d60b6c17885fd154a2a7433286f320b902562f783a11549002604a800916f606ac5c041d185a22bf20d5c2d515123fec63a854b0dda2b1435c8fd30afe1d9c5be8ee116b9002616a800883130b4458d40fd8df21d0438982a70a1206ac14b81e48013025407e82db031200242fe8aa6801339e416d85ef05e61cf43748163023e002454b916b10650026231844b07ca002438f840b09360dfa0c4c18905e20b6c34481d1154242fc5e241d185b60744161883285e32d241618a7e83a31a24231826f0d5641341788a7f15461cf410d86e9152e058c22583e5023e1c7c20584cf0cce172c0e890790042072419b8514886b04dc0b684350b2d03f607e8fcf170103f607e8eb70a6503f616a80fc8473142440840fd81fa19fc0c4cbc905862a9a07ecfcf0d45025604a80fd0ad20b540c4420987f21b0c800418983122a745dd8bb518ea39e456c41898412062455085a9169108265a785a9154d062673c8189157216a4537418998ea29fc236883281fb025407e90a317922e0416d8bbb047211644b080e51ff631d42a586e719ca2b9c3d98e390412419c0b6882d028204ec53080d703121b2a07ec09501fa15a65bd8b811cf22b140c1cc7505aa2a2207ec09505aa060c07e82c3153903f60c182c315460b6c07e418395422f2473c85ee81fb0b0c55382f30e7a1ba40b1811f106a03f4249818f030614fe265840c812b02543448b810a672f24161823985aa2a9a04ac09505aa08e214bc121183a0a5c0c5813f0be217dc2dd402f827e1eec017437b86f615a429f820d0a6508e611c8a8916e62cc42d4d0111ff508e611c82db080a0b4c3554239863208e405c8aa2863302e4544423981722a740368a7e812b0b5404a418187c20a6a0bfc6df0251038e0bf81810e61025635180e5012a0c6409b85a9012a02e45448a9d14de0b64071409584721fbc04a8a891546287416d82b9080902567fd86e90e7a02545e28b7b04ae297204acffb0dda1c642a582c31482025431fc2d315f908e62f78a89047229ba2f7c5ef158a0b0c57045ef98ea34545bd43198d46039418c85a984561fbc05c80b715122a8c42c8a9d143a116415c82c70bb6422a18cc6a31072032c04e883705a602e405b8aa115122a8c42c8a9d14de29e416d845901aa0ad417982c70e7a1d0409d86e90d7212b40b1811f06320efc28185a90a02121c14785ef0c7d0c6636681830896102c20683e7044a34340e88f35063201d4152483981722a248638a9c906f02e45518a9d106b2a5c1f0829b10670b4c53c47e98b621fa2417cc851e9e3712413c3e11f2e3dca412c26d00150e1687583851f2d0bbe15c82ee892f44a42f987d90d6e125a2c5c3c30a0e162a0abc61102ad01be03783b890473a24872481f855e3e4a40ec2191ff5205e05c911d1ff5205612a8f5c902316341c88e5e90130e7421045738bea15ca1bfc37f0805201e22d83029007417414947ff8ede058a295c1150a551ff68a9876f20291cde09b83da8bff417437990548bb704ec28b41838b96176c0c144838cb20b9c6b387370bf617fc24147fb9cf22ad23fccffb15051fd6547870515151fce7fd8a708fdf037412a81bb1fb1120e13684828fd73fec4cd46cb87f21b2a10ac2dd1e96429414882150cc911ce1e68472848b39743e28e3922a6091480a47e78896) (q (ReplayFast.packedGroup 6 0x26a454d8171151e054c5568aa910d226a422a822b031603742388f5908e60efc54f83071529054e25785a1135205c454782db0a2a11542378c070efa1dfc09b8e390dd244c40b18a81023e41740a98a9e8a2b12bc2d08515135114ce22a846f0efe1df46038fff0e661cc402b88248a57200c4ed41538b46183c79f857d0aee054c2eb91450ca11476049851d053e3ea228dc17103d114560b883fa8a0b42bc54844fd903605e227dc1bb22310bfe22a846f0efe195c17f8733073112f68a98517202912be22a83b48953169484141ed85c2340a0f4c4691d1d05864f3816113d1031e06381e903ee092c2aa8650818f091c121857703da031c328449d818a037a247cf5907c23cf21e9c9db07a63fa454044838f7213ea240d0870efd11d61a38de0887f33bc20c8ddc886b146c2908020884f1ba40b243fb88d240da1e9cb5307a6276a1e7cb63079a2e121dacfeb1ff50076136909508aa007416981710ec60d9c3bf904f0f3a39943c84367919a1ba471f8ffb0cca26a2116c37f02d9058617f89e0803b09b400e816106ce2dd20b0c01d05a6222c22a83b4803b09b400e81611d36115409582d91d6608b439d873d077e38e4374816f1c4a032c09b81c30672427c0b2811f014e05740458faf00310ebe71c8373897a05720b0c2d3170a41b40b0401d91160dcc1368455003a0ebc359870517150ebe1728455078e11c43be87831c721ae40b681370bc6183c79f85650aea175c1d78650803b11542e983cf078e007416282d515210a7e3e287cf1c721aec0b690f702c5093e14f83d70886093a1e7c689204d0ed63828b7886e709b474d82d306ce09b422a8373170a2e0c17f88f705ca0e6622a8c0707323ffa06dc3e508c60cc41eb809306e20c6c381838101b60ed21d0c70517110dce23486a5078e04466fa81111b110d9e17285e482c30b445454125816e04940b0426d809e09b45578171009e26b422a8ab5084e413a136c04f11162ad2027c2cb009e17ac22a826c866b43cc898426d8e0a2b1a027c2d1009d062e16d84550efa062c3bf424f812606da027ce9b049e09b486b8475009e02447fc813705a62b2c71286f50dd21fca136ce9b05a62b5c0728acb05b6224422a826d0e761cf40c5ce390dd2427c712816f03160592127c36702e21d8c19a845520da093c4ca436788aa0d9c1b98ac886cf0cd422a8367111a2b1c16d823f05fe38e4712816f07333fac1bfc0570a56058a1b3c8bb066b0b2c19a417f806a05fa19ac45505a60dcc5654319878e2caa178c14f05cf188c15184fd08550a5e1308d88852b00d428b426da19e2b2a135c49d22c909a6285859284bf17e44ee425b8be618044ec424f884e11ba08bc2e70cb2081c7ac8f8b1ace0f3c3be877f0f1215bc300854f0e621ba43998483022e058a117c5f320610836354810c831b116c32c82e5040e3fec3738e390fa61cc48a9826b04d204dc15085ed0cee15c42b7818c83c7256c17941d1a24630da0dec3e1083504b60968f88831b081c3d98817202a15440c680d501a616ea004c1710011067e6ae8f5b1a11062e08a81250a2d055e3908edc81fb38e4012c36720810026004802501fa2dfc5bd854708b612a481f8565158a037412780fd16f600945bf90550f9e1aec7fd8a8881fb002401280fd02ae0b747448f4a82af39f40ab8bc720da2a820abc2dd058641f455240fd8012116c33880250d4203940cf80fd02ae062c16e83030869055e12d8157178e2b8482386810cc619940b281630b4a14f41c980a7023e1cb485b822916363a3413b8d9e82af116c16e80e5100e2b94443854720aa40ac3e287cf016e38e435d91530ffe05ba07ec15701fa2f1a0abc0e5100e06ac57182b505a22aca03bc72f00150096004802516f601dc0ab8a4105aa2a2467281870c7d060e35b864082af0b5412a8b7b15120c642a581650dce1bb406e8e390eb6454c09b8f5d166241745b9879316ba0f0c0ab839916d20de43914077804a2b140c18b7a804b002403b8025037a297416e85fd15420b4441182b3163506ae16e8659179a1cf439981aa837b039411582d50586287442c81ab056620ca0d0c3350a5900960728025031725345708a5d08b60b7432c82f30d021cec39e874102ca058c71c87d30e2602ac05b915302de3eec7ab811500ae000c2b8856f046208cc1fd800b0d821abc148859b091e09b40c582b303ca078c2828080804b039416e845b05e60c0c39d873d110e38e43749153004a05ba03bc00903420b5403b41ab88b60b745e68405058e213439d80b7022a38e428b816e80ef095416e8077154202e422d81650dce38e40b780cb1eba097c5a440778356024406e882d05860bc412f90fd014e2a7406f81d114f2174c09590c5029200640de807683a343f454e86f9054e1cec4268423024e2a5a0d5c2dd03562a845e2904d103a0abc5a441ab85862a8c416857314fd068600482d5033f067c40385ef1541067e2f78a6e805f1a240174157878642ca04ac3e50fcd020e0a98684805f3ed430881a1087e10e42be85770b8a00842e7864d0cdd004e15a90888013002404a802f1702004c7d08ac502ae2cc40d58b730c3a2dfc5bd90550f9e1aec0b1811f03a2020c2408afd0aea067a0e8cb7f16f641543e686b90a8e1f140098fa1158a055c59881ab16e6119c32b8b7d03a2) (ReplayFast.packedGroup 6 0x2e25781ed001611540cd877f0dd23c8c1b3423f9eee0912092c45508de1df471c812480170b3c00542079a8e371c7618cea83db05c400541e988aa120423741c1981a08fa0d1cb6d06222d820cec5530fc9066e8278471079226920bfc46506621824127414788a21fb2096cafb03da2baa094cb6f01522e2207dc2e905ca2b3205ac26d22d62b02017c1470259002e234800b02f1007613382c920b9002e2f5845500160ed4545400b805e11542f58129003a02d43c7884f14e629b41e3904f05ca06e43be877f01aa034c71c86e902da05940b180b7023e04840d180030d82213c17283c70372034c06a800b0dc61154827877f0dd200745398705151e03ec860877d1c7205b422587810d6e1e0c35c875706f603940bf8283028a066c3fc808101260f5c61b419b9dc2141c1c9835308320ca4147863a816b1e3c53686b3152100be22a85eb08de1dfc374802f1ff62a2a017c0b508aa11bc3c086b70efe1ba42f58129003a1e3c53983c70e0a058c547811f089600bc860817f1e361fbc2f6819b143105fe00e8a7308aa11bc3c086b70efe1ba418c8f0907ca11941558bf5081604dc0bf402f90d600bc18c419b8a120adc320417f8f6210a205ac45508de1dfc374877d1c7208ac2f580e5003a1dc48a99015016a213c3f08a72816b1df471c91530efe1ba40b18165016a045471c865905d2038c25e41618896102a0a9c1c7081504a62f5845508de1dfc37481291ff62a12094c5eb08aa11bc3bf86e9003a3fec8b58a72824b1acc25e411b814e059208bc11b0269042e05890028203365463780b1119903ee34485d1031e14fc08640c78a8e2a3a054d16b0dd21dfc218829a8107384c71986f8809f2e2c87e8b36803b02a407d82d304de020c02782e5018e00742288c0708de04dc0a1877f0f1244c471f86bd1d661daa054c26f01f6031c0b880a905a6020c02782e5003a1144603846f026e050c3bf913107a503ee05482d304de020c027801d05960404141845108de1e2435e8eb30efe38fc374877d05ca301c09d8fff01aa034c1038165021602d407d8b8b0cae198c2d5853281f70b94603813b1ffe034c32c80fb1acd04061378083003a013c16980a905960b942288c0708de050c3c486bd1d662ce408b8b36815309bc041804f05ca031c054833501520b2c1378083009e0b9400e845108de3aac282877c815309bc041804f003a02a41728451180e11bc0a18789208a29f2054c26f0106007402781710151031e1378083003a114423787890d7a1dfc374804f05ca301c09d877d1ffe0354069810105a6031c1f88eb302170b140b18165120605fa080c17104de020c00e845108de1dfc374804f05ca425406383f11ff61f8c1cc40fb8bf614ca063c0fb04de020c063801c81f709bc07d8083003a040402782e5180e04ec09b8fff01aa034c2288171054217b40858eab1519042e2288eab1eb21e0c35c877f0dd21df44278a8b150a1da422883e108360f1c092837b07f212b43a685030a02121c19585a70622123a080c26f0106007402782e508a210440b88eab063103ee169826f01060074228804f01f604047ac87890d7a3acc16581608203158484740fb9eb242543bf899f134e3f2c4d440c78fee3d62054c2e5212a301c0a18998810704a40f4808321b2435c0ce85d902e20b4c45890b708d21a8406e80c681172e8437a4083825209bc041808b01f60b4c08083f1045602a2080c2db08aa09bc09983f10202420c2d281530cc6042c0e087c482a73d6454f41018efa1dfc3c48e390dd21af4712810105ea2aac15c8a2082030b6c22a82c5047d03ee0458083025207a40b882d302a603ec09481e902e2020c045810105a6054c3be877f215e38fc1fd847282a711a4352813314322a340a98a8b0a12451c7034101811607a40b8831905a613ec07dd06d0a29022e041826f025207a4072822b0d6a022c0cd810101f50706162883a821704cc37887d10952198a080c3f1015103ee16d90851c4a03ec22a82db07e2433c39d873d0dd20b1207dc45505b642140b78e25150221a451082ad0272101414a909e811704ac0998fad029e3ef40e0908302ba186c2ef81010116042c07d80210032091c29c80a4833704a40f481710d6a11541f8819b04aa1e143e287cf0d7609bc0b884551c720dcc162816c86e70ba417083fb16710b1671c865702de038c1bf4255858a2e120cdc4550fe9020e09481e902e204cc048808305a6036428c82db210a0dca06cc25503763ecc7d6819b0032036440a451988aa0c6427d815d026e14543c287c51c7205b41708f59165d14567ac8b7889f71df43bf85151c7238fc27d877b166641745ba44fb96f2050c59b408383d20244094813309f6057409b808305b64214712408383d205c409486b50a2a11a43528455026611c428c808321aa103406d8e8c810716942ef85cd0cc61f1471c816d22a60b8459c84650105146606d83ce8a2b11543be877f1c7238fc712816d05c21daa239c51b08e50f4e71f86e907a63f6c3bd89d686332a2c53e8319150d11ce5c3877b1715054e5468a91150e0ba4117412985a6054a054c87305b61154179909f0e761cf471c86e91c4a05bc0b28057022a02d4054812901ae1b2436d418b8a3219420a9c5eb02a6115425785a1031605c43fa418b917626920a9c4af0b42))) (q (q (ReplayFast.packedGroup 6 0x2c9c0a389c7043e22ac2ae406d828e002c57f8b1b03fa2c9c3458b25138e0b6c7188a7b032e28bc03680db156a02f413e8b170dde2c42036c00b15fe0b6c58d8af1043a01b4157873d162e395c10b8b10832f0b6c0cb41fd8c6219c40058b1b02e606e657f8b2705d2116c59189c7037222747188ab514f631a4517819785724192099c1330bba102a07bc45b071d036e06d82531f66038206dcc4b01b609340dd819704523d0c260808d0401036e1298227049a06ec0fe809f813e03dc4a9407d847e27a41df822f16f209445b18b8504be096c5c5804f04d2032c05880db04a6291c03e80f50da21b5436c820b0eaa08d2134d0150dea1ba411f8f2313d1097e22c823f13d207b4565425180160f545bf422f80162dfc11783d516c508be12f823f13d2096c5c58251045e2dbc2119120845f002c5bf823f13d202c41df833d07e20c44117425f970a0efc565800b047e27a45bf80b103da107421986d30dd21d648858397023e0c3c1888b6f088e3fba12dce7904a3002c23e8b7e81b7002c11f8b7f018a157c06d847d191d093e1c08400848713047a1423f801605cc5bf423596de0c441ac8b84845f20bc1aa8f4f1915082e0058b7f1c7240540659153026e117c3e9845b05d2196421186750ce62de42b285ed082e0a9421b837907720ef41ea807483d3112434a847e83a3404479141c188b207b20c5c0690675062626381f90a51007600e914b0dea1bdc10581231c7e1ca40c49138830b002c58d417f8ba23d940d74009801600220a3c00b02e62c6a096c00b02e60022094c57f01c2091a08dc67907060722089c7450b4a1e1c3d68e04822307440888deb069a371a088c351223d03ee07d8a570b6228aa07dc5af0b6a28ca06ecd7f0c72356a024c00b0091036e5c2854b151d02fe22c8657104d022e12d808a817b116444e40bba1fa273a009c4150e29002e0098763001502a634880a8816b3ec404440a988ce04343548eb4812713c4151408b84be2852011c9f70436275a009c1710016004c12885eb08aa3e8406e802301260f5c08980a70116197c0b281291d121b9a045c00b0026008c049825107ae3e842f58455031604a45c282e90151008e005801304a23e842f5845502220b540118128802717ac22a80130176024c05f817f0116413c05e408b8176022c2f580930efe1ba405a82e5023502fe07d811a817b3d645ba408b802602ec2f5845500160fc406d80bf05aa04a405e818508e2051c04584550e0a04b20c2c77d0efe38e471f90b920aa04b6117905d166502fe05d85eb00160b5405f814705d219c4009845508d214742f68eeb1eae04dc3eb8847074d02fe2348671001602ec16a86a107ae37d205dc5eb0222062c05f800b0bd6115405d88bb16de0aec092c2d1160502ee00585eb08aa02ec1688afe82230f1c1e08b5e817f17ac22a801301ca062c08883c708e21dfc71f80bf024a217c82a8b8b166e187c474412581ca17ac08883c7017e1154238877d1c72062c45d8b79024a417459b41258026115423887830d7217ac5658b6317160b942338e2f023615940488269148d02fe22a84710efa38e421180bf22a5044600985eb031622c422a8b8516be2bfc1e084710efe1ba471f8a2302c6198c733811f0b4a10347468d12817f1154238877f0dd21df43e98fbf04da21ec561816302ca04ec0918124817b119c0c240bb970a203c5b5401380160b44005811107ae004c128809302e202fc05d8245017a02a45c140bd817e05c405d824503d102ee00580bb02220f5c00982510126037408980bd048606fc00c802f014e05c47d0818b017e059437382351d122ca40968b8916422db2096c2db0566227a05fc1710016004c7d080be82532e2c3828b86817f002c168818b017e070422a800b00260944088809307ae04b412782e902510706005801304a2044404982db047e227c15782d10381093e5c58b391cba0b8412741c195e6121457a40bf8316002c00982510222024c41682d104e20704017827f077e02fa13fc45508e2008c3bf8b051cc22e2a0e0c1c10cd109c616d823f113e0ae451a8485146504b6009811103720f5c06e888b160a0c1c09641b9964e2bfc2b98af0817f03740898243037e02fa009c17108aa004c0dc8b8303160e820dcc27100262ba444581711591004e0b8800b05a2004c0dc826c84e30b940f4c11101260bcc84f873b023e0eba0dcc2e508aa002c17f8eab05aa2c0a0a3c3c71709004e088801305ca024c08dc1e921ee301a054c455078e413c0dc877f01961ba408d81128027004c0b880a88027115407282db056a004c1638147080a032c04e813700ae427c3c980d70246048444286ca815302a40058ac101b62b0c25382d51595095613c81e6849f1f143e78e390d7605bc1f98164847f0b6c127422f96d6036c5ba4129801608bc11f8fdd21a211040948f4d04fd08fe5bc88eb047d093e15a889e8027115416d8012822304440c581710bd62d7c45d8b62848b0b8416d8b34843b2bfc0c88af0822305c422a8111001617ac5c183cd08e21dfc82c82d51711044600582d108d2062c35285eb02222bfc45d8b0282231154237877f1c7e39741e781108383114c0e0418b85aa002a0c2c6111c5e15d42bd81851d96062a02ac2db00a907b61e5827081f70b6c07d40bb81763eba0cdc68b0439) (ReplayFast.packedGroup 6 0x52e0ba817313bd050621d8d6c80b7117402d41218162406a077c21f0ab9035679189f103b2008a069ce79157d0256169866b016a05cc04a8e7915620b3c55f86f908da1cf42c886e9000a45ac5674095812a0b4c167806d01a62d7a04ac173059e118406a89df0d0a0b547eb8565150602542c840d582e60b4c0698bb71381034e33580b502e60b3c2368fd70b2102d605a8b2d02ea0a3a05ac2db051e42040b989d0815b0c843e0831e815301240b88080814f0124040c0811d1e09b2040c179010209bc0a5408182f202a407782a501020a6c0ab82cb04da029c14988d7015203bc15280810536055c165825304da09ec11780ad04be142415b869d05aa097c05a826c814f1164129827b014e08bc05691290be6097c3ec82b70a12060a05ac18704d1029e129827b0d1a09442d88e5d0f8a1f2c71c86b702d6097c8618266810303bc15280a904a60ab417282cb04da09ec040868d04a2195c59085b11cba09fc84887c50f961f3c01786ef0246048471c87550d6e1aec149816508b2416c83381410196034c053820b0a0e434c15b82090c76105c20c838506ad029e3e786bb02ca029c05a829e810302a412982cb04da09ec07782ad045e116c32e856d0fae1f647bc8ee90dd21c4435b80d501a604dc15585f302760aec08f812309561b0415e820b0102057404b825f056e142412a8266857b17cc24b827707e90aee22d8a590cb90aae15685c302c503be07782cf04a103be054827b0cbe094c16682cb05f209a41368549055616c407740a982f202a411782e9059e094403d8022815305e4054869102950a568b58e6507dd002e0058e750c090a46148800b82ea002a148c60500160b6c179873d0dd205cc0b280b11391067e036819f17a216e45d5427d825a008a13dc27b001205e213dc1710092008a0b6ccb70b1232e2086ce81021a05b4619423b97a62ef45a840fb81f608ec533419f8b6216d45d64187830e067a133c509056e18f212ecd8b0b0a363211dc65f01f629542dc8a30846308c42a3915a8463287c2a98a62845b0f64004404d809a113a10ac4e31e710136420804d22a1084e8978b62841f111c69542019f922d920dcc201043a16c411a40379d4600dc18f407b860201ea0d5c45f03d1063638e81aa830b16341c8859280f7116c32c807a82db0d1461f410d86a211d207ec68f0219015615c80548147182c0aa884480ab0b747e34023852a05d40c2829513ca008c508845b00aa283415a8e43058e1e6c4328293026e17b41ed89f680ab028c5078023142219644f282db030a0a5402a89d7054e08ec14980fd0c1627dc0b682d5134905b6153826704f6084c37c40fd8146283c0c28023142201544eb89e5054e08ec149845b05b604dc0aa816d108a1bd45a589f680ab028c5078023142227940c2880d05aa26943c88055031a1b9c4c680fd136d008e14a81b90526008c4418a0c804706e414989e505b6061414a8813141e1a2c75b8005004506e64f282db030a06e45068813056a283c16a89a5105627920dcc295030a19ac23689d6832f0b44036418580da0b4c0c28a0e8147028c4f24185814627940ba82948147203416d82f320f641f439d873d097238e43e986e902ca058c01a80a31422116c3398fbb22a6405426f85990a62015c08a809d0b75028e16d818505e61cf4374873b1c72028c14a880d032e0a4c22c905d218e05b44eb837f0cd609f4506419785e61cf483d85a5052a085c4fb827d204e28320c2c2db05d6028c32f82951642204c4fb8a0d030a28442308fb513ae1be4236873d042e03c2051c295014628443478a0d0d2627943e382db101a09f417989f70e761cf410b8e390dd20a4c833813f88b208b2051c65f052a203417480a30d362794179907d0e761cf48a68e390fa61ba44eb9153202a3eec0b28163027204fc1488215013a14c401a8231041d06164f282e908b60a54223865705e641f439e86e9100205941ef8660814719c450782950d3e283405189f7017a0a4c3f482cb032d028e7b987c51c7e1f4c0518f6d13ad007e6ca801f1b1d05be6a38dcb0466327203dc54700f5057e2d7910481ef0f5407b415785fa0b2c0a540f581ea38a40af414787963e4204ac2e501a2055c847407ba0aa303c81587c5006a38e4071816d0ede05ba03bc36b008a0c8a036c19700da01da002c3e508920254002407780f62c8c03b8b17028e271c0cb8aff05b606145938eb7217a2bc20c2c671037101ee0c28077162e01ec4418b2680f7051c4e38197214e2bfa03bc147138e065c57f82db030a22ac22c825d164e0aec587906720ba05b406680cf0276117c79180b10dce1bb437487d30dae1cf47c28b23058a29ec176906d164a11240f4880b077e2c2c07a882900f601dc15e42c59156157416a8b248577051c86489c684bb11640a389c72192051c4e390970ff5002e005825c83ff002c0ff414b8016052a156c00b10090a9600589d48537002c4da429580162812147c00b167509fe00589f484e3002c5ae426d80162712134c00b1345097e005898a84b7002c52642538016281a128c00b141108d60058b96845f002c505422780162e6210ec00b1729082e00589ec8403002c58441fd80162b4a0cbc00b02ea2c6a05ec2e908b6085c3eb86f51eae05b42f6873680db002c58d8aff00da2c8c34a868f164a)) (q (ReplayFast.packedGroup 6 0x29e24884951de23bfc15b403d814e131415d84c3098e13141d283a3007a00cc70883a50986131c6538d5702e234b438487011e8e385201ecbfb007a3052072c4e302e23c8464940a9808e36ca028c04704fa35f40fd84c5008e148407a4047801211f4054800909861304152827d098e1314290851f008e01446f6812d1199014609685210986131413e8df1098e014428f84c10152002402382a505a218da028c51f0a42130c26084c5098e09f40548009008e34840e68841088e10342038da31be2009c07c8d0d1df61eac61b80510579011e15280e502e637041648841081a009c02380f91e2e005c12f42c99be20b24168819e859334846d18df104ea37b42a3809505a22c4a163d12f1cea2dba0b9c0e5018a009a004c009014d02a6054817502e609f4260851f0d4611f46f64173815211f428f80a914ea1314054827d05aa05cc0628dc1072631f2054c51f01521a8a162c0b118f90af60188f511e8d00f66168c47189230c46058171007a2e7215dcc4106aa06b60d68de8856f018480642ad9b8230dc0d68ddc84ff09fc6b742ab8d3e3622152c68b1e0509f61528521041609f2152c52101a50a6e23e810a835f1a540d742859706152c546423b84760a120c1ce07030637d207acdd11bea08046204085810a05cc21d814f087202142148615088e00dc0ba847905360a9407a904105a20982152c085088e053c23c8037053635ac6ba8201183d0a6e042847b02ea446414d808d1e82362214dcef51b110a5e0bc8640851f02cc23e8c411bd207b4703427f983e06b46b5427b9afe35ac0d58d6e82c3132c2ac8161064909c6298848c84db117471c8773202909a621f8df284c709cc665406380c602ca12fc45f04aa13d43ea42558f923afa0b3c167073508ee11d82550be62d5212ec141021d096e06c873a84ab17e411d425382ea020209cc331027109462a58250817f3dcc05f83e10f9e0c5435d838902c9094606981790b29000e00186c1202d092606981791bd508fe02280ac846f0114117831e846b37946f881871b9908be2238b40844f0cf4287421f867a144a10ec33d062d085619e832c804b142c0124213869e0092105c3c5004908261e8802484030d3401241ff869600920fec313004907b61a4802483770d1c01241b9868a00920d6c343004906ae1a08024830f0cfc012418386a200920c0c50d004905e62838024821b04341214177816205aa002c68b000904a600781288267112c09940b589de02d20b8c059042905ae11f89e880ef131403b41579106002427e414b825a098a09cc3d50f4a202a093c023022335dc12e8d770b0e16246c8410d85aa3c2a085c11106ee009207ac0250a5a0442069c3c3004902d61b0901c8117022c14940b386ea0434012409586220092042c12d1d1d009606a80b302d602cc06a802504262d7a012c0b301aa09c40128b650d1602140a580051e462d6c37384591c72425c0694085816603545ac80b301aa09c40128b650d1602540bc808505a62bda042c0b301aa00945b2821b030202d475b8b5a809314f4816402581aa02cc0c18b63010a00940ab8048810b02cc06a8271004a028c085402581aa02cc012817902ae277c0b88b5b02ee02cc06a867104e2117437387d320a210bc7ab841f1f7a0802012c0d50166055c4ef8b5911ba09c40c18b6305a606ac57b867d16be0efc09386e70dda38e43ad8b0f22a6405455f8057019a02c416a8a830a96294c07a839b147a00cc0128085027202d20c1c0b301aa055c4ef80b301aa44bc5af417182e202d40c3813703061f5c7af8f568307035405981570306277a0c3c0d50166055c4ef91530dea060e37481779fb605dc33e417181aa02cc0ab81d113bd05ae0a5827082af02cc06a817304e103560ba80a88167055c0b9817102d602cc16c818305e61cf437480d48307060c0ab868b05d60b5414b40b3830602ca09fc2f30e76195c07187c70e7a1ba471c813f218d060e16d85fd1cea05c40ab818302e627ca0c1c157093224240c189f11f422a520c1c183093e3e8454941839c7e41540114171a14e060c0b880228053454419b802882e305c416e81d903060b7484089f082e305c40ab418382e6055e0968e75041502ce73a89b0809302cc02481571cea2bdc0bbc2d11505055e4ce82d1138101260bc804901b21cec0ab871b13bd055e02481792242036622d82e91c721f4c8a98673225204dc2f683db0b210126024820a816705e47f087d70dea1cf406c817703fe1c6c1388157059e116c105909703fa02cc0ff826f02f2060c0dc8f6d0f961f3412480b50e4a1c640dd81ad04b505de00480d99fc21cf437a87d702f2061c8a9813708b60ba489486730bda17d41ed80b502ee2d6c30b8eb305de2c1c56880d91495061e7f086f522a604dc3eb845b05d205e489486730bda0f6c2df41838f0a08d20bcc18302f227ba0c1c1831cea2d820c1c175043905e60b9821c821705c40ba8b5f08b60b4c0ba814b15ee2d6c79181ed02161b9c55f90611c7202d40128a3d05aa294c541410b8d2a0254224845902d619640bc81af05aa05fc29e817307be050408583bf02e22d7c46e8a8302961cd45298ffb1c5a051c1be86e7019e33940188e39010a04ec8a9417996b205c616a82dd02e6042c11b416b82d62d9411381731cea27ca0b5c175044d) (ReplayFast.packedGroup 6 0x68e76a81a307c5034e024812d0a7a0be41808e75004601cc06983071daa0c3c4fc430785e600f422186c680e7012412d833100e6388426084ff060d0c3e04a83e280e70cc40398304860f1b142608243007a156429b9102860b41fc0ac80b285e7096c01e80bf0eb901ce1f5844305f20c04024825b0662440c710830502b201cc04b82f302bd0c161988ba9086a1c5a180c23107ca09dc3af8f6485f3012412d82f904620f9415286671e610be6395842d02e20792024c15704b607a4024830101aa2e2c16d908105f10c0617c826da2421f4c7dd856504d9012602482f984b607a406a812d0a7a0be401142ff806a1ff217cc15705f2285c0b5818d219e401c39d914f13b50be633287d10d7a433c05e89ea81df260c5198a3501de28a217bc3e5059d0bd66f88e0303fe3732179c4c103410bbe01e80bf0d310bb68168bb085cf0b440624265825a0992170ce011bde06e46f142d99ade35d40c38d6a805f00bc6e08dbd0372371a017c02f1bba06ac6f5402f830e07fc6f04009805e00220d7c1af001108fe11f800885af3694004425d84ba0022117c22f001108de11b8008859f1ef4004425f84be002212ac255001104e609c800884db09b400440298052002206cc0d9001105060a08008815b02b4004404d809a0022165cebf0011083e107800880b7016c00440a38146002207bc0f700110016002800881fb03f400441e983d20022164c49900110af61aa800885770c14004419b83360022155c2f700110a9620980088537212c00442918cd60022147c645001109f6272800884ef4544004425b88ba002211ac45f001108c62238008842f1a2c00442058d2a00220f8c68f0011079623f800883c711f4004418188f600220bac479001105ce23b800882e3112400441679ad6084c60f40bb817627aa0afc009066212da09fc3d5001104c60d58de8821f202c0044101851e002207dc5871b2d00f6296803d0a4903e608184c30c9d024e3d5800d1ded0216374875902cd01ce265832480e31e9c128402f87da043a012c14f001204b40ba802f0056081482484790086024c012807100e60aac0a5803701f2056c0f782d10546158c40483551c0e06ac0724073a092041c2af8261020101c60ba847920920e5416a8063820e098413d839d08423a747138c6a804b053c0048175025a018c012904104c90096015800908f200bc0969049004a0e540a7804301263a1413d406385aa00960a780090056010c049812d209200bc0ba8025020e157c06f806304ca31bc6ca8e271b1e060411840638ab600dc07c402585a2036c015802f025a4124021814f0126158c70a80fb033e00947034043805604b4824814f05ce103c30a8a390c9e130c58c85288057053c802802a8083034c105802280570104015800902ea04b4031808d008a010c01f808500e601c434f828305aa09940988667004d01c60a786210d063c6c03841319ab6361468587751afd0216004802f025a118c04240638082053c0398062824f2fdc0934073829e024a031c06b021501060a780411efa0ce430a90770386011c0314041808201cc8038fcf001205040ba811785a61a7a039c14f001201040a081170d2a024c01783ed02ea04b4098831f05aa038413080728263053c0e1841f0541045e020843b005e110c231811700120fac096814f026219ac793840f0c2a057477a809917223f4432887a10bd23b5c0398f6e8263053c049802f0ac6010421d844308c6045c096831f026218dc11a841f022618d2098c10b005e158c096814f02621884341820b022620c46908df10d620a42098c00914ea0502020c0410012118c0a784290c2a00bc096808588fe0214231847f0892158c70a8637041637d2020c00908c6053c2148615021e148c017847b08420c7c1c0801902a2056c05f829a805f00240a7802f07ca148c02080190702083a020c009088e053c1f2813100820572049c52d007a024a07ccc4106aa084c7034093817e024c292400b801618da072cda1198e37946f082770c720a42061c2db0186264205fc52d007a14ba05ec2e900f502a623682928103020405481e3139902a683682d113550206061802280ab02044d380a90526094c4cd80e5017a267c02a89ab0d1626a47b987d10d7a3f3c09f405588b615cc4cc8055132a0c0c011405588b63b447de89810bda015205ec9a701520a4c129899b010203e44d580bd0d6a02fc4cb40bd934e02a414982531336020407c89ab017a26a207cc081000a1bbc4d48999042e2322072c08101520a4c07c899f134e094c4cd80e5135202f410b89ab0e7a3adc09fc191133103e64d38253133603944d480a90526057c4d58eb713320b5c1c340e584a602a414989a701f2267c4cd813f13563adc4cc821b01c904fe22d85731332008c181818d132a0ae4768898081f3266c04082d3132e00144d580bf84b61c6a054c0a904a6266a054c9a7015226a416d80bf027d02a605480e585a6265a054c9a7056a020416d88131c8626a44d5844908c21a2c7aa802308fe17b430b873f0d6e0f5414b40a7812a3762039cd6b1afe09ec0ff83a51ae9014613c81e4808f14b4693803d808e36240548051008e131c26284c30a42147c0e6812d03f607c401e8c311bb2352468e80311e8e1bfc723874b15aa376c0538dbf074a0e8c03980e51bad)))) (q (q (ReplayFast.packedGroup 6 0x24274806102fa002c0ad841119820454010821501121d4c04d84ad006a00e46388d13038a356a010c0771b5606e46d181e31b65000600581590042005c0f1805b00ba00ec00081ab19f60a240508daa80030564000805b00ba015c00b80730512018c676407382b2000402d805d00ae005c0318da08077017402d801703c600840ac815b08220d8c0048089013600ec67682891b4100ee0be806109d208543a6803b051233ea01dccc119ce00ec08a83f880bb005c0f180011aad016e00b81e30002355c00b81e302b233ec0be801703c600840ad82f7025a104402e8073004a335402d80a5012a2d0c0668542814b02544e940a18a5a184c07c86be80e701740be8017004205640ad841106c60db400480890136016c6608cc7199a13a410a84a31d85016e01d85bc80af36c4144828b19f1005e02b80490016056409686a7002d015e024800b025a015c0af801680af01240058159025a015c039825d00b60cc430940738c9210ac3ca803f004d015e275800b02b20c1c0d0808f06ca214c7a991430926097421d8679075a160200bc01712a6009a000c00b02b2120c0128001096a450c0058159090604fc012400182b60564005848302a20094044809b05060084208800119a236b467a805706c6378c02f807280af01246f7838d1c1100060ac800b090600941988000800f160c2c385851bfd00060ac800b0906056c0a8802501120a0c01082f7025a1044215907f1e4e17b4245861b07be110c02b800700023684660805f09c2023608a80879de6085202bc0a50446091a003c23d19c1000604d800100ae017c64f823d1add00061418073198e138410a874d0e9e1d2438086e3028a001c0008119010e32b425f821d011a334c1fe85e70ec2132432d8271199d023665685a504ea0a040c98211018a048462a40879d060dbc0f18cd480e700ec08a81450dc21b8c36e83f90e9e1e2c244817b042a347c0f58de48043002c0ac815b082236746758cc5022a01cc0438483004a02346de802100be372c0a284e10dc61d3c10a4021810e002c25a8020811b0564005808709060cc4012408782b2002c6ce807302b633146758115025a10446a3805d028a1b94371870d0e9e081c04380210d5a0d9487f8d1b0456073c0d8408788220adc6de407399d60a0c14484831a8d0086005812d004200fc15e807300d20cc404c407382b2070a010c021057a3702010c3bf0092009a00bc00f002e0262005c097025a021c04680e5003200840ad80ad00e6033c005827a80e7025c01281cb00e6078c010808d02b602b40e681590822002c15e81311b5633c46668de12016354a005c0730016078c01080630ca5008603981e301fd002e04b815905de025c0968073001605d4046815b015a021c06a80e501a60062005c11700e6078c0ad8097011a02b417b812d0ac6008429e80a1001618d405382ec8143056c04b808d015a0bdc08b856300e6078c70a819f02f2381a031c175101100860ad8097011a02b417b81170ac601cc012808702b2035409680a10226002400c907f07d610ac2b183bf0c6a018c12280f309e61e8c2ba802081e741fc221842b00f2171c29d80cb04f603cc0fa84d50391044e0398175012e02340ad80ad010e0354096825b0746039400c8383073a0cdc031844507d600860cc802081cb05640ad8fc28143056c04b808d015a045c039817503c6021c0ac825b01420064004839d21c5028617b85630226383c15e811b0726322c050842101c9046e0d58e0681e703cc22d854317a5045e043808d025600640ad8073012e02b40ac80d5025a0bbc168806382ea018a069c2d500c7031406f8062819f093424e407382b6025c04680ad025a01040ad82f700e6370205cc25b04620f9415280d502b6408c014903b061102464fc81e913f501ce0398097004a0244024825b012a274c0678da3017209644f08023055e27e40f487431bd9033e0488073012e025406780b9818a267c05c8c7c819f024404b802513a6012406980cf0451034e0ca89c31b460a9c12989e0819f0b9c4e182cd05aa27842c789fa80e7025c1058c27012e0c340248027012e01cc186820b022e034c067811b03de35a208dc097041607342088d4509ba366c0ad815919863bb467440cf8122031410889530136004404b820b011a07340fe8ca1019e034408d8d4d02fa13740da87090e020fe43838d21032a04d4664811507b9046e0f78d74822f025c1058dea81a70ec40174073812e096c0398097041602444a982c480e7082c1c083b9013e0b12025c4ef007900ae0259145009600ac01480d3022e02fc87c82d300e5045e069825b084a045c0a040d3809600a412d827d023610ac212815907d6178414081270a5a134c069412784b610941f58f25036d046e13e84ed017e149c039c09700e60dc2069c1f704fd01ce3bb8c28809700a4097815b02aa189c177402b805200ac025815b025e189a025c2f1029e451430c852680530f9412d802902b6012c179810b029a093c060404b8ebe00a615283e5009209dc16784cf00520c6c025835d051e0b5c276814f0292046c2ce404b87ca00a4198830480530f941678277054a096c096823100920094179823f045e3a34182804b08060eac89f83a90052071c34f8f1b0406049a024c0d300920354096853d05f201cc18083070082) (q (ReplayFast.packedGroup 6 0xe9465384ef0822096c02684c30c8e14a46d98e1708523be40e683ed1632355c00c84e704de3bb409a8cd4809b012c70a804d1c2e184c51281cd00fe31046e88033009618c41448d891d2e02d4696404da176012a01dc41919f500be02380411bd500a6096804c804f00bc0f1808c8017181c0058c4d01d62fca00fc2fd04c900461168023133e0b0c4f04007805200e41df8007012e00440728d7f1ab61bac0ee8ec11a15001e01c83bf00520174003812d001235fc0dc8d6f097601d40ac8e9d05f60a8c05c4011807204b400f8011011e010200fc12d01aa019c096803b008a00e41df8029004e08c40c08e91003d009e014803902b2035409680090b220afc0ad8d7f1b1216242c381731b02360c265853509e61e640d2844302c1004601c83bf0052009c0728010804f00a4096809900d209ea008cd5b005200e41df836f066608d406a812d001216440ad807900221344206806d004e1ee403b807b0c5209f4069407b825a03540f4865503e228dc0a382db00f501b609680d500cf008c73a8a42804f13440968039077e00a403c80271d3a19440a3898e804f08d4004812d00f203540138f2d192a125426681110afe18940f4814700f60b6c4c34011805200e41df836f066600240ac80c900220224033859f0c5618bc070827d019e3e9400f40679a1604b40ad807901aa0a0465d8067028e01b2044c011004f056414e4011819217b4685802900720efc1b7815902b61ee479682830022314c06f80891f1204740a0809f1b0a1d1c013409f8052037474b40119a1605ec09680390052056c06a895300220314319812905a20b54077809f04e632ec7d2816c819300a401c83bf06de056403b82a10f7101de0ac812d00f20a8c17d8985028e28ea01ccd7503c63622014c12d01aa03ec03b8039005203b201cc07708223bec0ad8159196a0afc6ba84ed017e00f432381890c6207340f98d0b1ab6423401c8e971ae600e41398e97019234da03bc36d00ee35d2014c12d077e03540144077825a0efc06a80f300530dac03b84c50776001c014852f0b22056415f40fb80121642079c0ed06ca023c6b5812d077e021c88b40ed877e0b64074c0091df50396085808f1aea07346ad8d6b1afe07746858c95099a0e346c040e181aa04b400485910dd628ec0a18ce081a72ffc8098b3f034d033e6be80fb1b1d033610b8046817327641048b508167050c4e740ad827e01d2053c1710729027e06a8a6503aa290a03dc99100f6264a045c09f0115028632480be813f051c11d403d86da13b401e8528808f02fc0239070813704b42c8409185723172046cde902363742043cecd04a900d601a8f2f016501ce096916106761eac2488f1f0216027c01f825e80df035401440678b82273c4c382a9137d002e30380e901da2fe2003c12d008a0c343258ef71d1a0c844588231035e12442ea82ab0172062c0ad840b087a0fa40208d21001601b40038ed701c20b2a003c00705c1005626c85111d760052005c00b15790136130804c80cb092c0a54061863a08d41ce840280bf37d462081bb1bd101766bf81ff1ad500f624881030079016e6208e070426374202ccdd1035a310202bc23503c901360b38d7e802f078c02481e3002e05cc02b8059008e013401a8f631d2600f436286670765016600b81e300ae13040b982051c421562026c01700ae13040e981e3025a0104235815904d1005e02d804d002e199c02c81730302078c0858e9307fe3cc202dc1e30091013600b866700d21b1419d401780b2078c02684910996042c03480170675013602c81e300b6042c7498eaf009a003419d866d0d89016e0968041025a016c00484ba80b7192c02c865103c63b5403481730a7a0bd406a801702b60cec20686c50346197c16d805b19920fdc6e0405ba102024202cc17303c613bc260803d040a15641218537009201ba02bc1e3005e192c0804035855a00d46178187186500d615681bb040236f2010c6fd20fd006602c87b480171ac41314009825a056c0ac800b000200ec16b907f07d6008402b8009006a3d3468f8d4b094a331c241803905063c9c3ba8e591bc90026000815b047e10440ad8159000204b4005803b05ae01dc0108057001232c41b480491aaa33746a98d4d0962017c26d858900ba08543a88797044e0ac410f400980ae0564096800b000200ec83f83eb05ae01dc004804502b6104476080670906026400c82831e4e026c72c828100c233c46668d2300be045402d406180c232b466981dd04ea2cf2030c4db00ba336467b80390ee9017602f808c80af00840008159025a002c01d82d700ee056c20880571a7a33046738da11b56120c08a805f09b60a0c043405b9e3a05ec01c855680af00840ac800b004a120c69e40358002056c11f4021825a002c000803b02b2056c01080351b4100ee022806906be026201ac04504b6104401a809900ca01a403b8e4b19da331c6f08eef1bc900d61af84a519da0c2c663402180020114005815902b61044193806109d20b5c03b802119ce33c40eb803506d208540248cef0ea233cc3cb84b10b12087a01accf119ce0c9c16b80d5004a134c72581b90f6e0a0467782c103c61952010c00102b20c9c16b807709d201840ad841100420cbc14481a90e9e1d4c371870f028a3cdc08a8738804300040ac832705ae) (ReplayFast.packedGroup 6 0x8144f385f30b923e1406587d70fb21ba438a876d0fd634341998225064e393c0de89e107ce1514706838b02c9004609680d50006001c0f18005004602f40b5820513ce00341838248800f04b406a80050006008c00389e70022278405e80d902d61b9c16a87ea802304b400180d50021001e09680d50006001c4f08011800a008c05e816b02e20b4c4df916b0dce38e48a98137021e0002003c12d01aa00143388003004602f40b580a305aa0a4c3f582190175001606a812d000a000c4f5812d0006008c00382c9135e31d416a899a800f04b4001816b0046279c2a3800702f200440f180471c0d00460968041005e005c6f64007825a000c0b5802313ce41543e586b7027e001c4df85b10ad6261c008859100de19ea008c12d012e000c0b5802320aa1f3c35d87c51c721fac854845901b6183414f4007825a000c0b5802320aa1f3c35d82d10fd50016096800301aa27ac00382d50009001e09680d50006008c0b58547000e27840088295137d00460f8820d20e9001e09680d500060aec4d7816b02ae0a4c0f88291000e26fc14d88b0800f04b400189cf05be195c01180b32152116400e4005825a035400180231336152c01880c5000a157c63682bb04c100160968003004631d416489ae800704b4001801905a6001400389c3002227f414881570152274a008c235025a0064002800700060b4c4e181e905d6008c22d818d00220c0c15382b3136601744e94007825a0064001802301460b5414980070036115c0418303058626644ca818d1da20acc4c0401b846a04b400c8003035e0b5424d80a3052614f42e8820503d20efc175829b006e195401e83e701f2043407e80330f1a18bc04281db0dea40cc6b84007825a006416a82d300460b0c4cb4003825a001c0018a150046116c161818d060601544dc801b13920244153898f18d2276200dc2d30031001e0968003003200144fc8039059214f44dc801b000d0016096801902e2000c022804b142a085c087812d0006012c00c8045142a0b244dc821707e20bac0538095019a09f40028027074a01d41d1816e809700640b88205021e02541f880a71ba101161f8801902e2012c102810f014e0112025c12d00960b742fe805480970b5400c4045812a374200cc12d05b6000c01190cf0e761cf471c86e91c7e058c0b29055008a284c50b805b02ae14aa001c12d0006006401186310ae6063416182b9056a0154168805e800704b431882eb0006008c01982c300aa0b540968058803304b417580030066008c00c804b03b2285a025c12d05d6000c00c80330046076440389ba803304b400c4045825a1f4c71c80230cb2038c0264003825a000c00cc63100460b0c003c2d500a9000e096863100460b0c02a82d1025a018c16d80231396185c39d873d1c721ba40b1916b023e27ec00189bb008a2644025829320b604dc0ae8097000e07ec00c404b825a18c4011827705ee01bc135813f1dca0062022c12d0046185c39e86e902c6047c3a086b905b60ad4202863105d6142411c80450c2e1cfc35b87410e260ad4863823300a2190a001c12d00c6272c01186170e7a1ba48b589fb02c6047c16d82b5080a02ac05b873f0d6e1d0435c87130e7638e440c86310586015403380c30a1206142b287c31f6e17b4025863d07ca09e414981e7218e416c14b80530005019e09689cb056a18c417580db13b60b8c022c59104ee0bdc107806f1db601147924063825a18c401182c300aa41543e886bd04ae064416880630f8e26f406d898280c704b401190550fa21af475987c71359018604b801f000d017e09689bd18d2260a02ecc691311016e096829100b3020450b404d9f7e0bfa014c2310051012e118830880570354015404586b60182021c13f0d4d00f610285b2807704fc8a14039842e063a01bc17102fd00ce09682e905b627aa018c12d01621d92016c1e318fd00a60608153059d001610b800502ae0b24023800903360b54014401982f204b402080159bd6078c703400f827e2ea2006c2e901ed000600a8019025a003c0068079011a0e8c00080ad09760a8c32990710116385a00ac00d01d2003c00c812d001a00042df8031017e191c70a803d03f207340168cfb057a294400a40319c2e00ec6f4402d82b6003200cc12d008237d2007c12d001a003c0ad8141046d003e006815b077e011477b8321099e38540078ef500710056696810519a9003e67d8d571c0e33547778db2801b003402f80f5001e060c620400f81260a9474a400d99f6003402d8c411c0e003c70b8e0703da37a40308e8d046a0e8c1d2844d1c2a34b47088ca7096616640ef8015015a3be401b401589b233ec6ab81e1002a135c119870b03661de42b38602801f31040f68de9025a0e9427c8063194e3a3403a833b074634b46ab8e1100621374119805c801b003419380591a4a33ec096800f0b7e00ec70b80bf09da04243238a250c62385400c8d2d203a362200cc1cd1882322c0168e97051201fa007c2d700d64432006c019001a003c0968cfb188237a41d2804b1d32329c1ce820f1d2a01346e88647008636cc69f8e17051a322c07380a4803304b467d8c411bd20e946538ef71ba200cc00c80750f56355c1d18e110466138c02ec17d00a603542c891611916039c04e80d70a2e1b3c09e8ec8803333ec0258ef70c62))) (q (q (ReplayFast.packedGroup 5 0xe06a805b000a0b540038003001e2b1c01c8033008e0b943738b871c7200f40b48045026e0cc4004804300761024010400f80262b2c019804a8007001400a800100260b5409f800700060034198802b1716090459b800f04362c0a001c05b0002004c16a8007008a000c3ef87a90f7e44a45c58f1b0afe17b401482d11896008c3028b0304ce291a014c00105aa01140038b3705320492011c0010afe3c6c00980271896291c7c1804b0a7a032c2bc8f9f00ca0edc0118225037e0e04014401580020b540038b8500721bc43e880148057016c009805100fa01ba002c0d505aa001c00280390de21f440008b85002b39740cb40058002001c01780d500a60b540bc8013002a01f402d830700a631f403980050069002614d8e79027e04e41988041001218b2007c05b00120cc4015800e80b718c4000401b80360152016c55f003600b202cca8f170a152c016c0270059004616e801080ab0674545402d805a323a000c0070001000e1cf800280a7082c0014051858e000a027c12d0f19013681680028097150c001404789ee000a005c00b0005011609680f0808304b4866403f90ae000a01ed08f000500e67918002806f04b4824403381a2000a017c0b10005009e1e58002804708d41dc401d825a031200cc12d04c1001e16d801080030354096800300322e0c0008b8702ae0a442c881d116650006001867105d2116c0038171040a043c79187af0001006e2a580c68033035400c82d5003604b40018a8d015e007409f80c5079631f200ec00304122a3405782852182051c376875b0d720e6c1098594803708d400c820503d20b540838031191500660018013171201f400c8b8b04da04b400c8b8b0b22013c001812d02ee0f2c00d80c50abe44b4547401b80060f2c87d8acb01b6291c7918543028e1b9c0658079181a45641108c12803304b40018157057616440e08aca802744bc001400780062e140038b8680234204001400789ee000c897902d1e4623dc5c385410a9a1b9c378845b05d21f4c3e886750ce612843314005825a00fc0434003825a0014001802301aa001c0f18011052602f40b5820513ce17cc0098041049202846f94013825a0014008829308ae001c0f180d50cb2000c0118019064e02f40b5820513ce172489480cb0fae1f7416586fb06f2004c8a94019825a006400280110526115c003800301aa1fc43388023006602f40b5820513ce17cc2e48f850fae1f643ed87dd0dd21db435c86fb037a454c4f08137027604cc4df816302ca048c08f85170ada08e430c8986803304b400280110526115c00381e301aa19c432c800300460f7c01980bd02d6) (ReplayFast.packedGroup 2 0x45c38a9100e21dc2002c003027e002413e801d01aa002c024800d009e0a1c5c380051521002e001800901aa007409f827d02e2015c030800b009e0a1c027801d170e009c63e400b8002016c04d85f30b92032c01f800b003e006476886288013007406a855f000e00c4016805900aa0132002c0272259)) (q (ReplayFast.packedGroup 1 0x2400880310016000421387d6800300048948f57013617d40128a7c8017000401c86e70dda1f4c35c91291eae094404d85f5004a2cca004c04f050e) (ReplayFast.packedGroup 0 0x1800501aa0004003803100a600746458217002e00dc00d8c7e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24435 : (runProg 6 (evenMask 217) (s24435,get4 s24435 0) p24435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h38 h44 h64 h76 h79 h80 h92 h94 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24435 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z4890 u120 120),Z1038,Z1038⟩,⟨Z2171,(R Z6794 u24 24),Z2171,Z2171⟩,⟨Z3018,(R (R Z7819 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z163 u12 12),Z4384,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1357 u89 89) u92 92),Z5452,(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,⟨(R u49 Z2492 49),Z7012,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨(R u80 Z390 80),Z4543,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2633,(R (R Z7494 u44 44) u108 108),Z2633,Z2633⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4784,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5746,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2835 u120 120),(R (R (R Z7668 u24 24) u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z5325,Z1133,Z1133⟩,⟨Z2232,(R Z6823 u24 24),Z2232,Z2232⟩,Z3044⟩,⟨⟨(R u65 Z227 65),Z4446,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),(R Z5499 u120 120),(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,⟨(R u113 Z2514 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u14 Z465 14),Z4587,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1761 u102 102),Z5646,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,(R (R Z7539 u44 44) u108 108),Z2670,Z2670⟩,Z3542⟩,⟨⟨Z930,Z4807,Z930,Z930⟩,⟨(R u103 Z2008 103),(R Z5839 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2933 113),(R (R (R Z7698 u44 44) u92 92) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4296,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5368,Z1193,Z1193⟩,⟨(R u109 Z2319 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4486,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1439 u12 12),Z5535,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2549 113),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩,⟨⟨(R u15 Z530 15),Z4683,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R u38 Z2742 38),(R Z7583 u92 92),(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3617⟩,⟨⟨Z980,Z4828,Z980,Z980⟩,⟨(R u38 Z2041 38),(R Z5859 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2970,(R (R Z7741 u44 44) u108 108),Z2970,Z2970⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1251 u120 120),Z5411,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2411 109),(R Z6958 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4515,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5577 u120 120),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3424⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4705,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1850,Z5714,Z1850,Z1850⟩,⟨(R Z2785 u102 102),(R (R Z7640 u24 24) u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3707⟩,⟨⟨Z1009,Z4852,Z1009,Z1009⟩,⟨(R u45 Z2084 45),(R (R (R Z6507 u44 44) u92 92) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,(R (R Z7776 u44 44) u108 108),Z2993,Z2993⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4031,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1050 29),Z4896,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2184 u108 108),Z6801,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,(R (R Z7823 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z176 76),Z4402,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u49 Z2498 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3291⟩,⟨⟨Z395,Z4548,Z395,Z395⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2646,(R (R Z7501 u24 24) u92 92),Z2646,Z2646⟩,Z3500⟩,⟨⟨Z895,Z4792,Z895,Z895⟩,⟨(R u38 Z1931 38),Z5750,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2852,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z2852,Z2852⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u85 85),Z5341,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2238 u108 108),(R Z6833 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3048⟩,⟨⟨(R u14 Z255 14),Z4452,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1415,(R Z5504 u120 120),Z1415,Z1415⟩,⟨(R u113 Z2518 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩,⟨⟨(R Z483 u12 12),(R Z4659 u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1773,Z5651,Z1773,Z1773⟩,⟨(R Z2677 u120 120),(R (R Z7549 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3575⟩,⟨⟨Z936,Z4811,Z936,Z936⟩,⟨(R u103 Z2015 103),Z5846,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2950,(R (R Z7711 u64 64) u92 92),Z2950,Z2950⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u95 95),Z5372,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 Z2358 109),(R Z6882 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3083⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4494,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z5539,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u113 Z2553 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩,⟨⟨(R u76 Z542 76),Z4691,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1828,(R Z5698 u120 120),Z1828,Z1828⟩,⟨Z2749,(R Z7596 u64 64),Z2749,Z2749⟩,Z3633⟩,⟨⟨Z986,Z4835,Z986,Z986⟩,⟨(R u38 Z2045 38),(R Z5865 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2976,(R (R Z7749 u44 44) u108 108),Z2976,Z2976⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4361,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),Z5416,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2435,(R Z6974 u24 24),Z2435,Z2435⟩,Z3196⟩,⟨⟨Z357,Z4528,Z357,Z357⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5581 u120 120),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2591 49),Z7354,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4714 u120 120),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨Z2791,(R Z7644 u24 24),Z2791,Z2791⟩,Z3716⟩,⟨⟨Z1016,Z4857,Z1016,Z1016⟩,⟨(R u109 Z2116 109),(R (R Z6603 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R (R (R Z7781 u44 44) u64 64) u108 108),Z2997,Z2997⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z4900 u120 120),Z1095,Z1095⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,⟨Z3032,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z184 76),Z4413,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨(R u113 Z2506 113),(R Z7052 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3297⟩,⟨⟨(R u80 Z399 80),Z4564,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u38 Z1723 38),(R Z5634 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2650,(R (R Z7511 u24 24) u64 64),Z2650,Z2650⟩,Z3510⟩,⟨⟨Z907,Z4797,Z907,Z907⟩,⟨(R u38 Z1940 38),Z5776,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7678 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,Z5349,Z1164,Z1164⟩,⟨(R u45 Z2302 45),(R Z6847 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3052⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z4456 u120 120),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1422,Z5511,Z1422,Z1422⟩,⟨(R u49 Z2523 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3325⟩,⟨⟨(R u76 Z500 76),Z4666,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u103 Z1796 103),Z5658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R (R Z7567 u24 24) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3589⟩,⟨⟨Z957,Z4816,Z957,Z957⟩,⟨(R u103 Z2022 103),Z5850,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2959,(R (R (R Z7716 u44 44) u92 92) u108 108),Z2959,Z2959⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z1230,Z5380,Z1230,Z1230⟩,⟨(R u45 Z2383 45),(R Z6905 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u15 Z308 15),(R Z4500 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5545,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u113 Z2557 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3392⟩,⟨⟨Z554,(R Z4695 u120 120),Z554,Z554⟩,⟨Z1837,(R Z5702 u120 120),Z1837,Z1837⟩,⟨(R u38 Z2753 38),(R Z7611 u64 64),(R u38 Z2753 38),(R u38 Z2753 38)⟩,Z3649⟩,⟨⟨Z992,Z4839,Z992,Z992⟩,⟨Z2049,(R Z5869 u120 120),Z2049,Z2049⟩,⟨Z2984,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2984,Z2984⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4366,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1309,Z5429,Z1309,Z1309⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z6985 u44 44) u92 92) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3211⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4534,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5594 u120 120),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4720 u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1866 u108 108),Z5737,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2805,(R Z7654 u24 24),Z2805,Z2805⟩,Z3733⟩,⟨⟨Z1022,Z4866,Z1022,Z1022⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨Z3003,(R (R Z7800 u44 44) u108 108),Z3003,Z3003⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5316,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2209,(R Z6819 u24 24),Z2209,Z2209⟩,⟨Z3038,(R Z7841 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z190,Z4427,Z190,Z190⟩,⟨Z1383,(R Z5490 u120 120),Z1383,Z1383⟩,⟨(R u113 Z2510 113),(R Z7110 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3306⟩,⟨⟨(R u1 Z420 1),(R Z4575 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1752,Z5641,Z1752,Z1752⟩,⟨Z2662,(R (R Z7521 u64 64) u92 92),Z2662,Z2662⟩,Z3531⟩,⟨⟨Z922,Z4801,Z922,Z922⟩,⟨(R (R u38 Z1948 38) u46 46),Z5782,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),Z5358,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2313 109),Z6858,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4467,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1431,Z5527,Z1431,Z1431⟩,⟨(R u49 Z2527 49),(R Z7233 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3335⟩,⟨⟨(R u15 Z524 15),(R Z4678 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u103 Z1809 103),Z5662,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2719 113),(R Z7576 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3613⟩,⟨⟨Z962,Z4823,Z962,Z962⟩,⟨(R u103 Z2027 103),Z5855,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2965,(R (R Z7731 u64 64) u92 92),Z2965,Z2965⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4349,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1238,(R Z5404 u120 120),Z1238,Z1238⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6947 u24 24),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z329,Z4510,Z329,Z329⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3399⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4701,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1844 u44 44),Z5710,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7626 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3672⟩,⟨⟨Z999,Z4846,Z999,Z999⟩,⟨(R u103 Z2065 103),(R Z6027 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2988,(R Z7767 u64 64),Z2988,Z2988⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4375,Z141,Z141⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R u80 Z2476 80),Z6996,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3242⟩,⟨⟨(R u80 Z381 80),(R Z4538 u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u94 Z1647 94),Z5601,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u113 Z2615 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3464⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4727,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u103 Z2829 103),(R Z7662 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3741⟩,⟨⟨Z1031,Z4886,Z1031,Z1031⟩,⟨(R (R Z2157 u44 44) u46 46),Z6746,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3009,(R Z7807 u64 64),Z3009,Z3009⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4027,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u92 92),Z4892,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2179,(R Z6795 u92 92),Z2179,Z2179⟩,⟨Z3021,(R (R Z7820 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨Z164,Z4396,Z164,Z164⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨(R u49 Z2493 49),Z7014,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z391,Z4545,Z391,Z391⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2639,Z7495,Z2639,Z2639⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4786,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1917 109),(R Z5747 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2841,(R (R (R Z7669 u24 24) u44 44) u108 108),Z2841,Z2841⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1135 94),Z5335,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2235,(R Z6824 u24 24),Z2235,Z2235⟩,Z3045⟩,⟨⟨(R u65 Z233 65),Z4447,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1410 u89 89) u92 92),Z5500,(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,⟨(R u113 Z2515 113),Z7150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u14 Z476 14),Z4588,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1762,(R Z5647 u120 120),Z1762,Z1762⟩,⟨Z2674,(R (R Z7546 u44 44) u108 108),Z2674,Z2674⟩,Z3559⟩,⟨⟨Z931,Z4808,Z931,Z931⟩,⟨(R u103 Z2009 103),(R Z5843 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4298 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1195 u85 85) u95 95),(R Z5369 u120 120),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u109 Z2322 109),(R Z6873 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z296 u102 102),Z4487,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1474 29),Z5536,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2550 113),Z7249,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩,⟨⟨(R u15 Z531 15),Z4686,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1822,(R Z5689 u120 120),Z1822,Z1822⟩,⟨Z2745,(R (R Z7587 u64 64) u92 92),Z2745,Z2745⟩,Z3618⟩,⟨⟨Z983,Z4831,Z983,Z983⟩,⟨(R u38 Z2042 38),Z5862,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2972,Z7743,Z2972,Z2972⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4356 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1252 u120 120),(R Z5413 u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6959 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4516,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1566 29),Z5578,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R Z7341 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3427⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4707,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1851,Z5715,Z1851,Z1851⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z7641 u24 24) u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3708⟩,⟨⟨(R Z1010 u24 24),Z4853,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u45 Z2095 45),(R (R Z6543 u44 44) u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2994,(R (R Z7778 u44 44) u108 108),Z2994,Z2994⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),Z4897,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2185 u108 108),(R Z6805 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,(R (R Z7824 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z178 76),Z4404,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1369,(R Z5460 u120 120),Z1369,Z1369⟩,⟨(R u49 Z2501 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3293⟩,⟨⟨(R u80 Z396 80),Z4550,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5613 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R (R Z7505 u24 24) u44 44) u108 108),Z2647,Z2647⟩,Z3503⟩,⟨⟨Z898,Z4794,Z898,Z898⟩,⟨(R u38 Z1934 38),Z5752,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2861 u64 64),(R Z7673 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3767⟩⟩,⟨⟨⟨Z35,Z4261,Z35,Z35⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨(R Z2239 u108 108),(R Z6834 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3049⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z4453 u120 120),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1417,Z5506,Z1417,Z1417⟩,⟨(R u113 Z2519 113),(R Z7204 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3320⟩,⟨⟨(R u76 Z488 76),(R Z4660 u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1788 u39 39),Z5652,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,(R (R Z7550 u44 44) u108 108),Z2678,Z2678⟩,Z3581⟩,⟨⟨Z941,Z4812,Z941,Z941⟩,⟨(R u103 Z2016 103),(R Z5847 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2952,(R (R (R Z7712 u44 44) u92 92) u108 108),Z2952,Z2952⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5376,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u109 Z2361 109),(R Z6889 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3089⟩,⟨⟨Z300,Z4495,Z300,Z300⟩,⟨(R u94 (R u93 Z1527 93) 94),Z5540,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 Z2554 113),Z7269,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3384⟩,⟨⟨(R u76 Z546 76),Z4692,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1830,Z5699,Z1830,Z1830⟩,⟨(R u38 Z2750 38),(R (R Z7598 u44 44) u108 108),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3642⟩,⟨⟨Z988,Z4836,Z988,Z988⟩,⟨(R u38 Z2046 38),Z5866,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2978,(R (R Z7750 u44 44) u108 108),Z2978,Z2978⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4362,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),Z5417,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z6975 u24 24) u44 44) u108 108),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,(R u94 Z3197 94)⟩,⟨⟨Z360,Z4529,Z360,Z360⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4716 u120 120),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1860,(R Z5734 u120 120),Z1860,Z1860⟩,⟨Z2794,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2794,Z2794⟩,Z3718⟩,⟨⟨Z1018,Z4858,Z1018,Z1018⟩,⟨(R u109 Z2121 109),(R (R Z6643 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2998,(R (R Z7797 u44 44) u108 108),Z2998,Z2998⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,Z4901,Z1101,Z1101⟩,⟨Z2203,Z6813,Z2203,Z2203⟩,⟨Z3033,(R (R Z7830 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z185 76),Z4415,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1380,(R Z5469 u120 120),Z1380,Z1380⟩,⟨(R u113 Z2507 113),(R Z7067 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3300⟩,⟨⟨Z402,Z4568,Z402,Z402⟩,⟨(R u38 Z1725 38),Z5636,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2651,(R (R (R Z7515 u44 44) u92 92) u108 108),Z2651,Z2651⟩,Z3512⟩,⟨⟨Z908,Z4798,Z908,Z908⟩,⟨(R u38 Z1943 38),Z5777,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7679 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4269,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5350,Z1167,Z1167⟩,⟨(R u45 Z2303 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3054⟩,⟨⟨(R u38 Z263 38),Z4458,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1424,Z5516,Z1424,Z1424⟩,⟨(R u49 Z2524 49),(R (R Z7227 u24 24) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u76 Z501 76),Z4668,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u103 Z1797 103),(R Z5659 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2705,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2705,Z2705⟩,Z3591⟩,⟨⟨Z958,Z4819,Z958,Z958⟩,⟨(R u103 Z2024 103),Z5852,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2961,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2961,Z2961⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4332,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1232,(R Z5399 u120 120),Z1232,Z1232⟩,⟨(R u45 Z2385 45),Z6907,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u15 Z314 15),Z4502,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z5546,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u113 Z2558 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3393⟩,⟨⟨(R Z564 u79 79),(R Z4696 u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1839 u44 44),(R Z5703 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u38 Z2754 38),(R (R Z7612 u44 44) u108 108),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3651⟩,⟨⟨Z993,Z4842,Z993,Z993⟩,⟨Z2050,(R Z5870 u120 120),Z2050,Z2050⟩,⟨Z2985,(R Z7758 u64 64),Z2985,Z2985⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4368,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6987 u92 92),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4535,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5596,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4722,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1868 u108 108),Z5738,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2810 u39 39),(R Z7657 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3735⟩,⟨⟨Z1025,Z4867,Z1025,Z1025⟩,⟨Z2144,Z6729,Z2144,Z2144⟩,⟨Z3005,(R (R Z7801 u44 44) u108 108),Z3005,Z3005⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5317,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z2210 u44 44),(R Z6820 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3041,(R Z7842 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z194,Z4431,Z194,Z194⟩,⟨Z1386,Z5492,Z1386,Z1386⟩,⟨(R u113 Z2511 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3309⟩,⟨⟨(R u65 Z441 65),(R Z4576 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1753,(R Z5643 u120 120),Z1753,Z1753⟩,⟨Z2664,(R (R Z7524 u44 44) u108 108),Z2664,Z2664⟩,Z3533⟩,⟨⟨Z923,Z4802,Z923,Z923⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5784 u120 120),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u49 Z2908 49),(R Z7689 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4276,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),(R Z5359 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2314 109),Z6861,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z276,Z4468,Z276,Z276⟩,⟨(R Z1436 u12 12),(R Z5528 u120 120),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u49 Z2529 49),(R Z7235 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩,⟨⟨(R u15 Z525 15),(R Z4679 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1815,Z5667,Z1815,Z1815⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R Z7577 u24 24) u64 64),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3614⟩,⟨⟨Z967,Z4824,Z967,Z967⟩,⟨(R u103 Z2028 103),Z5856,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2967,(R (R Z7732 u64 64) u92 92),Z2967,Z2967⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1239,Z5407,Z1239,Z1239⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6948 u92 92),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u103 Z330 103),Z4511,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5574,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2578 49),(R Z7320 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4702,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1845,Z5711,Z1845,Z1845⟩,⟨(R Z2782 u120 120),(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3675⟩,⟨⟨Z1003,Z4847,Z1003,Z1003⟩,⟨Z2074,(R Z6459 u24 24),Z2074,Z2074⟩,⟨Z2989,(R Z7768 u64 64),Z2989,Z2989⟩,Z3884⟩⟩,⟨⟨⟨Z154,Z4377,Z154,Z154⟩,⟨(R Z1328 u30 30),(R Z5439 u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u80 Z2477 80),(R Z7000 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3243⟩,⟨⟨(R u80 Z384 80),(R Z4539 u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z5602,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u113 Z2616 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4730,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5743 u120 120),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u103 Z2830 103),(R Z7663 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3756⟩,⟨⟨Z1034,Z4887,Z1034,Z1034⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6747 u64 64),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3011,(R Z7811 u64 64),Z3011,Z3011⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4029,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u92 92),(R Z4894 u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2180,(R (R Z6799 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3023,(R (R Z7821 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R Z165 u12 12),Z4397,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1362,Z5457,Z1362,Z1362⟩,⟨(R u49 Z2496 49),(R Z7015 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R u80 Z393 80),Z4546,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2644,Z7496,Z2644,Z2644⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4787,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1928 38),(R Z5748 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2843,(R (R (R Z7670 u24 24) u44 44) u108 108),Z2843,Z2843⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5338,Z1137,Z1137⟩,⟨(R Z2236 u108 108),(R (R Z6828 u24 24) u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3046⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4448,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1412 u89 89) u95 95),Z5501,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u113 Z2516 113),(R Z7151 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u14 Z477 14),Z4652,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1763 u102 102),(R Z5648 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2675 u120 120),(R (R Z7547 u44 44) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3566⟩,⟨⟨Z932,(R Z4809 u120 120),Z932,Z932⟩,⟨(R u103 Z2010 103),Z5844,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2946,(R Z7707 u92 92),Z2946,Z2946⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1196 u85 85) u95 95),Z5370,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z6877 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3079⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4488,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u29 Z1476 29),Z5537,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2551 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3355⟩,⟨⟨(R Z536 u12 12),Z4688,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1824,(R Z5694 u120 120),Z1824,Z1824⟩,⟨(R u38 Z2746 38),Z7589,(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3619⟩,⟨⟨Z984,Z4833,Z984,Z984⟩,⟨(R u38 Z2043 38),(R Z5863 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2973,(R Z7747 u64 64),Z2973,Z2973⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4358,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1253 u120 120),(R Z5414 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2420 109),Z6963,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z353,Z4526,Z353,Z353⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5579,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2589 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3428⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4708,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1854,Z5716,Z1854,Z1854⟩,⟨Z2787,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2787,Z2787⟩,Z3710⟩,⟨⟨(R Z1011 u24 24),(R Z4855 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6567 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,(R (R Z7779 u44 44) u108 108),Z2995,Z2995⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4033 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),(R Z4898 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2186 u108 108),(R Z6807 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3030,(R (R Z7825 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z181 76),(R Z4405 u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1370,Z5461,Z1370,Z1370⟩,⟨(R u49 Z2502 49),(R Z7026 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3294⟩,⟨⟨(R u80 Z397 80),Z4551,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2648,(R Z7506 u24 24),Z2648,Z2648⟩,Z3505⟩,⟨⟨Z900,(R Z4795 u120 120),Z900,Z900⟩,⟨(R u38 Z1936 38),(R Z5770 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7674 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4262,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z5347,Z1160,Z1160⟩,⟨(R Z2240 u108 108),(R (R Z6838 u64 64) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3050⟩,⟨⟨(R u14 Z258 14),(R Z4454 u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1418,Z5508,Z1418,Z1418⟩,⟨(R u113 Z2521 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3321⟩,⟨⟨(R u76 Z489 76),Z4662,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨(R Z2679 u120 120),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3582⟩,⟨⟨Z953,Z4813,Z953,Z953⟩,⟨(R u103 Z2019 103),(R Z5848 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2953,(R (R (R Z7714 u44 44) u92 92) u108 108),Z2953,Z2953⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4324,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1228,Z5377,Z1228,Z1228⟩,⟨(R (R Z2381 u78 78) u102 102),Z6899,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u15 Z302 15),Z4496,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z5541,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u113 Z2555 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3385⟩,⟨⟨(R u76 Z547 76),(R Z4693 u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨(R u38 Z2751 38),(R (R Z7605 u44 44) u108 108),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3644⟩,⟨⟨Z989,Z4837,Z989,Z989⟩,⟨Z2047,Z5867,Z2047,Z2047⟩,⟨Z2982,(R (R Z7751 u44 44) u108 108),Z2982,Z2982⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4363,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1278,Z5420,Z1278,Z1278⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6977 u24 24),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,(R u94 Z3199 94)⟩,⟨⟨Z366,Z4530,Z366,Z366⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5588,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2603 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4718 u120 120),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1863,Z5735,Z1863,Z1863⟩,⟨Z2796,(R Z7646 u24 24),Z2796,Z2796⟩,Z3719⟩,⟨⟨Z1019,Z4863,Z1019,Z1019⟩,⟨(R u109 Z2122 109),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7798 u44 44) u108 108),Z2999,Z2999⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z4902,Z1105,Z1105⟩,⟨Z2204,(R Z6817 u64 64),Z2204,Z2204⟩,⟨Z3035,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z186,Z4422,Z186,Z186⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R u113 Z2508 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3302⟩,⟨⟨(R u1 Z408 1),Z4572,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1727,Z5638,Z1727,Z1727⟩,⟨Z2652,(R Z7516 u92 92),Z2652,Z2652⟩,Z3524⟩,⟨⟨Z920,Z4799,Z920,Z920⟩,⟨(R (R u38 Z1945 38) u46 46),Z5780,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7681 u24 24) u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4270,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),Z5351,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2304 45),(R Z6855 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3056⟩,⟨⟨(R u14 Z264 14),Z4462,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1426,(R Z5517 u120 120),Z1426,Z1426⟩,⟨(R u49 Z2525 49),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3331⟩,⟨⟨(R Z510 u78 78),Z4671,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1799,Z5660,Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R Z7572 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3595⟩,⟨⟨Z959,Z4821,Z959,Z959⟩,⟨(R u103 Z2025 103),(R Z5853 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2962,(R (R Z7722 u64 64) u92 92),Z2962,Z2962⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4344,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1233,Z5400,Z1233,Z1233⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6910 u44 44) u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u15 Z317 15),Z4506,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z5549,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨Z2574,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2574,Z2574⟩,Z3394⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4699,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1842 u44 44),(R Z5704 u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2769,(R (R Z7613 u44 44) u108 108),Z2769,Z2769⟩,Z3654⟩,⟨⟨Z997,Z4844,Z997,Z997⟩,⟨(R u103 Z2061 103),(R Z5871 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2986,(R Z7762 u64 64),Z2986,Z2986⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z5433,Z1322,Z1322⟩,⟨(R u80 Z2470 80),(R (R Z6991 u64 64) u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4536,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5597,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4724,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1869 u108 108),(R Z5739 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2827 103),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3738⟩,⟨⟨Z1027,Z4884,Z1027,Z1027⟩,⟨Z2146,(R Z6730 u64 64),Z2146,Z2146⟩,⟨Z3006,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3006,Z3006⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5322,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R Z2211 u44 44),(R Z6821 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3042,(R Z7847 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z195 1),Z4432,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),Z5494,(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,⟨(R u113 Z2512 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3311 u120 120)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4583,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1759 u102 102),Z5644,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2668,(R Z7530 u64 64),Z2668,Z2668⟩,Z3536⟩,⟨⟨Z924,Z4803,Z924,Z924⟩,⟨(R u103 Z2004 103),(R Z5785 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2916,(R (R (R Z7690 u44 44) u92 92) u108 108),Z2916,Z2916⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z5363,Z1180,Z1180⟩,⟨(R u109 Z2315 109),(R Z6862 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z285,Z4470,Z285,Z285⟩,⟨(R Z1437 u12 12),Z5530,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2531 49),(R Z7238 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩,⟨⟨Z528,(R Z4680 u120 120),Z528,Z528⟩,⟨Z1818,(R Z5668 u120 120),Z1818,Z1818⟩,⟨Z2734,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2734,Z2734⟩,Z3615⟩,⟨⟨Z968,Z4826,Z968,Z968⟩,⟨(R u103 Z2029 103),(R Z5857 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2968,(R (R Z7734 u44 44) u108 108),Z2968,Z2968⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4351,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1244,(R Z5408 u120 120),Z1244,Z1244⟩,⟨(R u109 Z2409 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u103 Z336 103),Z4513,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1557 29),Z5575,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),(R (R Z7325 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3413⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4703,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7637 u24 24) u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3677⟩,⟨⟨Z1004,Z4848,Z1004,Z1004⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6491 u24 24) u64 64),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2991,(R (R Z7769 u44 44) u108 108),Z2991,Z2991⟩,Z3885⟩⟩,⟨⟨⟨Z160,Z4378,Z160,Z160⟩,⟨(R Z1329 u30 30),Z5443,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u80 Z2481 80),(R (R Z7009 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3245⟩,⟨⟨(R u80 Z387 80),(R Z4540 u120 120),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u80 Z1652 80),Z5603,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2617 113),(R Z7489 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4731,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5744,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2831,(R (R Z7666 u24 24) u64 64),Z2831,Z2831⟩,Z3758⟩,⟨⟨(R Z1036 u92 92),Z4888,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6778 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3015,(R Z7816 u64 64),Z3015,Z3015⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1044 29),Z4895,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2183 u108 108),Z6800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3026,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z175 76),Z4401,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1365,Z5458,Z1365,Z1365⟩,⟨(R u49 Z2497 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u80 Z394 80),Z4547,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5611,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z7500 u64 64),Z2645,Z2645⟩,Z3498⟩,⟨⟨Z894,Z4788,Z894,Z894⟩,⟨(R u38 Z1930 38),(R Z5749 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2846,(R (R (R Z7671 u24 24) u44 44) u108 108),Z2846,Z2846⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1138 94),Z5340,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2237 u108 108),(R (R (R Z6832 u44 44) u92 92) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3047⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨Z1414,Z5502,Z1414,Z1414⟩,⟨(R u113 Z2517 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R u14 Z478 14),Z4656,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1765,(R Z5649 u120 120),Z1765,Z1765⟩,⟨(R Z2676 u120 120),(R (R Z7548 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3572⟩,⟨⟨Z933,Z4810,Z933,Z933⟩,⟨(R u103 Z2011 103),Z5845,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2949,(R Z7709 u92 92),Z2949,Z2949⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4308,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1198 u85 85) u95 95),Z5371,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u109 Z2356 109),(R Z6880 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3080⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4490,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u29 Z1477 29),(R Z5538 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2552 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R u76 Z541 76),Z4690,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨(R u38 Z2748 38),(R (R Z7590 u44 44) u108 108),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3620⟩,⟨⟨Z985,(R Z4834 u120 120),Z985,Z985⟩,⟨(R u38 Z2044 38),(R Z5864 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2975,(R (R Z7748 u44 44) u108 108),Z2975,Z2975⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4360,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5415,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6971 u24 24) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3195⟩,⟨⟨Z354,Z4527,Z354,Z354⟩,⟨(R u29 Z1568 29),Z5580,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4710 u120 120),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1856,Z5732,Z1856,Z1856⟩,⟨Z2789,(R Z7643 u24 24),Z2789,Z2789⟩,Z3715⟩,⟨⟨(R Z1015 u24 24),Z4856,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z6575 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,(R (R Z7780 u44 44) u108 108),Z2996,Z2996⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R Z4899 u120 120),Z1065,Z1065⟩,⟨(R Z2188 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3031,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u76 Z182 76),(R Z4406 u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1374,Z5462,Z1374,Z1374⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3296⟩,⟨⟨Z398,Z4552,Z398,Z398⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨Z2649,(R Z7507 u24 24),Z2649,Z2649⟩,Z3506⟩,⟨⟨Z906,Z4796,Z906,Z906⟩,⟨(R u38 Z1937 38),(R Z5775 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2863 u24 24),(R (R Z7677 u24 24) u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4263,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R Z5348 u120 120),Z1161,Z1161⟩,⟨Z2241,(R (R Z6841 u44 44) u108 108),Z2241,Z2241⟩,Z3051⟩,⟨⟨(R u14 Z261 14),(R Z4455 u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1420,Z5510,Z1420,Z1420⟩,⟨Z2522,Z7210,Z2522,Z2522⟩,Z3323⟩,⟨⟨(R u76 Z499 76),Z4663,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1791 u39 39),Z5657,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2680 u120 120),(R Z7560 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3585⟩,⟨⟨Z954,Z4815,Z954,Z954⟩,⟨(R u103 Z2021 103),(R Z5849 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2958,(R (R (R Z7715 u44 44) u92 92) u108 108),Z2958,Z2958⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,(R Z5378 u120 120),Z1229,Z1229⟩,⟨Z2382,(R Z6900 u64 64),Z2382,Z2382⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u15 Z305 15),(R Z4498 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z5544,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u113 Z2556 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3388⟩,⟨⟨(R u76 Z548 76),(R Z4694 u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨Z2752,Z7607,Z2752,Z2752⟩,Z3647⟩,⟨⟨Z991,Z4838,Z991,Z991⟩,⟨Z2048,Z5868,Z2048,Z2048⟩,⟨Z2983,(R (R Z7752 u44 44) u108 108),Z2983,Z2983⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4364,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6981 u24 24) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4531,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5593,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3456⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4719 u120 120),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1865 u108 108),Z5736,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2802,(R (R (R Z7653 u24 24) u44 44) u108 108),Z2802,Z2802⟩,Z3724⟩,⟨⟨Z1021,Z4865,Z1021,Z1021⟩,⟨Z2133,(R Z6719 u24 24),Z2133,Z2133⟩,⟨Z3002,(R (R Z7799 u44 44) u108 108),Z3002,Z3002⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z4903,Z1114,Z1114⟩,⟨Z2205,(R (R Z6818 u24 24) u92 92),Z2205,Z2205⟩,⟨Z3037,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z187 76),Z4426,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1382,Z5489,Z1382,Z1382⟩,⟨(R u113 Z2509 113),(R Z7094 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3303⟩,⟨⟨(R u1 Z414 1),(R Z4574 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1736,(R Z5639 u120 120),Z1736,Z1736⟩,⟨Z2653,(R Z7517 u92 92),Z2653,Z2653⟩,Z3527⟩,⟨⟨Z921,Z4800,Z921,Z921⟩,⟨(R (R u38 Z1946 38) u46 46),Z5781,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2893,(R (R Z7684 u24 24) u64 64),Z2893,Z2893⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4271,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),Z5352,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6856 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3061⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4464,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1428,Z5526,Z1428,Z1428⟩,⟨(R u49 Z2526 49),(R Z7232 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩,⟨⟨Z512,Z4675,Z512,Z512⟩,⟨(R u103 Z1808 103),Z5661,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2713 113),(R Z7575 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3596⟩,⟨⟨Z960,(R Z4822 u120 120),Z960,Z960⟩,⟨(R u103 Z2026 103),Z5854,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2964,(R (R Z7726 u64 64) u92 92),Z2964,Z2964⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4346,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R u45 Z2394 45),Z6912,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z323 u39 39),Z4508,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1554 29),Z5570,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z7291 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3395⟩,⟨⟨(R u76 Z593 76),Z4700,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1843 u44 44),Z5707,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2778,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2778,Z2778⟩,Z3656⟩,⟨⟨Z998,(R Z4845 u120 120),Z998,Z998⟩,⟨(R u103 Z2063 103),(R (R Z6003 u44 44) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2987,(R Z7765 u64 64),Z2987,Z2987⟩,Z3882⟩⟩,⟨⟨⟨Z139,Z4374,Z139,Z139⟩,⟨Z1323,Z5436,Z1323,Z1323⟩,⟨(R u80 Z2471 80),(R (R Z6994 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3237⟩,⟨⟨Z380,(R Z4537 u120 120),Z380,Z380⟩,⟨(R u94 (R u80 Z1646 80) 94),Z5598,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u113 Z2614 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩,⟨⟨(R u80 Z823 80),Z4726,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1870 u108 108),Z5740,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,(R Z7661 u24 24),Z2828,Z2828⟩,Z3739⟩,⟨⟨Z1028,(R Z4885 u120 120),Z1028,Z1028⟩,⟨Z2156,(R Z6736 u24 24),Z2156,Z2156⟩,⟨Z3008,Z7803,Z3008,Z3008⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5323 u120 120),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2229,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2229,Z2229⟩,⟨Z3043,(R Z7852 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),Z5497,(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,⟨(R u113 Z2513 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3312 u120 120)⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R Z1760 u102 102),Z5645,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2669,(R (R Z7532 u44 44) u108 108),Z2669,Z2669⟩,Z3540⟩,⟨⟨Z927,Z4806,Z927,Z927⟩,⟨(R u103 Z2006 103),Z5788,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2921 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4294,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z5367,Z1181,Z1181⟩,⟨(R u109 Z2318 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4471,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1438 u12 12),Z5532,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2532 49),(R Z7240 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3341⟩,⟨⟨(R u15 Z529 15),Z4682,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1819,Z5669,Z1819,Z1819⟩,⟨(R u38 Z2737 38),(R Z7582 u92 92),(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3616⟩,⟨⟨Z979,Z4827,Z979,Z979⟩,⟨Z2030,(R Z5858 u120 120),Z2030,Z2030⟩,⟨Z2969,(R Z7740 u64 64),Z2969,Z2969⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1249 u120 120),Z5410,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6954,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3158⟩,⟨⟨(R u103 Z342 103),Z4514,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1564 29),Z5576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R (R Z7332 u24 24) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3417⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4704,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1848,(R Z5713 u120 120),Z1848,Z1848⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7638 u24 24) u92 92),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3679⟩,⟨⟨Z1005,Z4849,Z1005,Z1005⟩,⟨Z2083,(R Z6499 u92 92),Z2083,Z2083⟩,⟨Z2992,Z7771,Z2992,Z2992⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4379,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1330 u30 30),Z5449,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2482 u108 108),Z7011,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u80 Z388 80),Z4542,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5604 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z7490 u92 92),Z2628,Z2628⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5745,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2833 103),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3759⟩,⟨⟨(R Z1037 u92 92),Z4889,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2170,Z6793,Z2170,Z2170⟩,⟨Z3016,(R (R Z7818 u44 44) u108 108),Z3016,Z3016⟩,Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24435 ok24435)
