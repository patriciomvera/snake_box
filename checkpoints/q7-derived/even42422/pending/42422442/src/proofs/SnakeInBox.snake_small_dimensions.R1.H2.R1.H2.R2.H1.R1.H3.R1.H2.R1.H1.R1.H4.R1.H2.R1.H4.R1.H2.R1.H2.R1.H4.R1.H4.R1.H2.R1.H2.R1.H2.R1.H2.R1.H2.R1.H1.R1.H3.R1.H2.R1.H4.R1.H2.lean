import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s36418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 117653516156995) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1008901980485681198) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1130533262801600592) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 7379562404179991855128) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1071941932593037320) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1153040260990173192) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 963856087936237596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449541) (lf 891797948303196180) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1008900880973791267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 6198808653873847435288) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 1135006070465986612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 140754334580840) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 711652308504789016) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 828747552983023628) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 17181016076) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312403) (lf 864780749256523806) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 11006148635) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 118759604551736) (lf 7852466233) (lf 7852466233))) (node (node (lf 237595) (lf 107214061273134) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1134999473396219944) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 7674728341350577111096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 711652309108768792) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 1135017065582264392) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 83567984533528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 8264898035527627112476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 1130538755796418572) (lf 13624729743) (lf 13624729743)) (node (lf 16040960209) (lf 134149948997646) (lf 16040960209) (lf 16040960209))) (node (node (lf 47830836371475) (lf 878296496611885096) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974287171734) (lf 7896017198347805163550) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061571270) (lf 14496235547) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131228) (lf 114362497499206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651873420) (lf 1008905283517022260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 1153051260133146692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 7895981166252251250712) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527523827993837576) (lf 738675560167014408) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 1712329) (lf 1130522263255973902) (lf 1712329) (lf 1712329)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 9298122870339612098590) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 747687708499165220) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 129756868477016) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 7084360467899201519662) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 140754334285892) (lf 141302345490649) (lf 141302345490649)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 123158389325900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130538760359821392) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020251149) (lf 9298023787849274884120) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906121) (lf 140747891343368) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 90169349013516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 1008892084880957468) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 9298122869240100470812) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443285653) (lf 1130522263658627092) (lf 16443285653) (lf 16443285653)) (node (lf 7986896983) (lf 17181212708) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715094462613) (lf 1135001672419213347) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 7969822192339821985828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 7084252369413516525592) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 900825483691229248) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 774702703288090648) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 7379409283991684235292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 10537345173) (lf 900827138461597726) (lf 10537345173) (lf 10537345173)) (node (lf 12819308711) (lf 7895981169550786134046) (lf 12819308711) (lf 12819308711)) (node (lf 103367511405016791359471638) (lf 16845684774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693417238545760312) (lf 134152767569976) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269907) (lf 1008901980485607470) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 6641611587432091074604) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1130511270958104632) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 6346436649659320827928) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 1008923970718318668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 114358336749576) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 1008889885857701912) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999913480043151502) (lf 16845488142) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248919785) (lf 1153012773601722382) (lf 17248919785) (lf 17248919785))) (node (node (lf 118207768879251) (lf 864783498371137576) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 864777994974527518) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 16846225512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 130855172161606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399830) (lf 1135006070465912884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 972885282054144068) (lf 15101321375) (lf 15101321375)) (node (lf 3195187) (lf 8560262136579375169606) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 7084333434206809341976) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 1130504670667014152) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739465) (lf 810737553593761820) (lf 1006739465) (lf 1006739465)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 7718232147) (lf 1071941932995690510) (lf 7718232147) (lf 7718232147)) (node (lf 7852679221) (lf 101165136543766) (lf 7852679221) (lf 7852679221))) (node (node (lf 13745439023113) (lf 810742495423397932) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703145) (lf 7084324435803647606824) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 1130511269615927332) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326211) (lf 17181638744) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 8264952088618760306734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 1130522267014070342) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1008923970718318659) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 8265006135112823734324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 1130534362850115672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309476966532) (lf 3506559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1130484879725854732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 108861046964236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29138736029701) (lf 1135014318951071772) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070428668052) (lf 1130534358286712852) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986913385) (lf 118758396592166) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 810743601377476654) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 8265006128515753967656) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130517866820010022) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 2751782949) (lf 8264843990133075312664) (lf 2751782949) (lf 2751782949)) (node (lf 15503777927) (lf 963875879145537600) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 140754334679156) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946263563) (lf 810737553325326360) (lf 1946263563) (lf 1946263563)) (node (lf 7449468967) (lf 9297870667660967264284) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 972862741059141644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958123) (lf 81373390077966) (lf 1958123) (lf 1958123))) (node (node (lf 10537312389) (lf 963877533244899358) (lf 10537312389) (lf 10537312389)) (node (lf 16577405079) (lf 7084333437505344225310) (lf 16577405079) (lf 16577405079)) (node (lf 122610110881991) (lf 13154607172) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 114362363281476) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 864790088998453300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 2072797) (lf 1044936279022436408) (lf 2072797) (lf 2072797)) (node (lf 3326245) (lf 7969930296323065118788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 3825541129) (lf 7379454317788934766616) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745221) (lf 698134917183275016) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 17180983304) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080497671) (lf 1135014318682636312) (lf 2080497671) (lf 2080497671)) (node (lf 385069) (lf 8264916049926136627228) (lf 385069) (lf 385069)) (node (lf 1071978770662473870) (lf 1130494775464869902) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753462198504) (lf 107762072190996) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10268893319) (lf 107213658619944) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 900806791993557022) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 16846274670) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050849) (lf 118761215164496) (lf 17249050849) (lf 17249050849))) (node (node (lf 855771350710796430) (lf 900827140743299136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 8265042159511796252716) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8781623070961850581072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 1044928033423917192) (lf 8264925054926368129048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906183) (lf 1130512367248523272) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282128667113555558440) (lf 7674737322161552801800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435940873) (lf 864776894858919964) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579237) (lf 864776895462899740) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 140754333843470) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 127553416003606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48929945346057) (lf 878307491996762156) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845361676440) (lf 8264916056523206393896) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622395033) (lf 1044925283906158628) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 109956263641155) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 7896071250339426730030) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 1071965573368102982) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 8265042163909842763828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502150) (lf 13086851107) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884133) (lf 8265105198911463276568) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 738675560435449868) (lf 7181279307) (lf 7181279307)) (node (lf 16980484331) (lf 129751768203276) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321931657363) (lf 878297595452440606) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 7895963155152276619294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1130504671606538262) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 17181229094) (lf 7986815033) (lf 7986815033))) (node (node (lf 828746454143238280) (lf 878307492130979886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 8265042157312772997160) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 7969876236634862157862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 6420178589958019465240) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964805) (lf 9298122889031309770816) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 78074452492296) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 5167751181) (lf 5167751181)) (node (lf 96218744414351) (lf 7084306414808068325404) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988999) (lf 1130533258238197772) (lf 14966988999) (lf 14966988999)) (node (lf 1958063) (lf 114358739402766) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 1134993975838007326) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 9297942726354516951070) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 16845946950) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585126035516) (lf 130855037943876) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 103914386137229) (lf 107214463926324) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 7379508371979579588652) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 8560262135479863541828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335525) (lf 6420241640352802766872) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852041) (lf 1130484879457419272) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 9002749773083725561864) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 756694358065217564) (lf 96217938911371) (lf 96217938911371)) (node (lf 368681) (lf 7379481341585722294300) (lf 368681) (lf 368681)) (node (lf 6510223437) (lf 891797947900542990) (lf 6510223437) (lf 6510223437)) (node (lf 140753327947984) (lf 127553281785876) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 118208171532435) (lf 1008898681950502947) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 963857187447865374) (lf 3825541145) (lf 3825541145)) (node (lf 53332287234073) (lf 16846340214) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304157438144) (lf 134154378182736) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8191210140077751713934) (lf 107215269232704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 1135001672419475500) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 1153051261475323992) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (node (lf 3154485291) (lf 810731500911099928) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1044920334828765192) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 7969930263337716285448) (lf 15638012073) (lf 15638012073))) (node (node (lf 663565) (lf 900827138327379996) (lf 663565) (lf 663565)) (node (lf 64325255864341) (lf 900805692481929244) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564352149) (lf 738675560972320788) (lf 14564352149) (lf 14564352149)) (node (lf 139104664461493) (lf 107763145932836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846101) (lf 107213927055404) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 7379481348182792060968) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1071946881670430756) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 1008916274136809539) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 7896107279136445759534) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 140754334302278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 117660831105100) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1135002771931103278) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1071971070926241872) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3473789) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452171) (lf 864774696439644184) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 1130534357481406472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 963856087936163868) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593222676) (lf 1008892084881031196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564237461) (lf 1130512368053829652) (lf 14564237461) (lf 14564237461)) (node (lf 974963) (lf 129753378816036) (lf 974963) (lf 974963))) (node (node (lf 10330573028832560988168) (lf 1008900885470511148) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548467) (lf 7084360464600666636328) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 140748495478820) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 7969741127546529169444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 6346382606463792283672) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 878288798956634136) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 6420178592157042720796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 1130504670935449612) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 1153011673955860492) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 864777994370547742) (lf 12147925139) (lf 12147925139)) (node (lf 12416606375) (lf 7084324430306089467934) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038939215151174) (lf 11007123492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 127555697705016) (lf 7047159865) (lf 7047159865))) (node (node (lf 253979) (lf 963877534318641198) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8265105207707556298792) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1130538757541249062) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8707800052675719594040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7895918115857467949080) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 101164197019656) (lf 7986815079) (lf 7986815079))) (node (node (lf 85771370446980) (lf 107212584878104) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 9297915703657241051164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966907023) (lf 140747891376140) (lf 14966907023) (lf 14966907023)) (node (lf 17248936169) (lf 135249460641806) (lf 17248936169) (lf 17248936169))) (node (node (lf 10256777027746147745798) (lf 783718705078321192) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989973884518550) (lf 8264952079822667284510) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8191327264458147414166) (lf 14496784472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 118760544075846) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 1008905279020490804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 936856485035114564) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 7969930297422576746566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 8264916047727113371672) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 1130493675550572552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 11745222791) (lf 11745222791)) (node (lf 11289920812058490978322) (lf 7084360458003596869660) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843409) (lf 1130531059349127182) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 7674728321559367811092) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 783720904101576748) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 9298167906335885885470) (lf 12953526441) (lf 12953526441)) (node (lf 14564384921) (lf 1130494776941264932) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 130856380121176) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 1008911876090257472) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 7379508373079091216430) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 936857579513495579) (lf 141302345490641) (lf 141302345490641)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 138549404860492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512800755778) (lf 7379562419573154644020) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990851) (lf 140754334384208) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020201997) (lf 900803493458673688) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 140754333794312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478765) (lf 91268860657676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 15944596496403) (lf 1008913529384468508) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691524) (lf 1044920335634071572) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577880279) (lf 101166210285606) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 1135001675037114412) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 7379562412976084877352) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 891803996086911014) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 7379400274593406222360) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 7896107289032050409536) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1130538762373087342) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 711654508132024348) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1130512367516958732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 8707800028486463782924) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 86866519416862) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577454265) (lf 8264916051025648255006) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215052822) (lf 12349300792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 135252279214136) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 1008913530592428078) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1130512370469748792) (lf 1843421) (lf 1843421)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 6420223625954293252120) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 1135024762163740748) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 127552476479496) (lf 7449927751) (lf 7449927751))) (node (node (lf 94568470126724) (lf 1008913529116033048) (lf 94568470126724) (lf 94568470126724)) (node (lf 8781505959233624260750) (lf 7379472334386467536924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 738675560569667598) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906709713) (lf 1153040261392826382) (lf 15906709713) (lf 15906709713))) (node (node (lf 87421443301511) (lf 900812289282998307) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 7896071241543333707806) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 15838961772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 134153707094086) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10551960982613777399822) (lf 1135014320561684532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130522266879852612) (lf 1827031) (lf 1827031)) (node (lf 3277107) (lf 1153040265150922822) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 7379481339386699038744) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 882790748243132424) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 7969876220142187741192) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 878300893853155356) (lf 122893) (lf 122893)) (node (lf 1466515) (lf 8264952078723155656732) (lf 1466515) (lf 1466515)) (node (lf 12470512451469747699730) (lf 1130534357884059662) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566565) (lf 108861718052886) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759301653) (lf 878300894926897196) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 7379472340983537303592) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 891802896575283236) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9297969756748374245422) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345441489) (lf 1130531063107223622) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1335431) (lf 1335431)) (node (lf 56627600613383) (lf 1008923977362178134) (lf 56627600613383) (lf 56627600613383)) (node (lf 11953940561512599404548) (lf 9298023803242437673012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1130537661385048152) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3539327) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238057828838834188) (lf 963853888912982040) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769480) (lf 698140415009931276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590604) (lf 114358605185036) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29139004465157) (lf 774708756708950046) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460757) (lf 7084306415907579953182) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269451923604) (lf 1130537656821645332) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913369) (lf 127554489745446) (lf 7986913369) (lf 7986913369))) (node (node (lf 119307280490633) (lf 878300895061114926) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 9298023796645367906344) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1130522264866586662) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 8560262117887677497380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 9297861658262689251352) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 1008911876090331200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 140754334695542) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 878300893584719896) (lf 42333143932939) (lf 42333143932939)) (node (lf 7449468943) (lf 6346436651858344083484) (lf 7449468943) (lf 7449468943)) (node (lf 14027415751) (lf 1044920335097200652) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 90169483231246) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147990677) (lf 1008893184392585246) (lf 12147990677) (lf 12147990677)) (node (lf 16577355943) (lf 783713201681711134) (lf 16577355943) (lf 16577355943)) (node (lf 135804653084887) (lf 16845930564) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436585663037532) (lf 118760409858116) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164998020038606868) (lf 878307492533633076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 1810589) (lf 1130531062167699512) (lf 1810589) (lf 1810589)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 7046897705) (lf 7895963151853741735960) (lf 7046897705) (lf 7046897705)) (node (lf 48933166948361) (lf 1130480481410842632) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 734173611149213724) (lf 3154370575) (lf 3154370575)) (node (lf 385065) (lf 9297933718055750565916) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 1130504671069667342) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 108861583835156) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118207768879239) (lf 963862690173468712) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 7896107270340352737310) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401673) (lf 16375832692) (lf 5973401673) (lf 5973401673)) (node (lf 17249050817) (lf 127557308317776) (lf 17249050817) (lf 17249050817))) (node (node (lf 999886538786652302) (lf 105558217064483) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 9298059827641410191404) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1130533261996294212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 1153040265822011472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 9297942723055982067736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 936833943771676680) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 7969885227341442498568) (lf 15638257865) (lf 15638257865))) (node (node (lf 663567) (lf 878307490923020316) (lf 663567) (lf 663567)) (node (lf 64324987412517) (lf 7896071240443822080028) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 135249997512726) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846103) (lf 900814494413422636) (lf 48932092846103) (lf 48932092846103)) (node (lf 516157) (lf 9297933724652820332584) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 1130531060825522212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 17181769832) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608610) (lf 109964249628744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 8265006131814288850990) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 1130534361642156102) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1135030259721961539) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502148) (lf 734172511369134104) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 9298122867041077215256) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 1130493675819008012) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726061) (lf 130851279847436) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 810737553727979550) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8264898036627138740254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 882790749182656534) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 107764488110136) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 900827139535339566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 9298059825442386935848) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 7969930279830390702118) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 6641539518842936737816) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 9298167925027583557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 81372987424776) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 900803493190197272) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 7379454319987958022172) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730823) (lf 1071941932861472780) (lf 16040730823) (lf 16040730823)) (node (lf 16040943791) (lf 118756785979406) (lf 16040943791) (lf 16040943791))) (node (node (lf 17044108140563) (lf 1135014319085289502) (lf 17044108140563) (lf 17044108140563)) (node (lf 1107989974287270054) (lf 7084360459103108497438) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116164807) (lf 13959299099) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088509751603462204) (lf 134153572876356) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 846763051944411276) (lf 963869287243235380) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 810742496027377708) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 1130538758749208632) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 8707836088069808390212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 92919941079177) (lf 6641602569237720039448) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1130485978969063432) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 878294296783290396) (lf 10671480971) (lf 10671480971)) (node (lf 532525) (lf 783712102170083356) (lf 532525) (lf 532525)) (node (lf 6510223433) (lf 1130512367651176462) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 134150351650836) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 1008898681950724136) (lf 14429642899) (lf 14429642899)) (node (lf 11511056563710483300376) (lf 1008893184392658974) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510288921) (lf 2097179) (lf 6510288921) (lf 6510288921)) (node (lf 3162371) (lf 135253889826896) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 963875879145439267) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 1107993270875504708) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 1153052360986968152) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 4899151881) (lf 4899151881)) (node (lf 90068884478223274941366282) (lf 7896017195049270280216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 1130531058946473992) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 8560226073697495678984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 663561) (lf 85767007526940) (lf 663561) (lf 663561)) (node (lf 64324987297813) (lf 7896107269240841109532) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400341) (lf 1130493676355878932) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 108862657576996) (lf 16980549813) (lf 16980549813))) (node (node (lf 48932092846089) (lf 963864889196724268) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 783718699239850024) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1130534359360454692) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 17181818990) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 8265042160611307880494) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130522267685158992) (lf 1892581) (lf 1892581)) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3490121) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 123156241842252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130534362313244752) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016811) (lf 7896071238244798824472) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 1130537656016338952) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 81373255860236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1134992876326453276) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449493) (lf 936833944576983060) (lf 16443449493) (lf 16443449493)) (node (lf 974951) (lf 134151425392676) (lf 974951) (lf 974951))) (node (node (lf 10330573028832560971784) (lf 1008900880973979692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548459) (lf 7379508369780556333096) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 3211543) (lf 8560036937906308562980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 11342766215) (lf 6420169582758764707864) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504384708614) (lf 9298122882434240004148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 878294296514854936) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 6641539521041959993372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 7674674273965792755724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657349) (lf 878307491057238046) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416606359) (lf 7379472335485979164702) (lf 12416606359) (lf 12416606359)) (node (lf 103366625961301253300994070) (lf 16845668388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 129754720993336) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286299) (lf 1008901980485435427) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 9298122875837170237480) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 8781587028970692018232) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 3825541157) (lf 8264852997332330070040) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745223) (lf 9298122893429356281928) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567))) (node (node (lf 94567463469188) (lf 963853888912908312) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 698139315632504846) (lf 16040648847) (lf 16040648847)) (node (lf 16040927441) (lf 17181032462) (lf 16040927441) (lf 16040927441))) (node (node (lf 87421443301523) (lf 810740302842593320) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 9297969747952281223198) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 16846094424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 127556637229126) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 864785691555921964) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130517868833275972) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 8560226107782356140102) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 9297933715856727310360) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 1130494775062216712) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 11745353871) (lf 11745353871)) (node (lf 1482931) (lf 7379508363183486566428) (lf 1482931) (lf 1482931)) (node (lf 15101206729) (lf 1062934733740933134) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 9002893894868871446548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 878297596391964716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 6420241649148895789096) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509769) (lf 1130504672546062372) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 134154915053656) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 810743595539005486) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130517868967493702) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 138546787221571) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 864790089602433076) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 3408255) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234853) (lf 7896107267041817853976) (lf 7315234853) (lf 7315234853)) (node (lf 7969930299079227113608) (lf 698136016963354636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792429645) (lf 101164465455116) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 6346436652957855711262) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679371776148) (lf 1130531059751780372) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577781975) (lf 107763280150566) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507017) (lf 1135001672419401772) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 864783492532666408) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 702645109854011416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 8265042170506912530496) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 140754334629998) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 783709901133471768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468879) (lf 7895918118056491204636) (lf 3154468879) (lf 3154468879)) (node (lf 100344237589254090412032012) (lf 936833944040112140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 1153035863212032012) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957909) (lf 107212987531294) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 9297933719155262193694) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038389123694614) (lf 16845832248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 17181376568) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 8560181070686570725444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 6641584554839210524696) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1135030259721961548) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 134149546344456) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 1134996726496591896) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 774704902915325980) (lf 3154485289) (lf 3154485289)) (node (lf 1071978771065159822) (lf 1130493675953225742) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248919761) (lf 90169885884436) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671562903) (lf 900827139132686376) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 8265006123018195828766) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 16846258284) (lf 1777753) (lf 1777753)) (node (lf 210014640521278) (lf 135253218738246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86441664369572064459407374) (lf 900825489529700416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 900814488574951468) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1044942876092203076) (lf 14967038111) (lf 14967038111)) (node (lf 3326259) (lf 8560262142076933308496) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 783709903146827800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013063) (lf 1130511267736879112) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 8560172030501967134728) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435940877) (lf 864776894657355804) (lf 5435940877) (lf 5435940877)) (node (lf 1990835) (lf 9297969746852769595420) (lf 1990835) (lf 1990835)) (node (lf 1761491) (lf 1130537656418992142) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 114359276273686) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945346069) (lf 864785697394393132) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973658265) (lf 774711499985092648) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272217) (lf 1130512369127571492) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 130857453863016) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 1062958374113345606) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 1135024764781297750) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490495621) (lf 900818886621462580) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 1130538760896692312) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 98966985793588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125925) (lf 1008889885857775640) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 10403020812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590572) (lf 118756651761676) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83417800140907063963435012) (lf 774706001822973982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 7379454321087469649950) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854576788) (lf 1130538756333289492) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913337) (lf 134151559610406) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 864786790262095907) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 900812289551695912) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 1153040262869221412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 6198817661073102192664) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1135012667535753280) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 864780748853870616) (lf 3020136461) (lf 3020136461)) (node (lf 61026049810447) (lf 6420223628153316507676) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040730827) (lf 1130531059214909452) (lf 16040730827) (lf 16040730827)) (node (lf 1958119) (lf 91268994875406) (lf 1958119) (lf 1958119))) (node (node (lf 12147925125) (lf 1008913529518686238) (lf 12147925125) (lf 12147925125)) (node (lf 16577454247) (lf 7895990176750040891422) (lf 16577454247) (lf 16577454247)) (node (lf 135804250415303) (lf 13288128539) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037500) (lf 127556503011396) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478164998020038606860) (lf 900827139937992756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 9297942734051098345516) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1130533261190987832) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 8707800059272789360708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 7046766601) (lf 8264898033328603856920) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 698136016694919176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 7969732104954111623176) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 532527) (lf 6641611578635998052380) (lf 532527) (lf 532527)) (node (lf 53331750395977) (lf 882790748645785614) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198480) (lf 114359142055956) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14429659287) (lf 963862685005930536) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 8265042151815214858270) (lf 4362543145) (lf 4362543145)) (node (lf 5973401625) (lf 16846323828) (lf 5973401625) (lf 5973401625)) (node (lf 141304224555201) (lf 129756331606096) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552459926) (lf 105564055633984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 963864884029259820) (lf 516143) (lf 516143)) (node (lf 12986944728738600517712) (lf 1071964473856475204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277113) (lf 1153055658985029712) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 7084360455804573614104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1130517864806744072) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 8560181037701221892104) (lf 15638257833) (lf 15638257833))) (node (node (lf 106505) (lf 900809546141335580) (lf 106505) (lf 106505)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 9932333076) (lf 14564352197) (lf 14564352197)) (node (lf 139104664576181) (lf 91270471270436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 6641611585233067819048) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1062939682415673380) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 135255768875116) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 963880277192015939) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 9298023799943902789678) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564909264) (lf 1130537660177088582) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1135030264486920288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504451858498) (lf 963869282075770932) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 702645109250031640) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 9298167903037351002136) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 747682759690207244) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 134149814779916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876947) (lf 810734798842003486) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 9297915704756752678942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 1130517865746268182) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 108863999754296) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 95662612267043) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 963862685006004264) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 8560262118987189125158) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 7084261376612771282968) (lf 7046766631) (lf 7046766631)) (node (lf 40136939708425) (lf 963880277192048712) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1153002877594271752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 900827138058944536) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458746023) (lf 756690504405811228) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027382927) (lf 1130534357749841932) (lf 14027382927) (lf 14027382927)) (node (lf 16040960233) (lf 127552879132686) (lf 16040960233) (lf 16040960233))) (node (node (lf 47830836387863) (lf 774711497837576227) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287270038) (lf 7379508364282998194206) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 13959913552) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 135253084520516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402149) (lf 7084324427007554584600) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 10402988040) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 7231871349203642138632) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 532521) (lf 7895990175650529263644) (lf 532521) (lf 532521)) (node (lf 1513262256791060552) (lf 936833944174329870) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986913395) (lf 135249863294996) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 1134993975838081054) (lf 12953526453) (lf 12953526453)) (node (lf 5973286937) (lf 2097307) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 17181573200) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 9298122878036193493036) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 1130538759554515012) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 11745468587) (lf 8264952076524132401176) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1062934733338279944) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080049508360) (lf 85767007789084) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93089501971846011145191444) (lf 8265042150715703230492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443482329) (lf 1130504671472320532) (lf 16443482329) (lf 16443482329)) (node (lf 16443547829) (lf 114360215797796) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 963864884029186092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417819) (lf 7895990182247599030312) (lf 417819) (lf 417819)) (node (lf 12765570287955020955674) (lf 1098968479434702884) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 1135017065582231619) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 9298059828740921819182) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130531063778312272) (lf 1990885) (lf 1990885)) (lf 3293511))))) (node (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 123151745384515) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9298122879135705120814) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1130537660848177232) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130538755527983112) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482261) (lf 1130517865612050452) (lf 16443482261) (lf 16443482261)) (node (lf 974935) (lf 135250937036836) (lf 974935) (lf 974935))) (node (node (lf 84122774184073) (lf 1008913530458210348) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 7896017203845363302440) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 9002758795676143108132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 6641530511643681980440) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 9298167918430513791028) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1130511268005314572) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 9002893890470824935436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 900806791725080606) (lf 99516339658901) (lf 99516339658901)) (node (lf 16577405107) (lf 774706002426953758) (lf 16577405107) (lf 16577405107)) (node (lf 103367511432038939215151126) (lf 11141341222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 130854232637496) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 9298167911833444024360) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 882806692436803640) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1153035866164822072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 9297870665461944008728) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 9298167929425630068808) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 94568470126730) (lf 963877532842246168) (lf 94568470126730) (lf 94568470126730)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978771065159878) (lf 10403037198) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17248936145) (lf 7674593210272011567118) (lf 17248936145) (lf 17248936145))) (node (node (lf 10268893331) (lf 878300894658461736) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542185) (lf 7379562407478526738462) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 15570526312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513899808129212) (lf 129755660517446) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551816850382935736334) (lf 1135006073083625524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 972885277557686299) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 1153035867104346182) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 6641611576436974796824) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 828747552714588168) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 810733698323603484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 810733699934355484) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1130533258372415502) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1153055654958497812) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 6641602578033813061672) (lf 12416524441) (lf 12416524441)) (node (lf 123709622509721) (lf 882795697320525860) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 135254426697816) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1135012667535654947) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 7896017207143898185774) (lf 4362592313) (lf 4362592313)) (node (lf 141302345474265) (lf 972886381565771846) (lf 141302345474265) (lf 141302345474265)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 138551552344140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7896071253637961613364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 1130533263338471512) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234829) (lf 8265042148516679974936) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 698139315498287116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792429613) (lf 107761535320076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004497941) (lf 1134992876326379548) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 6420223629252828135454) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854691476) (lf 1130533258775068692) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805928259798) (lf 114360350015526) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007063) (lf 1135014320024813612) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 7896071247040891846696) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 936839992360697894) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 7969876235535350530084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 7895909108658213191704) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 9298059838636526469184) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1130538762775740532) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 783709902542848024) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 8264852999531353325596) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 1130517865075179532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 1153051256375050252) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577405095) (lf 6641611579735509680158) (lf 16577405095) (lf 16577405095)) (node (lf 119311441748167) (lf 13153894427) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 864790095440904244) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 783720898263105580) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130522266074546232) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 1153030369411907652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 7084306412609045069848) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9298167937122211463254) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 135249057988616) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497675) (lf 1134990677303123992) (lf 2080497675) (lf 2080497675)) (node (lf 4362461229) (lf 7895981168451274506268) (lf 4362461229) (lf 4362461229)) (node (lf 1071978771065127054) (lf 747682759824424974) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17248886993) (lf 101165002326036) (lf 17248886993) (lf 17248886993))) (node (node (lf 118208171548823) (lf 92369916100648) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 9298023791147809767454) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 15973179502) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 17181491270) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 122608365592719) (lf 900825483422752832) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 1130531062973005892) (lf 1826975) (lf 1826975)) (node (lf 3375413) (lf 8707836094666878156880) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 7895990173451506008088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614601) (lf 891797947497889800) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 1153029265873731592) (lf 7047028777) (lf 7047028777))) (node (node (lf 122889) (lf 864780749122306076) (lf 122889) (lf 122889)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1130538755930636302) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 118757322850326) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301641) (lf 864785690951942188) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 7895981175048344272936) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 972867689868099620) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 134155988795496) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 109962102145096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 864786791067549742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714764496) (lf 1130533262130511942) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253730) (lf 1135024762163740739) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 125907571875973) (lf 7896107282434980642868) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 1062977065811017832) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 109964249595939) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 1134990677303197720) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 16845471756) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 127552744914956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182836929063844724740) (lf 878296495940796446) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 756691603917439006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 16845553686) (lf 1761367) (lf 1761367)) (node (lf 7986815065) (lf 135251071254566) (lf 7986815065) (lf 7986815065))) (node (node (lf 119309428007049) (lf 864786796906020910) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 7896107275837910876200) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 6346391613663047041048) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1152998479547695112) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 864774695835664408) (lf 5167620109) (lf 5167620109)) (node (lf 61026049777679) (lf 6641584557038233780252) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415695) (lf 1062934733606715404) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 101164599672846) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 1134996726899245086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577257623) (lf 8264925058224903012382) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 13288824902) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585662906428) (lf 129755526299716) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 85837127663780156267462668) (lf 98961147322420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 7084360466799689891884) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1153035866970128452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 9297915701458217795608) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 1130481580922486792) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362444841) (lf 7084333436405832597532) (lf 4362444841) (lf 4362444841)) (node (lf 5436448841) (lf 1130511268139532302) (lf 5436448841) (lf 5436448841)) (node (lf 140753462165712) (lf 118757188632596) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10671546515) (lf 963877533915988008) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 9298059819944828796958) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 16510050422) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 130855843250256) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459918) (lf 105558217089088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 1008900880974053420) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 1130534361507938372) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 1153049062452035672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044936279962452104) (lf 7379508360984463310872) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013061) (lf 1130522262853320712) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241449) (lf 1153030365385375752) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435924489) (lf 900805692213452828) (lf 5435924489) (lf 5435924489)) (node (lf 64325255864357) (lf 9298023790048298139676) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449555) (lf 16845537300) (lf 16443449555) (lf 16443449555)) (node (lf 16980549861) (lf 101166076067876) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945329673) (lf 94568939356204) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 7084333443002902364200) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1130533259848810532) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 17181802604) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 900815588086579246) (lf 1597507) (lf 1597507)) (node (lf 1153045214430691536) (lf 1130538759688732742) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 5829873772398985314328) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 1008905279020564532) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 1130538761970434152) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 878287699444989976) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 6198817663272125448220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 1130494775330652172) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 135249326424076) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516339626131) (lf 878300893987373086) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 1130537656955863062) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 114361557975096) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 95668450983982) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 1008898681950797864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 1153040263003439142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 7379409281792660979736) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 1008916274136842312) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 83567984271384) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 7895963154052764991516) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 1130537656284774412) (lf 16040730767) (lf 16040730767)) (node (lf 17248936173) (lf 130851414065166) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830433718279) (lf 774711505823563816) (lf 47830433718279) (lf 47830433718279)) (node (lf 1107986675349635222) (lf 810734799445983262) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804116066455) (lf 16846028880) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527037) (lf 17181474884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873428) (lf 963877534721294388) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 1153040265016705092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 774702703892070424) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 16845438984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 7969741112153366380552) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 878296495806578716) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474180087848) (lf 8264925057125391384604) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101206729) (lf 1130517865209397262) (lf 15101206729) (lf 15101206729)) (node (lf 7852679251) (lf 9002749779680795328532) (lf 7852679251) (lf 7852679251))) (node (node (lf 118208171532423) (lf 1134999476013858856) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622761) (lf 8265105202209998159902) (lf 12416622761) (lf 12416622761)) (node (lf 15101272279) (lf 2097403) (lf 15101272279) (lf 15101272279)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 963877535526600768) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 9298167914032467279916) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 140750642962500) (lf 123710025179345) (lf 123710025179345)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234443) (lf 9297969744653746339864) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1130533257969762312) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 8560262102494514708488) (lf 7449960491) (lf 7449960491))) (node (node (lf 1543675923) (lf 107212853313564) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9298059818845317169180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 1130511268542185492) (lf 14832836757) (lf 14832836757)) (node (lf 1135041812513980596) (lf 118758262374436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573011789929414664) (lf 963877534184423468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11584834534455200006170) (lf 8264925063722461151272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827037) (lf 1130537657895387172) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 17181884534) (lf 3457297) (lf 3457297))) (node (node (lf 99517145063557) (lf 1135017070347386952) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 963865983540887598) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1062963871671484496) (lf 1876163) (lf 1876163)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p36418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c895512da25a1ef23f6c5910b1615023e2c7ed10f2017c89d47b38f8a1eca89ec65b04c6120489e514b806603fc20881430fd61e0e43b8782a26710040218418a25744ac8929132a25f44bc04051498cfa1a5a0eac1d521c1451e07f8142a2231964201847122210c96192839ea24b44943fe51458c961aba8a1c64b084145060aa819c866b014c210433386660cd41cf513f8cb211a489ec62d0cf544ee3fc90bc8ca3077c0288650a2730ac4357513587f244d289bc7910f3942ce85987eca26b00a4208513383be1946328821aa263077c329821aa25f1df4896c7dd0ffe42f2895c3fb0c9e1464211512989da152a893d0550ff115262a487bca24b20c43dd5123a13a2132890c2b10431447e1fc8623082115263ee87ff0841151e2a385890a9144762b19072a237193c2908422a2332144040877b90621dea88bc18d00c6025a1a0c66300ce10ca19fc33f07160d0288ac03721b9444e315867aa1170774845510d83be4432888c5370865443e0028164a21b191c02d821a8f0f218c3c3432184d6122404c413583fe04d418ec32107060c72885c1a30b760f5c3a68ff1039144262e584270a81441e2d585c50bdd44160a785cd0a89440e09485b30a1d440627190ff8b8e17ca87ec3a907460e945e050fb806e024400780c4a1f30d1c87950f79c76393417d8e3ea1eb07940208206a1e70d641aa8a74a1e3041409b50ef8b5615ac2f747c390d21f0a876c4cf098e02ac07350eb8c76083a0dec5b3037943a637086fe86571b8431b86fe81b7036c010432786560c9c1cf50e78b5617ba872c3df0671214e0828164838306940e0475d8fba214a148c75d109907d60ee802d052207d20e0c5b30381438e099831aa1c3028c07350df8b96166a86ec0a30189436e3958758a1b30484869505b87b6416a86bc57f0b06131a2fbc5ab211907562e781d48beb17dc2bf85f4a1ab16cc2848fe2a1a716cc7f150d185420aa413f80c283af0f8c0eb50cf8e1e0cdc2a150cd8662150a865c1a5038143262e485eea18f028c06150c58356069406150c383d209fc01050c187b60faa3fbc7770ebb1d743fb8420a17f004c30850bd8ca610861fd8420a1770fec02f8422a1730b941cf50b783ce198430850b584be1984032822c8f531ea4859c8790ef11f1e43587c6a16319c410c90afa00221323e2c8770f8942b63888d54a157381c854c7111c11429e22d844118e1429613e82c09a2736e417a8d1290bb0ee442e50a380c2132243ec6110e5a1b8c2cd476d90fa1db441a85d6a1430e9c1f4487191021c943b7c76f10e1103e1fc840e9d0f00b401a8e86883b0fec20e509f8f4e427643b87f6a137092411e8ef4a13307740fa509780c6024a27bc4f70b35425603080670991424e187850ca123355c6a187171a8d423e1fc8619089a103a846c5c70bdd422e17a861b006207da054c27d0152039a844d08901f203ac75c50899d0603cc74940cb8df61d12063c0c7000e032a802c3e12009421e37b86f30c214216383874aa1070ecc3488738a10320ec41e87e4a0ff069c0ea47618a4e0fd6826879e87e7079401d8639061a0994106409b87ea0e041f940998136001404c475f80061d843af507d814e031283dc5d920f31d3c83bc88910651e2e439878aa0eb186c0fa507389da1512838c2ed073d41be172833a8fab218c3ea506d88020794024802090bb09f414f453d90ee217225cc4b3097214f42cd4ce999d633a42cd506b8f62213a827c63b009210623f9c8310fe51ec643c87a88ed71dac3d840ad835602b23cdd04f0f3541a60fd8020a0cf12f425d82c68ee71e942ec8773107d417e82f879aa0cb1aa416347978b5e1e5a831c0e5058d41861e281bea0bf222c419505d82620484010505b84fa0b1a0dfc5b3037d075e2e781a701ca075a82cc3bb07e1415e1de83f0a097069482547f1822e1fc43c0c8630f01216643588588e8f1cac3a3505590f21fb240cc88b1031414e3c888348f8321fc3e050519fee20d2827c88b10f5208641e8820a09b1dbc40e5043834a410a825c3bb038141263f988310f5d411e1dc9026a08716d482150458fda21e4427504387920702820c3d107aa2fb281fc6ed075e1cda81ec27d058540ee81d871d0e3e3c8281dcf230e423d7a7b7cf291eca1c8c7b750398ee2221281bc0af0d0e409a81ac88910f540ce44690319fee4092817c3b907d540961d69024a05b0dac7f5502b86860e4c165502983d207ac1cf502784fa0a92812c5a90dda1cda811d00f07d140863f0879190fe1e4280fc1f9203b0efc14f501b87520e945e947d190fe1f4280cc405080e166a80bc2e5202540561d483a715fd404e13e83bf073d40460d085a90365403e7fb87e0a01b0d5c1a58a76a0170f040938fe28eeb1dd440c8526a01316a439b5007825a067a802c1a7029a0752801c7a7200321dc3d947e78ee61f9a420c75d108217e27ffc367010605440ce4ffd820a00827fdc1a703ad3fe6276850e9fef21fc43e4ff58fbe3fce445879a9fe322443d1c83d0f45222644588889fdf0fac1c1833a9fdb0da47f5c3b707d53fa61df82a09fcf222444587de8f2f0f140e047718ee21e5a7f2c3c90b6a06fe0d28129037d3f8e0d281be9fc306842d183a703653f7e0d185bd079e07222eec08f033d176e2ee85750bb53f7634283990b35) (ReplayFast.packedGroup 6 0xf647f64fdd80c23f72907c02d05164262906c03305ea07da905c489007609a488b52098c720832903c2e507be0cf2902c3bf204d480e31784750cb219ea900c12d1ff105260a48106a3ff018c0c58096a3fb09a401d806523c547ee317820aa3f30f6c7f647c58c4600cc3e251f78f62213c33850df89da437a8fac0350c4e104417a87f50ed607da8f9c0350c4e446a8f8c28b23c947be8d587a6a3db092422891e4852f0a5c10351eb89de041a8f4c7ad0f02045a8f3c03b054547963139099209210428f1c65b0c5e4786116820d057a082a8efc63b0419477631d820aa3b7018c0c58090a3b3446c3fc51d780ce11d404a47c58f8a10428eac5cf20fd474e1a2833ea297452c85851d1806a186c338884f0f6242648e7c2872229473601a8410a15f191c85751cb8c8e090c10c51c980a2090c8b451c78ca6017c158888a90f30afc43c5075a31a41d28aec4ff22b947161b283ea8e7f1b8439f86fea3870f641f651c18bae1f6c41a51bf85ca0c5a8dec665045946ee1428610a3730b1c1c982830042041c2c4c5890b2213328dbc2b30d5d46d6142827d0d4d46ce1ee83f0a11f128c84751b18f223f82187c30f0a1546be1ed83eea15f42bc86751ad909a46ae84e90bca0eb00bc83a51a9a08a102a8d3c2af0431469635c84caa347195c33d51a187763f8a8cfc3dd03a14676019911ea337029c0614f8b84c6019404a4f818cae454243fc87f1f1608f47c04ef99df610dc77c5127a24e108a8ccc4190c6e143a3afc09f0ebd465e2fd8418a32b019c4305193807a43e28c8cd6b1ada166a815c3df2055463e2e781d2a31b411485850afa15e42c28bfd0b10c3200cc8a5c84f2237415420850f98c5a1062546c54f0ab62a32867c057055e191c10c50b18c3219c2842d125226141d6252908ea07701647c6488b911642f27eec18d01253e4631984189f1f16242c884c89f1b42f432982af11153e163ab809a9edf17247fd488b8ffe1ef410c487f84a608e47c248798cc208b243bc8771f2210dc7c74877889610fc7c6487380661042435c781000521a62e78ffa90c7199c21948618cb210ca425c16d2295212633290ce908f015c43048458c8e42c241ec61522f120ee3978fdc906340ec7b7482f87f6446a416c3e521f120ae0ee907481971cac06548278b7e42120d9c1a10365071e0d181c68397068c0e541f383ba07ca0f8c1dd03e107de0ee81f6836b06840da41b7834206da0d7c1a1035d06c60d081b088170fe4205440d87f21032209c3f9082507360d181cc8393068c0e4421d83be087210ac1df0429108e1fd84228433077c10c421783be085a212c3fb08491fa6228917e8f4b1fa43d247998fd21e62403c83d100d201641e883a8fbb20f4402478d907a1e323dfc7dd0f7d1da63ee87688efb1f743be476790621d9a3fec8310ff9203e434880e900721a4401477f90d21dfa400c87310011f4e43987d28fb721fc3ed47c990fe1f22406c87f1019202644588088f9b218c3e6476590c61d9224dc86b093509ee435827a902321ac40842e390f20b8a3ecc8770fb11f2e43b87ca8eb721dc3ad45f9909617e2412c8490bf1205e42385f8902b21142fc457d905e15f2409c82b0af92026412857c900f20b42be47db904e15f2275c81709d51f6640984ea8f9b2054275449b9012126a3e5c80709350dfe3ed837e8f931f641bf42e38f920b8a3dfc7cd05c51d963e582e284f71efc13d40038eca000a3b1c76300051d6e3ad80028ecf1d9c00147698ed2000a0dec1a50379450e02c9142a19316bc86451078abe441a190c197064144c602f91308683100c1a050eb83ca43aa0fac62103e942f602f90bc9d0f00c4743508b849a422a8c5c3db205d1e5e0d28796820f06a408346e58e5a1b92116c1e7045906ee0d281ba838706940e1420f83ca083a106c1e5041908260f282088417079410546858e5e1a123a2c72b0e891d0e39587428e831cac3a04433880610ca103c1e5040d074e0d381d283b3069c0ec41d1834e07423a4c72b0e9140261da90088833100420c485f8cc6217a827c401209d46261c9838d0675461e01086050459461627685408553051401042a385460e1415451838d721b4a8c0c6b90dad45fe0199164a2fb04dc00b80c0a16308f4858517b88e6100c29a8340a16b15fc2c184c8a02f18cc89942bd87be405a15dc1e7216a0aec15e91768f7b1f743de517984a619c28bbc323073d45d632e870ea163077c15890b0a2e742bc3385171807a11fc88b45498c8a152283dc5bb20f545be2c8854aa2db077c15b821888230fe4208421b83be086a8b5c645084145a601281770101459e06e8020a243077c890516587f2186420848298a4620762be881d10e620a28b1c0a70b35458630c86410ce11d763ae877ca2ab06448aa515f8f7a17e43ee884aa22301c4888515d89f2166a261c4c30b35217e20180710a7e10ca421c6af0bf2217c43c884290c30abc32981df10ae218443587b70439215e33e86ae899f21e442b44cb8996162c267515b90d621828acc28f0c3e12a48a451538ca6017c0ef82b122a5455e0c991558072025a8a9c67d0432219e35787bd0fba219a3ebc88b0fae0dfa8a8c6e10e1d453e3be87dd0ffe107e1fd841ea29b064c89dc039012544b602f912d226114560c380968a2314442c08514a257)) (q (ReplayFast.packedGroup 6 0x826b0cd61094e128c6524d61995a12a46e14ce599ca092411e8d6099cb35c41188d9498fb0e1c1cc82a5035206ac63e8021196e07946ba828b034a237405b897698fb0e1c1cc82a51bbe366465b8401080637446f6802f0ca6017c63e8d750516189c1188979213212943d38dff2002469c25f8ce498fb17fc10593571c2e09a463e5357845e36642018ded00be194c2008dd108764d5c3fe8420a6af017c32981ab034e1eec867821919ca0aac0734ddf835206ac0f380210bfe377c65b93571aea082c9adc25b18fb03d463e5357834a4d4e14593529bbf10042019351051a18844bc8ddf194a32a401a93571966191421d9359849247de8fb882aa6af100414689791bbe329425186c51959377e20084a9094e377c6e1535581ea31aa6efc4010d8e377a9a8c5ff080610040d29351051e4d4e4bc80b711bd4d466528ca91932187c105822f04b609746288cb300521154322914a866b0e1c1cc82a5196e19ac0d481ab19761b4c9a481e7066a008411782490bfe082c64c5349997632dc30a838707320a940d4838f0356327416182b112ca0a3464c81e520da008465284031952017c21d884492cb06a40d5896512c6008219ac6410c2a06a40d581e7004210042018ca5195210ec338884d213a0cd49a4934f851a326219ac1e7035206ac19a822f04aa314401d80210bfe082a19ac1ab035241b4652864103ce4d3401084030bfe32a4105843b04b60cd4628534d835606a48368ca5007601146288c8f08aa45fa9a5c4bd19514d262018ca9087613844ba40cb8b620f0c065523b8cce01cc91d5347861a08229a2c0bb03694d0e10f836704e94696270842701ca46929a0c1e903ce0b02055c5b30156028c2cd838921954cfe2d1927482bf410c01f930682b305640af8020a67b16ec0d085a30fb54cee27685610a194ce614182c6a66f1a7c34c86108df31bd437c8610a66b0f842e6816120fd4cce1f0814d03a14cc62e6814f20fd4cbe2d1931aa65b168c98d90530bad4cae2d1931b2653414c2ec53278b22162c2a2532583964c8e82f85d6a643158c988531f91123fcc1eb92ef03961aa406684d0a2df172c8b784d0a63b13b42e584270ac244242a1910b8e0204e4885531b876202d40da4e7b9f6639ec21e8fc4a633087c162530987921d120e6c3d703994b2e2da92caa60f16d498342c98b6a4c22162c2c9071a0b1298bc0af25d304a40de528387824ba2841c59f2506420a98ac21f067d4c4e380833aa62304a4286530f843e46268c482c2a61b1f9c2be530b8b5e402a984c127260f0f247f153058b5a1d4494553038b5a4b12980c75725794b962d692e4a5ff02bc0dd52fd8b4240fa97dc3bd0eaa0fba97cc56d0be14bde1de8746a5eb0eec0df52f38dda1c92978c85f10c60cea977c3d70b861d3a976c3ab03de0d3c18152eb893e02b2974c12703754a460849290a5cf0f6c81652e58eaa1d1a971c3b724d507367f881cca0cb033483252e18c6a082296fc5af22014b762d59100a5b74b3481c81b6a5b316ac93152d78776434a96ac21f05854b4e3a9809aa5a30824967c6390c6a1d22966c6910b4a1cea965c3c90e8d4b262d2908285ff0ddc17f52c786ee0c02962c75122014b0e11490e48d371a8434d8610a54b16fc95252c18e0e4afe1e8874ca57b138c2fa51c587b2471295dc8210a4d4ae61b183eaa54f0f1c95352b783f20c5a95ac70102720cfa959c5af0f2e3f8c01f80bd02320082950c3af25414a9e2d692a6a56318dc20c52af8b8e138c2f752ad91121d3a955c6b905854aa617591eaa54f1d4494252a58e0e1d32951c87b207d4a8618087d311021cda94fc3b50b524a763438738a537049c18d529983f20c6294bc3b924d54a562768542a52710b430852918dce0c6a947c56d0bdd4a360358020a517171c2f852898b5617ca943c5af25014a163518746a507221440285d2a5031d5c880527f8b92401293ec54f0bb549ee1eb874d24f33fc40e5527791121d3293ac10f036549ce7fb903ea4e304cc7f1526fa06a1cda936c807112149ae1ed83f0a4d316bc8d042f385e60a4a931c5c524c5498693084aca4cf16ac2f8526586de026a931c55f0be14986407879490432084448525f8c72082292ec8810ede1ca292dc883101e12ba7f5c3d906ba3faa92cc045040d495e09c87010679495610f82c0a09716bc82552538b5e432a1f7c3d906ca0fba3d0c77f0f41483e313920ea4a318bc927c03b041549368ca847502aa025a8cac47523293ff60348ffca497191c028821aa493191c923c61b0ce1491631d8477226521e60358878a4870104105524185ea07c291fc435082107de3d481f6a447011491151cd8c4e473291ec5cd1ff548ee31d804923c148e60228639062a083291bc61b241d48d61ec902ca46700a404052318c3619048fb920ea45f14dc23388628a6312cc297c5310a5e166a8f4d1e903ed48b62329132a457189c84c828721b948a631684792265489e02491e29027203c40952258c4a483a8f1c25d23c5485631692148987130426151218c9a4482911c2670c5e4886185820ca43f0bd45c2521d85ca0cf23fbc7f70101486e082907e88d319642349112a42f485c04052198c5e19ea238c65908e219ea90bd11b0ef148562348418860f199c1164297860e0a5a909c4410ce1425e0c69096a423) (q (ReplayFast.packedGroup 6 0x11346354c798c32452a637c05f1089319e124923698c3014c211430f8a1a06a40d285870b2a0c3c09b4c558c6611dc20c4acb80a6092c5654c51847e2b2e0bd808090771534286476b8ed617e23c1c7bb0ffa1092234c6390a250cd656580b717990c866a5833508d20c842ca85870d5b00f401c850c86430cd419086ad070e0e641528783107612fc0758c54907703e46394469870e0e64152833506421ab462e8783007a34c401c828f095211a441d80f91a0920ee254848509762f34680843b0d8a342a234c83b090a12ec5e6846912cb34dc21d8d46907703e469e4469807a00e4234865522260694566803900760e1c1ca808904d6297c18b810f17751e0e0118387072a314401e803b007232946ba8c990f0632cc32a84690d8a358441d8489222602241358a5f19420c5c1a88bba9077161c2ca850c8f07187c124882b0f5e1ec43f9884f211e32b425d8ca90876191433846ad81ea3252234c5870b2a144a190c335001600341c38399054a16642c7838f0b0e165441d86ad05861e0c1178321048e09541288965072a165464c8cb3194218bc32d832f08d1259607a832090cb216c3f9840e88d318449a386e486431e0c1178399071e1ab416185870b1e16642ca883b066a002c00683950642259420488650492091463c8c670cb618b419786110dca444c2348479098d25961908c510d5a353c33e82ab18d6456442a853d228a3182190c335007635d401e838707320a941c786ad05861e0c6a781a50b1e16544b28865194a09241228dcd1b4e0cbc19683211bb6346c6e485450a3a2b3c05b8bd492cb0e641c786ad066a00ec6ba85870b3200f401c867d0f060b0c15580230b1e16544b28c9922b2215429e80f90d5e3bf432590672321259611785870b2a09241228965095235846598ca1090e196c88983210a1d259630f867d196e1a5a3c1c6ad066a008c3c1896510ca0a3431090990f4e1eac29e885918de320401e8dd498df2194310828d05560e641c7867d0d5e1a5c3258c61007a35848338dbe98c30e641c78c5118de03e48338c7292cb0e64155838f058e2594630867d191a314407c915918e62154833853d228a31ba646c03b1a453186640803b1af1259630f8023051a42643d387ab0f5e14f442c87f312ca366465d49658c3e102433e86af22b21a5c325934b1ac121964328049007a3182432cc6b0076359a3c1c6ad066a008c4328d750f06188484c87a70a7a0e641c782ab01f603d46568cbb20ce19f4357864b195121961cc838f0d5a0b1c15581a9035641b407d80f5195a32ec4b290670cfa32a432580530d5e10843fe886492cb329421e896492d312f47014965994a32a422784bd19591e0e07a8c988d5b332c62e80f50d591b6e2de93248d5b332c1c38399054a0cd44b28d4f1aea161c2c785990b2a20ec0118c9918a2188412390990f4e40046c386ad193a014489046ad8cfa32643108023048e42643d588590d2e1ec442787a70f060774005800d192632cc32d82610d5a32946b083f912d2210436d86770c2125a63258ca9097a03bc64646ad994232640ee800b001a0e1c1ca80470c5a323c18b861105ea1b6c4b48ba90d5a2102649c6410ce210d422a844908ba32946548cb1008e48bc4318c8f1926145c0278169228d361e1c38399054a06ac0d38ddf16c9332e64a8335007a0e1c1cc82a512ca353c6ba81ab034e361c66581f50f5621648ac80eb01ce3352665c03d0356069c6b384a9175e0acc0738cca9b0f00f46c38d67095236726c3c22f007a09241188d9d095237344cd8d869b3b0b4c5d74d998952104a4b2c9651a9d266e32d822c92cb06ac0d4906d066a00ec1c38399054a19f44cd8d9918a2259464e822d0c7e196c65982552699259611d89649b330a3c9aa84a9175e0b4c5b6499b807606ac0d4906d0046266c9aa84a90c3e456465bc85b18fb1fcc209499b845e19f401d8c5112ca327412e8cb30c824d324b2c2b10c9a0144433c86704310cd61c38399054a06a41c781ab18fa0cd40f281ed20da37fc010840312ca32dc1479351197632946548c9d26920b0c1588cb304d219e4628843d133532de1cc81a5071e32dc711935b0586366415889a1017623924b2cd4b070e0e6415281ab03520cd40f2802103da31f41c793510586259219acc7d070e0e6415281a9071e06ac6ba8dd11b3a0b0c0f3802108023e346b0934f066a32cc3678cc2a69f10042548d309f1b35d40d288df016e32da6cecd7512cb259470b85990352163c0d58d9d03ce008420184d09c2f06ac0d380e69bbf0acc0738c8c9aeb35d49a78cb69aeb0a2c1478d749b3b377c15982af1b39377e2cc858f0b0e16546678ce5856233a263ec38707320a940d4838f0356377c63e8e17058233949ab81e520da37fc010840326ba32746468ca51952015c7c6843b087a32cc1348c50a6bb0a3c9af8964a6af0e3c1c38399054a377c70b82c118fa06a40d5935d051e4d5c4b2802108024d7e6e884a91b0e0abc66a535d993a323464c82af051a25929abc38707320a9463e81a5051e237405b8dd099cb377c117935d1bfe339436293569bff06a40d58dfea6bb08bc64e8231047a32648fd8cb2a6af06a40d5828f1ba23584253906d1b1e08c477e4e178356069c35c80e69bff082c0f285ff004137b61e783e89ba306a40d5897712f2) (ReplayFast.packedGroup 6 0x47de1df820523e309f415046b38d661adc3084cd988763362654c647195102ae0d280aa98a301446284acb888e2b2a8f6c03523d947a63229212a0eb113483a50af889a42ba6d8c0531b6147962769320a3bb0f0494d51cb875a49d28e4c3bf2531469e22e91c8a32700c49205191849248c28b9c03523c92a362ab8a8ca2cb015c8d347d987fe1f623e6c3ff0f9913ae1ff84ea8f7f078c3df476583c61d92171c1e305c509ee0f0827a89370ff424d47cb87fa1f2a82bc3b120ad379e2e18de69a470ed46914ccf80ce333a8a5c3b32599451e2d99270852f010414b50cf847a433a417c05d105d45161ee8f6e90af192c15988569b9b173c6e64cdd8c6a33726cec4031b39449e02491dca2370ef497251118b6a4c22875c26924a14316240919290c701cc43150bf809243aa836c3d71fe62224836509187ba4cc2836c5c31bce072438081390a89415e2d39344a093172497c4f8d8b4e0fa481093449c47168c1d6855b0bae414c99f4e03a196057c0624dff9fc6432c051905c9be304c40e14de787ae1d326efc3b50b521e447fb81b3252240226edc3c3025a1bec18d4dd5843e439267cc5a719f137361f180e503b1370e331853b086536fe2dd85d69b2b0f149594d8f8b72168c2eb4d8b82c2463a3b0c7610391361e1e081be90d7027c015886a9b07170409e81c89afb1d4c82b4d798b921d5c2f94d718bae35ae83b874c9acf0f7c92a4d4b8aee15d41e8870725761d326a3c14d07c20ce26a1c393070607e41504d2785860b1c051928c9a4716a40da4d1b95de02dc6144d058ee6072a67cc0b7036933a62cf85d899bb010414d820e99b300a430c92170c8a00a430c8555224e104266ac0512395333e2378da6853318d414c820a998b11d48c94cb38aba156c2aa8c42892706a40d58492994b00d488d4219a2e60862649c61908a22112635cd311a8610e469b46818c4e1a0215fc093012a065c137404d809a31746ed82be8b33017c2cc4681806a1a024b4c0350c4e4262445c015217d1a06207904921311666329888a809b352c02686cb01f634f22cac6272419013603a8d4b1a16013421a90171a8e112422a8c6b0d0236fa249c1e500820082026cd4701f601342ca8d0b009a03ec24984030b3236740218dc30d0303bc25e8cd48b33342c02680fb092616646a581a90356324c83689691dfa380c6c7861b0d01324e65280ef19a925a6319922c8927342c2498599800a4312249c0fb009a16542cc861901f6013465280ef199e124c340c0511089166607d804d0806342c6ce803f01de166468284bd198916662ca830f01de124c320917e8b2b131425d80ef19b9124e2cc858f0b0e16544b48ce8857f4314685404d9a1601d46a58681009a008c0148027004a0afc26981a50356032414d8d6719f2405c2818492857f352c0d281ab01920a6c77e8d6719f23154693404d834a06ac0618c93008200141878287009a1ec44158d22809b01343fc916b1a6d01360d581a700a601440268d8b19b20afc0734c93834a031a646d05522c91a06685830f034a1a040298645191a4314063802300820a1c6bc882b213e1082646c645061e069464690c5018e008c0218041050e359c30d91f6991b1914029830f05224582340c30f034a37c48628dcd018e008c0208dbf050e35ac8b0906b10550e5611482c0871f1194827430f9a9608bc1878d1b1b0e32cc644832100e608bc1878d1b196632241908d8700d6346c2cc858f09a21a04187822f072a16546c3838f04aa091c6b8863519120c8400a8005216e0834186832f0dc90e3e12a8c8c861f08bc187838f19130104649430f861e35f43648c889afb091c3648d829adf01142884d279ade142438e8d7c9a370c3c62e4cb39a46093c6a34cb182aa066a64ec1870121324e31a829b04150c3e6498d2700ca0c3c1178321196632c2649c30f047234aa187c30f032e324c1979091032e163c0c58595065e15142cc91950d7a346a649c30f0316065c117858f0b2a32746ca862908ea324c8ca4c9d9b2a377c1178c9d1baa025264ec4871939377e030806500ce36542c785991bbd32ce14d8cb29bbf1af4268430f861e376e0028dd5806e0c82187c30f1baa08bc0484dd58b32163c84a430f9a0208bc2c38595013212141874dd18c4a0bec8f44dcd808643126e4c399070e06940d580c3018e01041504db1887a10826d3c037012936760d481ab03ce01cc010430b8616143a6bac5c3039532a630a82430ce10e3e6548d75071d36662d483b50e7132b67fa83e8871f0c8403685990b1e131c1cc838f064201ac161806118ba01b43658d871b3213846568b789b330c840028d4708aa11742248dbf18aa379a183c073060d36566a3823d1a4d361e11d82551b2935d635f8d5c8ebb1d7441e4d1b8d96131a435c86b022d342e1908c9501d603d4663806118b9332e01791f0997700d43138cbb241d32a66658c9486430c8465486cd1ab93406319803d08f61062665c0eb198d25964b28d30997741242074cb78806131a659c03b1bfd32c669182451a5532b669382b11a9d32a669e80f9192932961cc838f0356069c07384c50585328617b8b66993b16642c786bd098d32662e1927a9927468c2a24c8fa2220d0a646c2511b6131f663e87ae9903400c8904c73808a144a635cc6b08aa116c6e14c6b98e6)))) (q (q (ReplayFast.packedGroup 6 0x194160415182a24b0a959d2b327b14e662e183d705ca0cec9f192f98e0204e49cc41b18ea6032a08fc0b70361041608283df023d162e2c580bd0159407e1da8cf88ec71ae416247358e02447208fc10525f20ca41df810507164fa40fc8317071a407c01f82a123921b9c97c87350ec627844f293c7044a4f3c57a811f27814fa639a876327b14f963838c98a7970ed480852f98e6a1d8c5f992f905a60d7c5c852f9820a0f841df8735020a1d8c9ec81f904de0e34150826d17e62d3497c80d31d6a0ac435e8ebe8ec70f6408246858d361a14308427b84f61d8a97cc06125f104169e5873527ca27844f28105045647dc9f453eb8b4a30ca9e5c73527ca04149f593cb02094fae9df8b4ca72f0f5c2e1939725dd4f961ae93e4a7d34f24396872f0c214f9e21d8e70a77f0f5c9df53e5a31604129f1c2e50671041639a93e317e60b4c39a93e317220d7c082473b910e1cea9f1c35d02094f8603c8c5ca7b741fc0348ffaa76702449c4803903754e2601b8090a70b31a41298c7aa18719d43084ebd8152438415246e1884e172c26341058e6a0efc1f589e513c22fcc9d993db03f20b94112822723920c5c75e82770c564e145a692f901a638e46638cc901ea4e241cf8e830c2200fc37090c3020a0cf29c2c2e5239207e413b862b077e0c5c39a83eb13c227940d39335270a4e2461b8505150e18442aa86e10e0e3d9a75ec73527b60efc9d9822507d62fcc13193e1169a4be40698ebd1d6e1c6464c53e183f20efc172831723921cd41f589e5266a30dc9c28a870a0a15549efc7591ed14e160d382e5023640142c69384a7b70efc1f593d9a7b22fca9d9c3bf07d62fcc4f089e527b607e4136826f05ca0cec19c91c9062e195c9d980630dc218ac01c80210c2206ac9c453dd806e024a9edc3bf07d64f661698b90a68f172c9a353d780c23bd404853d580c2025477ac00701cd08ce119824b047e3bd2119ce41046638fa9e9c3d525490c16182839ea7a3125c25753cf8b520ed4343873b26f630ca9d3c5cf20fe4e9c7fd53cd806e0a7a9e5c27d01ca0b029e4c2bd1a1701346858dc98d0e37229e3c7351fd630ea9c2c3bf073e4e1409590c2a77f09f4160903d019a1aa49df8d74a78b08ac16153c387ba0faa9e0c0bd00414efe7f892ee8e6b0f9439a53bd84fa418a809c3e3202547de35091f6a0c70f8c83153bb827241fa9dbc0af25354e3603d855d03094dce1af83bf03f20b949b9529b8b664a6a9b2c5a5094e1ce27c7cf8f0a8501be03785468e6b451c16e93b727722e9c16e8735276e4ee456083a907a24e343f0936507d14ee61ef827d077e07e41af821f054240f435e826ea76f0b9416a83bf2566302456f81f906be0ea418c83170dce04249bc9010a69b04249a653b580f2390a9d9c2e7020a0c5a9d8c3a90e6d4ebe86d8d5ea75b2cac9668bb2a0c71ae483153ab81b63fea39ac3610e694e862d887488e6b4e8439a53a989c212529c8c1f905451cd639a939105b62f7a9c8c7590e6a357416a939118114e9e0a280daa74b0a143425347a68e150a9d1c36127430b946ed539f83fe0c5a9cdc5b107864e6a9cec3a719f14e6e37d87488e6b0d8439a51dda522224a39ad1dd0e6a0f4417283df05b64d2410f8dd50676351c09c87011656170c9cccde7272f3fc40e452579bce495c0e4539583d64d528eec3bf0e6a0b749ca81a5024e0b941ef82bd23ba0c5c396872f0c7207940fc895d0c221acc115903ca72b0f441df83a905ca4e540fc821f1baa0c5c0c3826ca72b0f7c13e8ac1271a22343ce93691636419697790651ae94e4e0a78dcca723357c15e529d9fee4a729c7d0391a454e367fb87910b52348c39c80af27171a1c902537b910a1dc467c4735a6420b941df8735024e0c5c0fc92b28e6b0b941d482d515be16a4959873523920424373937aa7131cbc140839ea59b170c96653758d521b4a154c14b05511cd639a88850ee24dd29c3c06101291cd61df81f90e694e161df839f062e080c8614d43976648bc56f40db81c2036a39ac317063a350c37386870e69440e2b184ed22054e0e2d48738a7030b843eb537f87a6072a8b3c0e322cd06a60d482e720254df62d483b526f74de40d9535d81be4d7293ac0d307a649d29bcd03920114dde0968316a6eb2b7c67c8c00a6e704cc18b53719bbe1e729b7c06f04594db608f812f00414dae1c982c2a6d305346e652998cf24a629b3c31d224e1442871c3c121c54d961aa835714a94d8e1e683cf166d4d86096831ca6bf056483f535d81b20082372c2e90dc94d6e4c189870c211e363c687e4a6af16942d48b028d0b1274342535585ce00829a8c3b30b5248bc81c8738a69f322418f534d8dce0c7a9a5c22101be0b129a4c2dd05b62dc29a3c591098d4c467f1931121954d16093831ea37740a48dd839ea6430b5416d8bb2a62300fc0625309a1963f8c01f90dca5f302a4870901ea5cb0ba41cf52cd81a6072a90bd217063d4aee42c87aa996f101465b52b385ba0b545bf529b8266070a6ffc5b31bfd4a6610f808f04e94a463f383e8a51b04243738510a4f715bc98852758b82072a938c7e124ab1e4467c525187c20e7a920c1f91a860c5a8a3c3c1228d48de2e081c8a4630efc0fc8d43063d48be2d4931aa42f0e4c15346b18d621ad4308521389c21b5a906c5cb0999) (ReplayFast.packedGroup 6 0x53be2ad87268ab3156403d84db08bd53b616a82db14b153ae2dc8522a0cb22247f9827d07be4192a74c6ed229550b6a16903ea9cf0d9404d54e587b20fc2a5ac5b1210e1d129c1c3b50f223fdc6919383015e52d2a04c555027a50246c1525989da41b287ad0f524b206ea191c39f06460b02a71c6390dfd47962d991e48f5302043d49098a9af52e4a6b86109deb018477a8092a9c316cc28654df817e04940dd54dd831641faa6dc03b0121536600b801101cd535e445801b01cd4b8626284bf09151d0692f92e10e81535607182c4a8cb16c428553bb828e51929afc5cf27751e7ea0690de838f17349af417d82fa1e7c0e34df18b660f1405f8df0a59b0f5496654d3870606faa68c5cb20d9533e1d183a5177d53360b08dcca2bf077c8af8216a9970ea439c5339a086057c70190dd267153262d990dea98f4e649ee414b81b6052c010487d8cc621f2a62c36f25a5530e2d2903ea7ff0f5c9ff92a4a5f30f7c10f83d70b86375497c833aa3670eec8d954c1878e0e7aa5fc21f06ce351a818c3ad206152f60fe826ea18719dc86154bb875a515467c54b98032004c07354b7897a3c72a5ac687054551261d6810f2892472aa59c03f026d52c61ef94a2a8b30f6c1dc9458a95f0bb419d54ad843e0f7c9df54ab843e0f7c81e542187a25082449c8930e9d52a62d4949aa94f3b140778e50a94b005c00480c2a9473fcc4449064a94304e46e6549f8d521d2aa4ec3a3291151ce351875328e54ae61ec92b8a4e30eb4938948891270ed4449549b869240848e55499a072407a449c88d1126525e8089290a92b07940f3826ea92719ac9ba5491806e030aa47c3dd291b0ee41f8548b8b52510aa44c3d128cd463e2a6918ea90f1f7c44492a4a90b379c4c192ef03921c0406686a9027251c288ec5cd2239520e7f9888913064bbc06686a905955206020820ea8ff1aa4161547d8ea651de1ec9476a8f7146c0e454798cb21842a3bc36307d951d61ee8d7ca8e716c497b5471843e40aaa37c3df043e0d8ca3787a31122379c97787010d524622a37c36307ae170c4c181c9019a04e4a36cd6707263752a35c6b92631516e1ef945aa80f501c3c9546985b62efa818d0310fc2519e1a583e8a2fb3b3c01f917ca0230ed4808546585d637527f7c21f0ec51da610f83dd1fdd043608681130ed1518e35487010e9551863548826a8bf18bc106545d9fe6260aa2dcff31112495c1c99064a8b309f481b888d0f3a4192a2bc799110e40fa3cdc79b207d51563cc88872049514e0aa94518b964472a21d443204940463c88ff720220be48045037876a16a43c88ff7206d41961eb9064a89f00e409b544d8dda4fd2a25c5fb0dfd40de69190370e71477e02491dea8931e4c3e982fca88f18ac37f5445816e1ceaa21c8850ee2472aa20c0090022024239dc5a9076a1cec691543f854a0a84a1ec041241150ee00c800b018550e620384010a1550de020803f062d50d61ed8d7ca867173c80c54278636011418c5399801e00140624d758b860f5c0e4498387ae35d2082c98303ae0412921c3c124854a0ea0a803b062d04160828feb25060d7ca1352839fd604149cc928316560b6c5a6528393060f7c94153999fd60414a135283843e4e62921c12724864a0aa18c7591e5950be1db90c0a85b15dc293542b8c5e18ac18e486b876a40444358d229f1f172c7c7476381ca1d8aa14c2db14c5509e9a49423a8462f22a12c6a9019a0b123cfc78b0f3d4b0e0ae92c2a8470b645c85421a3ba1d3aa0fc28325d5507610f826ea83707a40f382c2a83308a4961806905894f668b393d8893b127486f541787824a6c0999242a4f34bbc1eb85c324f1505618b94050415504e11182c4a8230ae4872540f8d524bba9ecc2c5267208a401052e58e5a4b929bcd3791a45260e08293d91305503624f9310a7b34f641b49320a76f0f049db52138cf2484a9cfc4ed0a26143c2b0901690432084291412f878204bc9cf53ab8b9e40649d5540b8df6438aa04c79f280f1e2c0c05293899a132c24e9292940b28145048020a48750149218316a4af170c1eb8ff31112495aa02c3170c720c6aa01c7010a9550061f0833aa4a30b949285371a8024b32990d32126e1260e8a38982a8031e8c1bf4d4381a632624c1c9832802041416a8d42a803260c082932117e54ffe44887a31b05260e0d8898315be04141688ad0a7fb19e413a4983820a4c84082898326e32fcc6a1c2d117911dae3b581f29307350c082898305a22f7a4c1cd4305a2350c1db937105ca0f6418c831b008a260a9d6c35900f206124c1c3b5021240443c788891fe604144c1898707aa4eb49528bdb247a048c06d53fb80c202426a1c10518122ecc6a18799110e4b2460053718df64dc29f8c5bf0a4d4dc69b886e7020a4fec16893f0a7f74c845e453f9a01e40229fbc35903054dc637d9370a787173c8025371876e4f0c9b853f38ee222429b8c3b727e60f5417282d126e14fd69bc922ea6e304145ef8ad126e24eb29f9c6e7020a4fc239dc7990e754fc66048adf26f2350a9f7c5930b0a14329f6c78f27d30f547f992cca7b34f6416882d316e14f665bf82d91765463e09c8180820b0414351918ea79f4e849c85021a0420fa29d0c03f21a11d862e08760a31f04141df86fb2741052e0a5918ea78f075c5a653c180c2)) (q (ReplayFast.packedGroup 6 0x36a430c91e91b5a12fc81d8cd2abbb19143238d8cabb720f48588dd30d7e3782aecc72f0e5a0794200863b0c221974ae955d78e32368aae9d5d32bab1c8c38b8dbaaba7574c6d78dbb0a021c446dc55d38e3e38b671695d18e323852716c5010e3238ba6f9ce2d1b5637cc8b0871f0e4637046fa85011bd138b632295d11b6e20f438f8e251c5238b46eb85010e463842716c61923d238143668e2caba319148b086710c2e57448e38d88aba3471c6c28da10e4614046c94cdbaba2336c6688c6f19d5574684e9001219e367c8a18d8cab9f186430b8dd8a007194c1189165200625a2ad8c3bd2b615736032825f0129572e11e805f043157261469098ab8f015c11e82af04315716032803b04b60252ae1c6371ff156f61dd81ba8433191c10c55a987a21684ad4543d8b920f7483f51198052187c2084fdb890a369a08ac16b01fe00cc08a47a9851a091c3d44fd3861a50f273bc02904ae191488c90b08a2b018c01c85149cdf39bcade8e769f9712fc7ed4faf9fa63f1c7d7844b1f9556f67d784531f9539be7378e81087a3efa737c439088e39ba3d9c05f056244843d982de9fa756f47df84371fa556f620d843f2b7957068009130ab7f018404950bb8ca642ea432c4a9005e21948ac55bd9f6e10e47e355bb9dee3c2c11a8e42aa23544495f55b98b56142aadbc5bd0bb241dc6f355b5877607027eac5bb1ad53e9e77e8fd505ee3e9aad9c55b0bb5071e1ee81c6ab631d543a255af8b5e070a7fcc5ab0abe3fe290bc3bf03f2485aad6c3bd0eaa0fc2ad5c4df211956a61d48dbf1ae220d441f8ff70fce4ec438a83e890e321c49d855a787724712a79c3e929e61f9233ac6750da556962ed90812911568e1eb92a4a8cf0e8ca3355698b72153c2eb541f875a06ca9ddc7070a554e961ea8d70849f093c4a6476986c61da208fc5a7023d49ee2d9927aa5330d9c94c4cd980a63362565c027159542be11e90aea6af0e9cab4534186ce4eea99fc5a126ad41262d59048a63f0eb499f46bb81ba507a1ccc6bb27490e1e1cc804d0d0e0e1c15251b9a68246e2915c0352455349ea0d8d26a5e3170c98f51d38272474a425c3f9109501c603892f0ab330e9cacc50798b7641e42eb55858a6e5612a7bc55b29ed56862ad8a36ab3f0ecc39b559d876206d2acdd2c9159155a61d89568a30f079c8c35599a04206d20a4c11b0291565e44493d2ab2b140418d559381a6540281cd0392591564639c8885100a36faac7c3cf1b0542861e790a0ab1b1b349cd537f81a64dfaac5d52d0cf513362c685970999562636786c30995561e2e58542ab0b01c421955838cce1842ac0c5bd0f1e1e447f98835039603cc2ec557daa5238e407a8e82aaaf138434246fd8a1e143437e9132aa6b16d498383152af93ae624f920c8d0b54d471c80fb1d710a0630882810d0939fe73595571cfd54fea9f8512aaff0ec40d9557d87861d22a88d511112135ae6b585d8aaf716ec95f557987160e0418c557789523a4aaacc1e52ab155d62da8748aadb0f4483d5565aaca1744aaf956ca37b01ac8de556f8b1a165c2635565aaca1b34ab755738b42167c5d0556f8ba255baab2d1472ac955c63918d48aadf4e6cab6cfeb0eb155ae2d085a315fd55a61da8bcaaacf136426d8af8a82b0024173812328294a6e1e0929aaacb031ca90556380f6060a928c1a724a13e361d88f8caac31d64aafc6a327354e169c2825104aa36caaaec7731305556e2dd85d8aa0b0e9c0da4fc9aa0a3ee421e8fc8aab307a41505557887639caa82c44908aa3eaa586d50505ba2c32aaac6350d4d554e343804caaa3554456482d51589554616d82d115ad553e2ab88f8aa9b155c57c51bda37a48729f1c15527c553ee26d94faaa9716d482180a31c05552626c84db0ab62a2aaa3c62b0c5e0c62aa2c3690eb1550e8288736aa831dbc393539585b625226b8c5bb1ae14db61e0939506360c640f2936c89df0f5c36d414989de0522a96c1e52a5954fe827831caa7b02dc550553b85b60b544b155399646415c553553796522d843488b58a49f18d4927414985ce0522a9ac0ef01e63922a99c5a10b46167c58255318c5a142aa97c007000a039a27bc4fd09ed42ce26c8c2898a342cc628552d83ce09b280ac3e90aae4052a95c34507d154a607780eb1c69549e1d383a507522b4a7c9cf932a4a3a4c0748e48aa4b03b40788e34a647019c82fc03b01293e7682f81c89f273ae474180f71c713e0e2de93230391397e05c80b51555395601d9386849f3e4c72a8237049e397a72ace5504863e0a7c9cf931cfe08d47ce55238ab6155c528550faa12543aa90d5211d2603d4724552181f203ec71a453b8a76130aa8fc14f0ad2150aa8ec06900d64f8a586c2db1619546e05b8ac8aa3316842cf8b5caa2f16849d8550d85a22fc2a78d4f12a1954562d0859f1869544e26d8c40a6ab0f040d2902926aa0e7aa88c8050bb1543e59182d116615436a8682d305a22da2a86cbab05b22ddaa85c66f0e512c3ea8582d505ba2c3aa85cb3105a62c4aa84c2db05aa2c7aa83c5bd079e3412a82cb1305b22c8aa81c557168d54061e986da922f24b448b92c9127553fe1688b22a9fb136c26c8bf6a9f713645ca54f989b230c2a7bc54f14c14c962de83cf264953d616a82dd149553ce40285daa9e30b6c16a82dd16c9) (q (ReplayFast.packedGroup 6 0x7fe0ff8d38842b1cbc39684032b0507fe0e6825904ba08540ff8c7b18d257f40ff82151c5a31b48a781cd04ba31ec322825918d208bc396872b0e3e3214a71831522fe3162716c1cd08361cbc2cb872d0b1a100431d90b7098e073412c8389072e38b28a7c1cd04ba08540ff8c7b083609641c483970876429c2228c6d18ea38b463b4e778a065652716c5010a060c6cb0841ff83fe073412e8d489a3f0e241c88cf38bd6334e1f590da8523453c04041ff839a07fcaf1866505221c7c3918e2c852307340ff95e30cca0964afd8dba83ff073412c829119e636e4af681ff03f203d40778ca321ba334a679c291039a08bcaa28cd919e6384c73b816f1a3e1c6471785398a7242a273bc44900a639da679c053039a08bcaf6831519e648cc3bc9615a0aa587a679c17502de33cc19b87191a2957b6396872b29c555161488dd92a8a05ec0ba95ed1b9555161488dd908921914029822f08421ffc3fe877d10a2020407a883d004a329c6e98cff062a3372148c1cd04b20a4438f8da8852308bc224864500a60a4492550a98e5a42a2925c645216142a6332870e98b71cb4b0545498e2236820e6c1cd1a51099e21d919c839b42a44269001042a07342a48267045e58346428711190e0cc48868c5aa15308540e6854904ce191c117872f0b2e0e742c685850e5607948548c6d080218ecb068c850c2e1c4438e8671190e31dc645887d214e31d42f595452c2142a610a854904ce191c8548c850e3a31dc3968711190e492c21d8c712c17198c29a870ea49708bc85850a9ac1a07322a4c267249642a422480510a9142a69259001109a1ed482a82670c8e0734117872d0e565854b0b96192c1618ec200872f0b2e0e742c6858503ca42a430b8df51c2621f438b8e2eac33585cb0695cf2c31585eb0d960d2b9e585c6ec871d1b95587e30c9616ac371cb4395960b071e37d438e8de8ac2b492c800884d04ce191c0e6822f03ca5834b0a84010c76586c8548477209d58766fa87111bed586e30a86171bea389c07a8467202e32fa854d0a908b619c2854c72f0b2e0e742c685851bca381c43e90a8ac2b0734b06924b20022134133822f2b9e5854b0cd61908b611546e256198c8e19c2b0ac1cd2c1a492c3da905504ce573cb0a961788aa44d2b0ac72b1bc217ac1b18758ac27433c890960eac23581485f560f9c0a37942628cdeac0b01241cd83892c095836396872b2c15492e133822f2495582e18694e2ac13197c6f54267839a099c6a45605a48a315415255f1a38e386a916c63b01ea32d491680fb1bf91946396870f0a2e42120e6d6051a920e441cb960b03ca18bca3c96091a5a57d410a872f0e5a578c3088651039957963678df8839b04e439695e50e021c3c29c816102aa37a40bd80ef1146379c2e181cc8ca30e441cb86510675449638390848ca3194421e822f0e5a1c3c28b853902aa42146c9817b0cf222f2842d08521751946117872d1b12194c3288ddd0e1e145c29c95f12262449463046519b12194c11786510f761ff402987071bc2108c22186cf1b895826b02821503ca31ec317960d2bc65824636560d87220e5cb05c65706755826a3c8c7118ca08bc8968c71086e31d4b03c6cf191551e6397872d080651e2b02c2150cd609d2b01c72f0b2e0e742c685851bba3704201887cac0305ec0ba8d08abff197464155fd8e4631daafdc7112bce14046dc55f98952103a919c455246557de22484551b8157d61cb8391067157ce6f0843d191557c6af88c771bd210f46e555f1abe231b42238dc0abe310e42298c70842b0e441cb825b04ca085419c55ebabd6372c2268dfaabdf36bc2228daaabdb141467f55eb88a2115c6e24e339c121c646d6421b9b7a1c647194215842a10d4132825b07220e5c10d95e990be0ceaaf2c391072e0cea10dc2152bae086aaeed5dd1a715786af08441089a3702af0cde508763712ae8d5d11b5d577eaef843b088a372aaefcde908a23702aeec4451a89575e69c84350876413c699421b84d2352210ac2690436575c10a8deaabaf086c13495e504b646ac6cb4215843609a411795e52002096c6cb95d719c60abc02b8214abaf09a412d821b045e57948008d97098a386c6f9c64d0562085a66bc5850b26577a10dc26504b60e441cb8339045e096c1328df3109e415410d86472bd2577210dc22f2bca400466b821b19ae096caf2909d2bae10846c655d784b609946c2822f1be6213c82a95e12bad57a61cb839104b6099419d95e188061cbc2cb839d0b1a16140f2866310be21f4af1846f0c6a18e46c48d911b3657846d04cd7845e09a412d82652bca37cc427905520021cbc2cb839d0b1a16140f280012bd257ac201866322f6217c43e95e30c72335c6c4911f1b41335e8678217056257b466b911f19d957b69708d50abd7096c69c805f1a5157a61cb839104b6099419d55e78e321c5c6d755e5909a099412d8269045e37cc6a455e38e5e1cb40f284010c761842af0c61d0946102aaefc6390a15574e43e833a9be71cbc2cb839d0b1a16140f28df30806576431d887d2ba55766aec8d851b52191c85855d988061cbc2cb872d073a16342c281e52bb221f4308865f2bbe1c646ee55dfa2c21c6471555db9c4a45846e955d98c6a18e4aec86470e3e3682aecc83d0e3e389a6f9cdf32bb25774aed8dab1b0a) (ReplayFast.packedGroup 6 0x33fc07c8cc099ff1cb47c090a90e1e365c32e95f0997f38647c08f748c9f19148bf440d809607342c285930c9e48e42858d15197e00bc2528b9512a210342b087eb20aa2e74800884f0e0e34446dc91e919fd3446397872d03ca18bc68c4cff9c3e42a48988d96997f34540e6864f2472164c2c2850b00e6012c3968da11b7232fc34384a3172a102c2b09055173a213c383924b1c3e45d43694cbf839a48e46d08db9009632fc8a786351c3234448f44cbf839a48e465f8da11b76322467f8ca29b7736d438f8e18997f07347138c89197d36e630c86231c3936866d08db9244618bc0e68391072e122490591a3067936e60e68d07191203ec63f4da18c5e012c0e6872f0e5a079468fc4a3172a254468cc6730c2134560398d3e9a23213c4269055213a3682687c02f2bf134363648e0a9a0f03ec6294cff8e3e32d2327c0731a0e343c02581cd0b0a164c28993ef19fe5834686864f19f9343e0e684a3094a343c6448c9099ff2e542b08b9d1f021c1c68a464f8c8a193c83a8c908c9f186402581cd1912343c25191a91079086e38e821a80e701cc2a690a700e61534133c5850b26142a10dc7231b7101ce13380730c9e086c38f8dae8437193c03982670436099c68f4cd387120e44669421b8e3e36f2039c0731a92086c30c86151ba61b346f0421b9a22213c426885120aa1dec7188d55213a099c10d804b039a079431c92391a3236ec6ee8da919fe372c2428c6d1c43014c0128dd782ea02026e5d09d0e5e1cb44a686110cca42f46c44dbb80963686208800122d53446718864504ce012c68886711a33073491c864504ce086c02582531b7636a467e803308221fac84e8da1066e42a468c851700ba108a6d0c1cd07220e5c6c2824318d2388419c4d11809645e46dc4267843601cc025960d04ce387471786452b9e0cbc6d08d11109a4672688c32f1b42017c322872d213a108c28b870f0cba31bc7144267843635646e580730096073419782671b2e3444686914f032a17ec9108651047631ea688d0bb1b9d099e133832f1a51099eb0695cf0096073486686c7245a08f463786511bae17ec133914f1a2148b63229055109e467611e8670a19b58342c28593219a144a85dd19d0fd6427485d8665217a365a85dc72d0e1e145c19790bb1b2d4336039804b039a453c0ca85fb065e48848668c7b1b2e08ec3285221890a0262866cc8b1b4a090c3284dcb8436106c02581cd0e5a16342c98dcb1c2a583470992211a12453c2fd90cd0e1d488620d872d0b26163442487c51b2542b62c285930a25086e10d80731a925834856421b80e6086caf38e0c8437086c327c0731a91086e91080730c9e1c6410d861900961b1c9c28db718de1214ae28d848c9f193c02581cd2162213484e882f0e3234647108db118d1488603985f91b9d388601d8485222d086e3808e212c1a086a8a7c045244138c68538e129c4338843888e3080e701cc24185930b0a142c853c1cd24724fba039c073229e073431786c500961cbc1cd872d0722079436790a7129a184432d82c318e63692853c6cf214e196c90cc23b1b49453e3628d5098e70ac45bc4073ac0e106c0e685970b1a121c3628e5509a1012e21a807318e6413c025914f0d9e57ca8a7d14f088610f46e2514f98ea10dc63650a7839a4862025c073086a413c0258c7318e2370422795e51bc931ce6398d48a0bf57dc638843b18d931ce02595d68617429c63a84491bc901ce0258435039a00ec039830b28be477c6398deb2bbe0264032806307220e5c0cb914f1b5531ce0e6830b23be00eca2f807300c6019421a80991a6610ec21c8e0d032e57d2185c435039a0c2c04c4c57839a5814893430b80e601842c6801500961cbc2cb872d03ca315c1858deb0c5e31cc308430b80e6018c025806507220e5c8a78dab032e0c2a62bc0730722018c032839718ae10ec82f914f868a0ce282fc389072e0c2c0cb81932b2a36a2185c04b0b0a164caf783f3061538b62c6859709a1315e03980610b1a012c2cb8c571a9231ce32a84d098af0e441cd807300c201941608015039a1cbc39681e50c22081481694f0856f37ac6e784371bf901ce21a81cd20bd012e21a804b00e60ada025c04b03fe315c6e781ff2459315e025845b08ba073462b912718e61c6438895fb2c1a381cb028e1298e7163420181e50b0a1cbc2cb839d0c7621f40e691271c2a58147044c578e5a372c2fc960b1bb917e638c87111b5258346ec438f8e2238a215bc1e5009631b431d858d080616143978597073a21f464381ff18f60adc1c78c74856f115c63b850103bf1c44642404b83ca1cb439784030096184432f858d0b0a165c1ce887d042a31642268455086a07341cd839100e631d46328c87190610b425e82cb18ae0adc11e870716f901ce0e6932280973164226845108aa102421a81cd0c72012c63a95eb1c0e00ec0338097032e1c7c6d6404b8c7218d430c83f9097a31cc025807300ce319463b8c7f190a315c32384bb190619f415b81df18b6321a0efc1df0dba17e43de821c98e718e420485850b2631cc2fd8433097a18e431a8e2d18ee321429a8711190d38b620181cd0736165c1c481e5199e025c05682a5004205241034c599a9207fe0f2862f28f107360ff81cd04b209740f282150c7235246aa871f1a590c566dc871d1b5d))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c73b41ff83be01ccaf181cd23be0c340ff86650c2e42ac62b80728c2f01ccaf181ff0cb635220ffc1df00e6578c0e691272c0a07fc5bd8dfc83ff07fc0ef81cd00e6449cb028e0923be0c343888e0683ff073403991df061a01ccaf1865d0cae198c0ef81cd224e012cb028de51c0e36446fe8e050c2e31ba0efc07303be07fc23f904e83ff01ccaf181ff0cc6134c43e440f876a408c6cc41ff83fe103caea81ff2ba2103e0ef80730c7607342c28593081d07fe0ef8073039a18ec2c28593071e11fc0ff840f87e61df20ffc1df00e60e3c240847f1c1a31646f584d32bc618ec200804b0e5e1cb46d981ff19fe365a0ffc2392256471c70f865d1c35077e07d81cd00e6477c207830d03be31c464281ff193a31ea207c1df00e618ec200872f0b2e0e742c683910b0a0e5c0f280fb18e20854ae941df8836134c397807308021cb431d8cff00e6578c0ef80fb081d11f623e904e881f106c269840f18f5077e02581df01f63194641823d238d1ddeae0877683bf03ec03995e30cba07348ef8c870e3231a418681de98a711ac8274b7b83fe103a43ec65d2add1fa6660871919451df68a7850e871f413c03942678ab656a2039c07301f60e3a039c38f09a601cc13381ff2ade1b0c6fc426780e6099c69c46358b2e16348514267871e07340f282670fd21df463f8c6d191218d45bd8c53042a190443e8c6496f7100c1c781cd0e5e1cb40f28c890c6a0854308863f0cbe32f46cf887d847a41d23becb7b08061cb40f290a710fa1c7438b8e271c5e1df4331869a90fb100c3978597073a16342c281e51c1e384c31a871110fa38525bdc03b039a0e441cb8caa8fd3099c201838f00960734397839b0e5a0e442c2859303ca38646e78c7b191218d465a82150c2212946cb865f1c360b0c1588bf716f611cc11c8db32c1a142a133c7e9193e3524699803b039a0e441cb82671957019c239917b012e445c0cb833c84cf07941338cd7042920be0cb809684cf35441c784a31a520794396872f0806197c3088639009607342c2859304ce09044178b9484cf0794396872f0806197c308863900ce00ec0e6826708e6025c0cb8d2c993f1fa4201872f0e5a079463d8c830cbe184431c8c85193b1c4438e8c8718b631da417c4730a151fa634386a9071e134c369438f871e20bc03987e91bd601ccaf247e998b20e3e1c787e9105d322e0318c9c8fd31fa425d8d508fd301cc69c438f905e07343f48c8b105e1fa4320838f0c2a012c0e6839b072232ac63682550ce221348008ccf193e3622667c2b119a932ae417838f0c2a012c0e688651956333c6298fd3190a334482a884f22c217e4388832f190d3346025911f0e2200046438845065e3192667c04b04aa45844279055223132ae025866b270a4584426853d105e1fa4320838f0cfa073465586af05560ac41838c6499570734025882f071e45843f480ef109a14f4320867d07360e4435784bd20ce0ac41838cd08fd30e3c354861500e6012c6e088651956333c8b0884f109a41543f4911918e11fa60398dc1071e185402581cd19b63f6c6f482670fd248e46814cdb80c2019466d4ccf80e6094c11e82551b5636346788c70871f01cc1c78ccf1bdd33c619783f32c3933ae3888df4999f1b346fc438f839a07fc1c78e19191232d407a8c7b191711bc991438f897607341cd8391071e327c2fcc23d1a510e3e2fc838f19161df47124c8b809607348b0884f20aa1df46458029005e31fc6678cb89917186402584108bf301cc0f28dd30c6a17e4b01438f8806012c3978597073a16342c281e51916576c8b08635042a21f4aec8e2b2c1a0e3a645c84d200207946458e250c6a08546cf90cf097a33aa645c84d2002322c0e68cbf87360e4464fd067060d322e0e6839b07120e441618c8b0d9a0a946cd8ccf0562335463f4c8b809607346d282b119aa2de42378c8a905f01cc6f281ff1bfa1ad40398de503fe37f4201872f0b2e0e742c6858503ca18e443e960d1c651df6397872b2aa91ad6703840d8e221c747048c5b1bf501ce68a840d039a1cbc39681e5105e01cc31786551116184400691fb041a1af4006839b0712161436182a501e633c443c921919164e2480590c680e720bc2068073083607343be80f319c621e46cb823b047231ec6d9806129b61ad472a477d905e03e4039841b0b2e1634264840d00e6106c0e68879193e010465f825504a631943be8d84997f08f4206477d80c21df4a6d4c9f847a327a417c41b00e655ba3bec0950d6b065c245440d881a34ca234c05922d5103e32a956e881b012c0e6872f0e5a079435a840f0c5e347c207862f0d6a187c2068033021201cc02581cd08d24fbc208960d0fd61fd46d6909d0efa32fc63a803b0912445c8d18d1d105e382265fc0531bad11a608490ac881f103408485850b2611a4207464fa11e4114925440f881a012c32786b50c3e103401980730836012c0e6872d03ca37f42518b9512a2103c24787ef00762164105828722921ac470d46b5881a01cc02586b51c0234343278dfc8d6b103408493ef081a0424039804b0b0a164c289864f03ca163439685970e5e0734025841b0c7232fc2b0894d0c221ad42634cbfac1a18e420d81cd0e5e165c396858d07220e5c65f87010e0e255c19d90b7098d33fe85b956e997f012c0e68cbf1912) (ReplayFast.packedGroup 6 0x1fc43114c77906a176c50246239fee4024311841292cb12a43668f6a929b005400686648a6701dc43381df086a100c00a800d1e8a11542288e471e8614cc78e8665832e024a299c0770806219c0ef8f4508a23d0c69c840112ca101433284f70e323d342998a088ccb01dc201886703be19947a241df8806077c7a086cf1e9d077e4a68435087a31dc7ae8e510bfe181433d86cb045e09ac13482630d8a3ddc7968f091e323dec30f81de98ef253421e84350c0a17fc33d86c3045e1b3c3648f571c923d54135826904c6187c78f8efd1e1e077e01a805f1902077a4a6c4011e7e1b3c798486780ee10d430285ff136a219c33d4899889610dc7a1486780ee26d43be840308021b0c3648867089e253421b8f471c8e3d2430f826b04d23c7477c8035051a22640ef4867845e26d420184011e5e3ce479b84430c9619f472282631e1a017c1588866936b100c20089b51e5e110479a49b5886e11347a2477d8806100479f84371e9d161e2c3840308021df244cd2bb22911f3622a93e68efb1df4733843f1cd11df622584391ce1161e2298c7689ff0b941df92b6894340e482b42138426407a1fbc8350bb5053e0f081e30f9104066608d3d1a7e32ec7ae407780ee04042b584a0820304fc03b8ccf0202053c2b7948b1195040609f8cd50202003400f801b002a04fc50283f7111a161c2c280770ade15844658a1327a626ac2d486090c0a17fc305877d110a1dc482b91cb09fd1df630486050bfe182c964903f09ff4d6c15e89c4829f100420387cc827f04fc080814f106a0fde3c88ff71a4612a46cc414f829e16a4aad413f829e01dc2d484ff020201dc2d48401106a20dc3c88ff70f164f2c69190091b3200cc3be86e70d0e26d43f5854d0ade158481f88c3140626e49e5810b1a4602bc084889907ee48bc05889790eb6485c07a813f27ee254241dc57b0bb1084e05b92608203053c2008f310202053c65a821300ee16a469187950f22203c41a85d90af612b427fc5d90b6e20ea080c0af193e1b3405b80b5029e32d410981010afe01dc2d4840112f220ec41a89b5090a15bc2b084ff1186280c2dc8cd709fa388c4a892171371335e03c8e449077100c20385db0bb249f42ad85bd1406230ca8f892c8203040408493cb0f221e6441a88870bb640242a686e728710406200840702022214402883b0bb5040620084070202402265accb5193e10042f185e91a6634c480c4213842633562d487310bfe182c2008ccf020a40fc37f88850a221dc408493ca8427053c03b87310bfe182c1098ccf020a1bb437f856f035a007c00684011196043c09b8ee4996b10047984a098c0a182c3874213880232d4798414f80ee3354109814f141132ee2f385e12031053e0a78213076a15ac9bd85a9207e333a109c14f0a9a16a41098cbb106a36fa109c14f0b52084c41a8cd68427053c26985a90806335c419856104262224501946121ad335e2a68dbe99ab15ac0a7c4a1029d33461e883e8829f10040a781ad0e6217fc00f8015001a182c00d8a05129a333c06180b7020a1bb437f8ea6999f04144e24c9d894e3cda0a7c4010b7632740a785a90bae32f62a784d9140532ee1da87911fee4d94691414f89a610044da888d029d225e26c892c829f1014203910928c61b8203bc89713f601dc26c89f280ef225c4fd80770b52100c65d85db0bb216dc2de85b9125227dc94a814f0ab622f265dc0770802327641a89b58f223fdc64e47cd8f9a142a4a6c4a5094632aa44bc0770943100420385ab09421f3628686df8dce04249be44a18802101cadc4077876a06b40068401003615344f98077018602dc67c87910f3220d44438d8f1b3227ec25085eb0bce17846b08689992e4062250c4011d52330c2518cbb1d59084e20084070f223fdc9e5900902120406373851280ef15344f98cbd112e16a40d083f7003e00540068401003627dc2af89fb0bae20d43c88ff72796348c82b90091b32042401580af094202cc4ba86e70d0e12a434686890fb61b7c08087cd102e000c2b188bd239626d490b9205129a461c04b80770426397265ec5bf13ee157c65e4cc18bd6357465d4cbd8b7627ea65dc5eb0bbe17946af9018996b17ac64f4caba71e366264fc4011e7d3276804928d279531de201840108b2111c7d447a98c421ea262cc32922ed02060329154809f013c013816f0496020262bd52d12912dee1dd926a90fb0eec6ff47f7894a32ea3bec61f1a1d185e30b8f5f1ea211047a145198a323bac28e8f4c8a33146c28c8ef28eef18840ef46658e3e3d2a30bc6171ea611147a0461788ae10fc7a2438f84920914791431584923522121c4d30995086e30d824923d107fe2d695b083bf0a341229098839b01240258d9d2475012e0ff81df009637ec03995e3039a477c1218dad061a381c38e87130435090e38d87230437382432b8dfc8097073403991df043648e4186804b209e119423c847b2bc655c467e8db318d236acaea86651b0a469c12187768097073410d923903fe342403991df061a36bcaf1863f0096413c23d847908ca31dc7068de92c02009412b80530fed086e0e6807303fe086c31d914f0b0a164c287421b83fe01cc1c7847904360c546d9421b80e60e3c23c81ff043607fc30b421b8e3e086c70946179c3a1c8470641ff83fe073403991df0712)) (q (ReplayFast.packedGroup 6 0x4a8444383772521232e30486050bfe182c6b08db9138a4d6c4c38d0d12ba06dc48583bb034a005400688cb012201e462f823105a639046d289aa930f17fc00689871b7208344ae81b71216005497a8dab119527166dc895d130e271430485ff003e0054006801b050e083c0f78a050d4e32dc7814db986c635826d5c09100f238fa6b0c1b7121634661dd89fb87b20faa4c3cd61036f261c1dc8dab1fd606b42ff8403003e003420081b7026e06440ca836f03be08344fd8491091a1b2c86841b7930e36ac0db8feb138a219c30285ff002a00341b1895d041a08b468c8db31dc208c476f4db38bfe182ca3986fe9b5f1d4c35192f6930f36ac0db8363130d346620084070dce1bb468c8a1c930f261c4d582cd12b936ae03b92d31439369613e8c58836f06dc7f589c5035a219c2ff801f001a182ca1a8a1d0dfe1bb48128ee7110204dc3e99297130e4bb4932895c90bb1a8c8f841b78bfe00347f58da5041a25744e283ad10ce1d4c50e85a90dda409444088850fa61dc497681b7130e02bc42e4da59fd60f6c2ff800d06c6087c1f5918b070a083c16186c304dd36868078dec94270f2437f48679426232c08488670212101c20085b30a26367e2ff860b228e367a68ac3d11a29367e98386fe9b3b242c8a389c49b2f100420394e090cf242c0878867138936361e481c29ac3451c4854d3786ba470a698c5b30a25219e68e886699ab0edc66a4d1f8e0245ba68ec401080e1bec68cc5b10a2533fe21e8e4a9427284c1b38cff1426065c2b7895d0c0a17fc4fd867b00fa19bc7254a13999e34344f2834b1a5a34ac68c85b1203224d62e78a13079e24d268cc2ef0bfe182c50e86ff0dda3ca2509c5cb142634561d19487291134361f78a1d238a0eec6864d118e0e40cc6f34d0f9f0e08ec72c43ef877a1d4c1f74d0d80ee242a684c6ff0a21340e2e6951e99ff04242ff860b08020414678c5110dfe336e20084070b62143266bc72b034a16d480c4cd585ca0d7418d4cbb91fe244430485ff001a100400d80c90d4e237c9648691110a3f047578805094a176a1fbc077141e18242ff800d0802006c06486a7131e02ec82b8ea91d5e1e4425183f6996f28743488986996b07e418e4c9fa0a6176a640c1390e02151a119c2332b7531de26c85d8941341dc2e9494d89c2122a43bc911254e237a3bec87709ca25343be85f490ef077c27185f50ea221da4a6d2bd0ea22534201840109ca122a4a6c1df10ed22662e4926690ef01cc4ff45e38a323bba2c3c3dd247910fe1ed90a483bf161c4a6843f113221dc0ef85e290ef161c4a68445113221dc20086cf1e692536200889908063cba44cc58708721144225840303be3d1243bc587080610047a784391e7d219e03b8a1c8fe316bc2f846238c4257222f1c4030802178c7d684571f51178e222843f1f65161e2c3840308021fc411788771132188c13188671f323ebc31186c30d92178c8a98fba8bdb16b42e285ec90cf21dc21b889910ce3f3c200862308061b247d7486790ee22642c387f10802188c13184371f3609a4433822f190231aa44ccc770fe2161c44c82691f2a21dc64f805f18ee1fc44a6822f08023efc7ec8c6b14121e9c765900122423f2a64fcc770b0e1fc444c82631f3d3206ae087a698ef1b3c44c4c6b851a25a2504c28d2005226644c8f5e92cb15fc7f1494d91321b2c3668fd6913321dc21d84011e6521de2018f428fe3100c7a184350c0a17fc33d87f090cf100c20088771df91fc62008f5f08763cca311c6231f6210ec7e64623888210dc7dc45e39fa210dc7de45878802100c2f185870c461b3c73746239f92111c22e84531f59178e2c386230d9e178c3f846238802100c73745e3880610043118439088a39b22c3c5870bc51fc620184011cfd193e200840728c9188e73384511ce9178e20184010bc639ac73984371cf1178e20184010bc6110c2278faa8bc7100c2008fb1087a3f0a039c5ab220201cc27180770a66178c3ab87f10c46193a3f8c0770a66178c27180731976100c200848b0efb1b0c18a464f997614cc2018405080e23e44e885af21920f442cd89290b6e171497789f71412224438387a31ece51ec7a646238d520c562e38cb680e7138c2998403080a10042c680731a66357c69c8d251a7e131c01a86c30d7e352418a864f1a99178e0d288f909ca163c8774533880610042f140778806100403b85330bc7188c3be85e318d634dc21b81008efb100c69c843b086e077c6a445e38efa188c20284070bc61fc42f085e70b351fc6201889903be185a2f1c405080e178c2f4859a8efb188c2018f4f0efa10e40808f688c4732d420184011a663cfc7978d31087e32ec799453380ee10d4201840110ce077c2998f2f1e6a11242228e451e66188c2ed88351fee40243f881970e3e3c6a3f8c015001a024a311cccf0a6610042018f2f00ee219c0ef8f35088a3ccc2248e45035a1cc417787f11da2043c31188cb032e3c6a3f8c01f001a064c09b462385de17fc305840105f21bfc79d453380ee219c0ef8435002a14cc21e843908763d7c725894d1e46188c0578d23229a1e443cc8ed9106a221c2ed900905f2333a311c0770a6610ec43381df086a3d4c21c8f5f087a392c4a68f231ee6007c00a800d00363a5c0178965229a425c0498ed91de2059c07f8c772022) (q (ReplayFast.packedGroup 6 0x360a00dc5b30776006c98849518e0e56da43fc87f048a09241188f96923317fc305840119e1245e9e192f50192134c1f681b700e6100c48b88df11ae16f41eb8919122216842ec88331fe622244c181c9254a379c06681391a3e241248cd43505a2239248bc3ed036e032426983ef0b76219244bc0b51d4121de0d183d726e121962d18077265236aa247c403080219e4047848e8c431b9c304c2e506ba438a2efc55b036d13be2ad85d681930fb40db80c91c5213bc7aa86090bfe271435344ef912e1a1c06483ed036e01cc30285ff0daa1d4c686867b122e077c2a684ef131e16ec2e988351fee40fc908896a89df17fc0068feb041e21da105c5bb265906462ad88aa8193225c0c887531232003427785ff0cf2082c77e800d003603249a98eac8323003400d8919019213bc21a8951112e19e424490eb1dfa064430485ff0d4e177c3104191802a003404885ff0c1610041b581911a11188603984011f463a947d28fa10c4221922efc6090bfe1a9c2008975048a177a4bacfb51d56091466549519232003400d80c92a41250630f88649233006c1dd80730806435c988489780e618242ff86d70da61d4c35344ef89de100c03986090c0a17fc202860b098e132c2e7943529ad13be20183ed036e01cc2028d0d098e1b8426585cf019a225c65e84ee922f27cc4ba869113fd231e0258877851a3bf22f2c39b19750fb63be8cc100e60c52127d035259101ce1f6824f00e606da1f6c24f036e1df443b83ed0bc922f62e483e120fd0fb612781b707da171c66b4877849e14cc0db47438e8606da3e6c2470462092473043ed849e06dc1f683f78eae4b721f6c24f036e0fb42ce83f711fe16a49628a0e87ef0fb42ce824f036e16942d392c512210fb612781b70efa003400d83f713b223cc06180b707da135c2b589d08e8715b43be45e58ad627fa2efc95112c21a444a043f78bbe093c0db877d0d5217941fb85670ae21d0c29989f28e870e9c1e884d719f227dc3c785bf25590fde12781b70bca0e9c3be86a907ee230c26b8cf9117a1e3c2b28889104e231a1fbc5e50d1201dc1fb468987a20d5cacc45e58d720b5447245df849e06dc080877c87ef093c0db83f711fe283c05a92a712f10fde12781b7016e02e443b43ed8efa3a4c2f285df192a1a22127c6a907da0fdc502956d0d520fb412783f7140a276447985bb20f617641b98e0a87ef093c1fb87cd0b3e1d0c4ec47cd849e26621fbcd310252367a127c24f07da1aa41fb93c31bf50fde97a824f801a006c48b83dd0d7224644d080c5291a37d436189b506c60fb41fb85d10bfe100c00f8015001a100400d8091230e08343e6848f266a2a342b9824e936b00540068fed012255924d0d5b512330fb41fb800d0802006c0618f5d0d7e1d4c7078e0d00ee23fa48bc3ed0b760fdc3548403080237ec7ae8d3d1e623d0469f89c507761b0c6868917136a3d4c83d861907960f5c1ea83eb1232572c13e8c591e1d245e68689170bb126661f685bb133217623a1c3ed0d5216ec1e8874f11222014ad98e14891b0d948c543ed89b21ae44d083ed05aa27621f6c4d90d72268435485bb07aa1d3c44887a3259a225c2e7888d1fee38a41fb8403001a10041f689c50776343450783dd20fe37d41f886c3091e476c81f836913710fb635485bb09b21ae44d083d50e9e22443d1888d0f2238a41fb8403001a100400d8a05018623fc03b932f1c3e41e49668979077a1d4c2a688970d460a8c3a1848d07ba0fcc1f64e2989b2136c4f94e1f89b2283a3e6c40308021f343618fb71f8e10f473e49998d5220cc44489989c3b0edc69b43f78d52134c70f86c70d8a1b0470e907b079616ec2ec883311121d2c7b98d7d291a0fc438b83bb07ed387e36386c11c3a134c3548e1f0b7641ec2ec83d7106624944448827266a277a70fc6a909a61b1c360956d1c3b34349658a049a63100420381291a61386e2dd874a9c2b230c2cf956c993f327c98f4681851a1a024ccc74f07a20f5435c89989c2712942518e989c1f10047068a0e91f344442829306827f23e409f89fe9c1b3cc4abb8f549977012c15043f787ee32ea705d2551069245e419883511123fdc97789169c07012c1cd8389054137ee50285bb20f617641b983d7106a235c92a892c9bf316cca1c4df587760faa6f0d58f1fea37b24dac9b5080610047988f4108763d4a6eec8d100ee227a3e6c40308021f3473d843b089239a23e6c40308023ea43e68fc49baf203c41c4dcfa222372e9838dc18a0a3da2438c34b0dda1c044384dbb8266144a6dcd08107d136ae997898e9b4b26e44b5905711d536762cf89d89ac349cc41a4d0d8b42167c5074ccf8baa414c98f4a058b46167c47f49e58ab6153c46349358bfe182c485d1470dfd219e02591e0836f007c00a800d0036219c66781b70ea627941d194890fc21e4449a8cd7121633e45024935999e219c0db8753126a27920dbc867003606dc2da83c912ba4b2a3a1c3c70d461d0a65bc3c7250928760d987910fc233424e2c3d91af926ae3c887e12911261e0968d1c92bb1a8c70141b7921606dc4f288670c1218142ff800d0c16006c16a82db13564d6c13e83c70d46030c152486790ce287403b8d9c91970d2c37683a912b9219e50e88cb13ca0ea4433801f002a003400d86ed069628142d2895da07e) (ReplayFast.packedGroup 6 0x113c0358c5f0a1716142c991550a25123e1478c9a88b3357c36786c30999101e6af850b0d861b3c32c85850b2614cc203853300960e6c1c4839104d61b2416182a10b1e320c7088e05091e11644b985708b1f177c0258efd1b22163c70045df809603ec6328c6318fe163e158828d12c615c633b94788a67316c1cb8391191d142e6af84938d861b3cab7448f809635ec1468e24880f44fc889850a880b17ec387440387220e5c9894401879e0e9c2d1958103690fb61a48de0872b13b42af850a8643070c286850f054b010c95841df801a0a9415080a320d106de00683df04fa0b9415e81a903560e1ca1b80212a3a0e5209fc42d22dd04061da80bb25b501ce0398a4f06962932039c35106ae2e0a00fc00d09260c82004c009221d006e00d8e4b04763c4a00dc255047a390200ac2e5024e4ada006c3ed036e006c00a800d080610042dd8101003e01cc2a681df125226e43c791e5027e553c48c81091fc101ce2028072827f007c08083ed036e003420091e50ac604b40ef8cdb027d01ce2478c99019a01ca202c701003e003420184070809123e00f810100360034494856303bd10160aa8978862b0e8cad2424386c2481a00fc10107da06dc00d8015001a007c49489310aae3454ad4891f130e24ea00fc01f1932033418a807307da153c0db407387da06dc00a85bb257e224440280730806090c2ed431587da06dc00a810107a227dc2ab83151ae1007e302860b0e1e040400a83ed036e01cc20184050e0e27dc2ab95a914321cac26d85db10664bc47f9858f1fbe260c966801f027203344c7897f28e20af44ab835511850c561f681b70b3e280a080c0730806138426580cd091e4f942478073080a1384370801507a20fb40db8101062a13462a78d70891f01cc27084050dc20034247801505ba255a18ac3ed036e168c00d800d0802101c93d88d68203006c383893080ef14847a1401f85b6005200dc00d0e86005400d8077074e168c080800d141e20cc41f88890fce007c546957b29120f840a683450e0248744e5401b8202006c0d38015001a56a4488872b0b6240642e689051a2a261c47541018202006c0068403080e153caa78d03120904062a681df034e00540d683a700ee153c080872b0b62193c66d90190df604242e689bf13563f82080c00d0806101c50c8d03027d007e0d3872b0b6250ca00ac0150037451c00685ff0c1606fc5098d30802b006c00a81b68037003400d877d0ae214cc4e840158036003400a93c31249005600d88f30b76168c00a85d9106622247f98073080610141eb8983019a13442e592a513bd005600d84d913b1003600681b70efa040400681b700e60c52006c00d002a007c2ad889e803f00542a68df9002a153400f81331b2d007e00a85d10bfe182c4f286ff1332335c2db85cd0bbe007a432c7df1bd9007e00f80150a9a100c45988a3074637b44dc87de803f330400ac01b002a0034479801f126a006c00a800d11e6007c4f685a1141e20d47fb903f1366100420385b31b75007e00d80150b76007c6ce85d6803f003400d801511e622e466b4015801a005403982db05aa0b7446f801f11c90056ad4801511a20d5c43285db228e230a432c0730806101426984db13fe131c43285cb12764ffc50c401599ae27cc4cc88c30bb6134c2e7801491870f44039883f0fce0fa416d82d505ba0e8c4b589932956251a00ac01b2086266466b80730c0a100c00a860b0b96132c38790e111863c7c7ad83710e0e0b6ca55897e9187136446148b990663fcc2e585cf1369007ea5588da801b168c00d81ad001a32f441a87912636007c4b888b9151a3f8447f899892e3006c98f8c8112e2557c4d9401f835a006c00680771bba32044f6400d8a9a00342ad8ddc801b007c0068cdb0c9e1bec09b4cc18036156c45c4cbd8b46283e0398403080a283a65dc55b19030d5c546c5a31b7e42044d04a0f8bae176c2db84d3098d28168d8883493e704cc68e49a38746268a4dccff311123f7c64092be936b006c45c892512ea277a4d1c34907d10c56269831493430e9c66849999332006c1ab83511365266600d88b9069622ca4c7c5cb134524b641985da922f0dcc0da48c3925a230c9ff8a0291570f644c748a586ba41ba307c55b193d03262dd8e2281530f6c81e401b8152569c00d40a981920fb40db8d0d00360ee41ec83eb06c60fb40db860f110a201405488ab114902a61f681b70192183c4428805002a003400d83b907b20fac1b180911fd617fc1068db3122e02a403c88c312c316ec63b48ab8b7613ba307c015001a006c1dc83d907d60d8c0488feb0bfe08346d980c91156245c054807911a240fc45940a9834a003400d8feb0bfe0ee41ec83eb06c60834a46860f0806007c00a8c5f1c7e092411885b31c9639049d595890152316248bc01f001a04dc6ee807921ee23ac03b89ca9157258481f894690cb01cc20184050b9e1384263419189c21b82064d4730037006c43283bd0ea6032446f82d928ee236a064c01b07da06dc50289170192134c4cc88ab0bb220d43c8931b032122ae1f681b70192134c00d8865122e28144cc85d5106a1e4498d88ab199e06c46d249998b7606da47fc1091a3921961f681b70036032426985bb10ca237c48885a10bb220d47fb92c911fd263e1ae921c92f3172c2a5497587ae)))) (q (q (ReplayFast.packedGroup 6 0x12c22e8c69048a318a22ec04b048e09446b2440d9abe063c2c9872b0e5a1164a2385852a62103222cc389072e551c206c40d28f2124a206c6072b15101e6a48d5f031e0e441c483eb0e561d643678493220e465217cc04b080e35946bf82f919f5101e68982f705f633f210ac06504c6455a0c7c40d042a101c6af804b031e131c03a827108ba116407784bf199111662fc839b07220b0c22c445d8892115422e86c70d9a34e41cd8391058617e462d84cd0a92368a266c4cd097a142a266c04b07360e241508b650bbe349222ec45d1a89131e2668d5f080e08540c784bb098e0e6c1c882c30bf2012c1c48c6504e2320c15886cd054217ec5b244c79abe08541c484c7238a0d8c04c44cd9abe0854266818f0bf234e436383892bba17ac36690db07ca47141b1809918ca320c2fd87b28a9336242808548899b063c10a84cd1a7234a40c785f9224913362fc804b099a31946318c8718e2186c3288c6f2bfd13362fc804b1ab234a4266861b0c3218546b48d011aed133669c865118de19746a8418f8b1e317c6af82150c0a13342c7832f0bfe063a266c32f0b1a164c431832d06c615142f590da831f357c10a832f0bde145c6ac8d39099a14842f58d17031e15ca2f7c58f0bde0cbc0258d251ab234e4321924722463182302c2150b1e17bc197858d0b2632fc62f85ff1ab20cb4383854b172d17fe22e844920be37a46fb850119d517be025824904aa318a2c7c32f04be02640cb84cd9ab21c5c6a244c789c6436a206c4071a910ade12f882e8437578415b4215881a085401e8f91043511666948c731aa1112e2b88d511a92464464b421b881a085401e858f0896086c12f8081012e065c2ff444b807a16341c894dd0125086e2f78407081a15c4225839b0722086c15582c305821aa406684c50c160a3470c8def1b36186cae5421b880e10342b885ef0896086c22c84cd0c0a1aa430d84c7051a339cae38d9a898f186c59292ef11221e8c4c195c71a51086e2f7858f081a085401e844b0b2e163426384c90d52033410d848f0c1749e4592458f8b1e08522f7c2150b2e163484a8d5f080e103410a803d009617bc305825f057e17bc30b460b807a025c0cb86168bff16142c991988bdf00f41c4858d0b0a17fc04b81970bde471486d45ff8bfe1164302cdfd01e6338a2ffc25f0bfe364422b8d9318b614042a48da28bff15c412f844b07360e4422c82c1099a197c2ef85ff055e337c22b8ce118b61404677871119d917fe006872f0e5a258c30886370bfe337c676845719c2316c3888cee8bff03cc35a45df851a3532285c5970b1a16142c982af19c9116626286d2843716341c8850a842b103422584070096085422c821b1dfa03ec631421b8096177c185824916d609c410d884f109a1ec484e882b0002009c8b58c708437092410d8de50a671914923421b8492086c9238705065e37da22cc04b08b2405c2998efd18c603dc64d45338516341c65744598bca03ec2fd4215881a101c02584590a6617ec10a8d73051a38622fdc04b18c60a3463f4215880e103422c85331a9a179422d804b0c2a0a3410a8d632b8e1b4c2628ccc842b012c0f382150c6e35fc388832f1b0117964638e008a67106c02585df0bca3bf463a8249004e14cc41545e581f6317a2efcdfd01f631ea247c04b0bbe123c6bb45df851a0a2c65c45338f4e40042998d9103ce085431b85de8a670144b09445988961cbc39586330d4d112e025839b07120a7c80b85e4881b101c6a4844b1abe012c2998efd1b8a189c12486bf1c0a116435f8e050bf65784397872b081a381c31886a68bf7012c77e82491b8a00d41cd8389050e0a7c41587b1109e4584af095eb08aa31d401b80670cc9177e70387110bf514ce2258d5f1a661afc299458f80ce18d2299cd510ae2190422682490a6515c60258d2488b311648b0450b81265374870444b9a66101c025850b089618f42c785df0bfe3bf47038571081a57822ffc00d0bbe012c397872d094611342b889ef0da635fc308865d0e2236022efc00d00960e6c1c482a10e5e1cb46b98dfd051a128c5e68977086e1b4cb0486108b1f0034025839b07120a84397872d0c7e18442c78d731bfa0a3425189768b1f079c32186470bbe364425189ee8897101c285804b07360e24150844b0b1e190c32385df0bf6128c5e6828d1b020cbc6b145fb9c120cbc6c845df889a5784af58c5b1c11112e373804b07360e241508407068a16341c88d731bfa0a342518bcd086e112c36987291bd61aa4262886d1ff622249778b268b1f187c025839b07120a842c7843b089a5784af584551dfa231c63a8035049220ac03381970f4e1eac80088590bbe12a46579115006e337c04b916504be36422efc8c716da452412f960f22ca36422c7c61f009615c477e84a3179a0b648d486708ae3187c01a828d26b1142e0258e011aee38643138249089a142c32186471eea0cbc6cd45338c4e142e8588459994a213a203c00d1abe012c397839b0e5a0e2420381e70cb6098430886c9222618b436186cf054211642858d331a9a012c692828d16d62f3412384a3095231d488a8cae8a1701ac299850b1b8a03ec6364533801a1cb439781e70c22184c19785331c02381c70486dd1c0a012c77e81dd07f219f4324884110aa1e9c8ac8c6b195e091c88a8c748a67) (q (ReplayFast.packedGroup 6 0x181c306870e91cb0bc44b181c501a652e447588a711ca229c6638cc9001600741ec902907760edc46e813712ce043c75848eb83ca0bc44b180d3038a52e47598cc719920d1447a88eb12f649d43ce87912a7625b41ec9029077a0eec1db898b11ba259c17a93ca91eb0714a5c896301a6079c19f8ec302aa1c1c4bd450785e20d140f381eb0a0e0cec1ec83df11e754ec4b6450785e20d1428386070c1a1c3c475c70103ce07ac6a3891302aa43946a189628a0f0bc44538345015e07ac0f288eb06a2259c1db83170632141c08486e7219623749be939b131523ae45388e586ae25b246fc28f05163c0a178c2f111be03d40f2828b1c7d237e0058013012602441a288c78cf25252178c345262e0bc40f581e526ee02d41db887785b623ba178c8d7262e231c05a834503ce07ac6a381e511d2237c04788f505e2061c0aa818d1202154c77f82f51dad0bc61d588d3068a079c0f581e521ca52e447080d304f23acc178887691bf235c98b88c7068a54b246dc3d9077640a246bc2d911a3079c0f482dd05a625b44b183db2555231e49f80b511b1230e00c8013001607a42a480c103ce07947468e891d160d7c1b080911c6a08d416d893e83f702240fd826c91731bec90048b3843e41ba451c78f023d227ea51883290fb003c00280c2907b0f74ad647e9995a07223d9c2e506c20c6a3d5c5a7016e566238bcf2b1e421c5c791478d874e223444887910f4606d407589828efb0dbc8d7474389b233a238cc3e300191c462e292588df33e3c26581390d524e5a35ac0931c851ace2a8813d07ae3e0a358c83309dd1a9e2a885d68c870eec2d792530c863f8a34dc5cf0ccb3fec9ed84928cbf15446c7465187a20d5c327d2a51fce2682321d43d0bf2451231ec5bd26fd18d621395868c3f09f405e80dd25d5185e34393d08c270e9c50e4611830a1e341f4460b9fe63f7a302c3d1074652a2006c5c91ede003483f45ff8d52416a2fdc3451341022e1e88d70810b022c04280208bf3028c01f800c8bdf3fec1c090ca8bcb1bec9cf939a8bbf16b42e483c91fc6494c0af8f6f20fe028c00642e382060b8c3c281428b2721ec4428ff30ee221ac0e5458f8b8a46122c6c5bd1f3a1752006c00d1ff9071e00681c68ae300349b64281801a0a022a4c00d26a914e600694b4829700340a542a9801a0aa229ac00d27b1143600692928a17003435844cd801a4e9a263c00d22cd036e00680da894f00349ae44a5801a46ea249c00d1bfd123e0068d2688bb00346ca444b801a1a6a206c00d0d6505660068158880f003499b4403801a1be21cdc00d20b90e5e00691b88617003484342f9801a1842010c00d00410936136867a843700f42358418843301148f1418f831e101c206824d043214341c88397043657a4afa421b80960e5c185866b04360e441379171067108de2d085bb1ae2175c1b9954284330934203866b031e012c1378219031e101c12682370b1a0e441cb8ffb05f22c5444883d70b861e8c0e4813906710be60c78407049a08dc10c858d07223fec2018de7162908660c78407049a08dc206854d0cd6012c39582f904e62e6c1cd8b990b4234a462f8d2500a2186c20193a504310e6e0c78407049a08dc335804b05f209cc066840d18be34b42018c99162a49fc528871f02ea35542828cf687131684ac842f9831e101c1268237081a19ac025839b0e5a0e24395839700c209bc8ab8317170a0be437f863105422dac88a848e873b003443e424d898e142c26384cd031e101c20684930cd60e741c8806508ba0634126844b03aa38b222ec065098e357c0c78407081a19ac22e824d27ba112a126c3910b1a01942668d5f031e10342498597073a1b1c26481d5001a012c1cd83891abe1cbc35f82a10d8e1cb485b84c7031e101c2068493091e2f341268c9688bb0034249804b0e5e0e6c2cb872d0712163429c845d216e1afc36382a10992177c2478bcd0fd20936025824d1b5a3bf46f28e0118ce1914835883c849b012c1c48397094a129c1268db51aee0c6471382f71771117629c84930a9208bc2c7845d0b2614d442785710f62177c8c88ca3211632448f98503194d177e01b8fdc8b2738ac38c8db68b1f11746a885350b1e34e229ac04b248e14d22c7c84d213a450c66445498cd6445c01b844a8a6b359438c8d80898f357c0c78407081a0e241c88cf3098d14366af840d0bd6063c66944cd9abe063c203840d09260e241c884cd0a1a33cc185450d899a142e203866b031e012c13b93851abe10341c4839107d6436c5c5856d14a20d5c69644cd9abe063c206838907220fac86d856d043e0262263c4931a72110469f4493872e218c29a83910cce561419e445d8c861904715424d8c6e18c46e94241a0d6422a11bc04b048208dc6b24241809609341208d62881b101c0c7840c88b31cb42c2872b0b261bfc31b850c881b35143918d2c846f093411b8d84880f35240c78d5f00961cbc1cd872d07121cac2038459288e103436786c90542131c22e8493099a0be4281850b1dfa36b417b8e068a17142c2a4844f1b520bdc6ec45498e562e6c5b586ed051a389a285c04b1ad235dc22784a317291336025839b07120a845c28b670bca113c22184cd051a35a489f8d6c899b374c89f8dee898f0034a9690c2892711740258c6918c617ec6508c8488bb) (ReplayFast.packedGroup 6 0xf441a285c5074e0fa43ef84ed0a8a058448546138dce230a184c4e3220d0b5e1a282730b8a07c419889070c260c24276929505ae07a44d087df20da24dc48292508c270d1413981f11ff204241e889a10c261f7c2ba9276920f062413988778c02002c00e860d081f1bfc09b8ff8831309cc20783610c02183437f85670b8a16ac1ca8ff903124a5411a90e6881f180430689070dfe09cc0f8890d081e230c9be440f83e209cc483890d0c02183437f800b03ca00647fc810927961e644438d990d0e0b6c43b80c305450a3e2d483a703ca0fa4479840f2b321f84147938310ed2436300860d0dfe271c1a583d1074e0fa43f087911ff20424a0f85a71415242e836893691a31e44468490784e6079c2a1838127c524060f481eb1a9e35441cf48ff877e193a459ca0b0b4e0e9c0f481e5036a02bc14f489b86be22ca36fc8a72a75193e0f581e506770c6436f831685af0f441d381eb03ca16a4479934d0c2509ce0f883d10c1a181c38781e703d60b5c1a2834b067e0cec09c827307020f842a1891b13764a947f88d748a8707ac0f2937685af0f4416b864f14290b5e1e883a703d607942d4854311e6184c37386ed021226ec18e831f06be0efc4a982d712f5150e1e8864e83e324341d481f111360d5c1e885431202234e8ee92a48a870f4447f890d03e2226c1ab83a90b8a157c2d584ed07d21f7c83688d3034e05846c5854309862416213818e91ff24340f8889b04ce241a474c701221123663ef8ff3111223920f8c1f106ce0b7446c41f183e224040aa81e703d6439416a88e090e316841adc3a90696368481f41f1921a079c0f581f111a6351c93f814d07c20d84483834311d216842a7887083e30d6c1b081f091eb1684a8b88dda0a255a21adc51706b604e42e083cf121a0ea446e88e906961fa246ec1eb03ca04b418b8381077e237416788a711c117d62b285f491bf237c74c828f051a3a22145c28b23d923ce9fc83e891cb260ca1292ee91b716f42ad88d78b42175a468d3cb118704247fc48b1816a06ba453c1e703d24aaa432c5b51b191f562d0959e8f730acc1588ec88e7f1bb448d45dd847a395a2a4c5491a1d15c60f481eb07725564aa9839e8a93091c1188e6284e7079c009801d03d650040b2424d8b5e56aa11ac6010016119420c41f5a01e268a0cfc3ad293500b60f3800b002607ac0f28019005a07d411a819f0dce09342a4833904e615c418e80c1030e3a3404986790e3e3a5a139c27312ce17740fa823504e6259c0eb81eb12364be42eec2d113211526139819f0dce08d40f283d92af21cfa139c19f046a00b400581e5003203141394453834a1cac1e4902886b7181c0f3860d0e1e0cfa139ce8905ee3a32126c1f5046a54b20cfc23503ea00b40cf83d907c20f7ca5c8381118e181c30081e703ca0d6c126827286b7079c00580130032024c0df80c11d16219474143139d6a03cc787419f918608d40fa822f005a079c00581eb03ca006419d83390a9203047448e8b1d1a067c28285011d0a3a3c74386270b2a1e9c3d790010fe644c42088e91086a217a0cfc02d001600644618549018232540f48c9703ea08d40f581e706760ce41cf8e8d1d160794744822f1d2a0c4c74282f502f2114c0aa85dd033e0d0474891310f6a1ee43d887d523260b6c1ad44539162226c45386fb27ea2332189c3130a1243c47478187006a189c71a845318a244d22a4c1e7046a07ac19d86010c1a1524395890a8a930694300800b03d2004c0f580190a920e7c1e490e8918708d4016800b03d2004c0f581e500323a746a98f291aaa3c1406085070ae2230c1cf81b91db60bd439fc73f12cd230e0f38f1507c20f7ca5c8ec110cb54ec1578996846b002c00c802d03ea0d7c1b18367018a1804306823520861bfc74e886510ef259c376898a90cb180430686ff1d3a1cfc37682db13d11af645886ed119908d6005801d026e3a1411a873f0d7a0b6c45a473f85b626ba35ec10f10ed08d64b388a7021e23720fac1f511a224fa0fac02d03d207ac16c81f5192e325416d894907b20e7c1de83b70469141e0d288da83eb002c00c80c105b207d468c939483eb0b6401681f5192a325c16886070c0218340f5894307be129428383bd2729141e168894307be00b40fa8c97068a141c1ae88c31291141e01681f5046b25144af86010c1a1bfc3768e9c83eb002c00c80c105b24e540d2860103ce002c0f480130c1a07ac0f283d907760d941ae839f01221cac6928d2918be1bfc11a8d55128a1bb44af402d91ae00b405c81f5129d0bc60748e5083eb00b417881e503ea0d8c1458ef683eb00b405c89d505b600b20f8cd1511d100b617888d7127e00b41af836312ce25b41d181f103ea075c489886503ce07a4a4141f591ae24fc016836311e507c61ef953a805b0bc42838963005a0f8448994b901a63ada016c1e705e23c2c0f28ef71a5634b446b893f0c0207ac19d8339205200b43d387b12002213c8988f1d10be10d433c92491e4500b601681f503e2426479282ef0c4a1cfc794450783ca0bc477b81e71e16235c49f81eb05560f7c6ea833b0a0e1ed43d881f50d7a3c92283d131042e3c7432380f510be3c8c23a8e4285e3235c1a282f1127e141c47283df0d7b079c0f494950d7a0b0a472c2f1068a079c0f588e512264cd41f0833b11d7))) (q (ReplayFast.packedGroup 6 0x3a7c01b80f31eb611bc25d8f7922421ed43d886231eea1b2c7b882bf19263d9a42ccf5b097a216239fc73f1ef121660778ec2902318347a680ef0fd73b0c25e87cd81f63d6a39fc4bb1eb51b1625d8f788c1b08c402f873f0c1a1f347278443087a111c7ad8f3d1ece48a474f86c51ef244843da87b10a0248947be47cd8c1a1cfc329805f04621f3479e8035086e3d6c3f587b50f62188c3f7c6cb1ee91fae89091651ef212fc76147cda18a1cfa306c41b0c191cfe7b887cd0e7e47bc63347cd9ee2194c11881ed042210d4224843b088a393c79e8f670e7e00f415f8c6700c21e9c761900122c91cfe7b881ed04223a7c39f8435089210ec2228e4f1e7a3d9c01b82bf10fa4e642d983c50a063f8a36fc61b0dbd1cfe30d8653046246ac36fc84d0ce11af68678ec28d2746b48f4465f8a123df2327c7af0fe64732306c60d1e9918ae2a38519172d1836118912c8317019c0f68211198a11ac7b880950126186c422826f0316016c77944dd865a3bca20ec71f1e55102e2518641089a1864205867d0fd61fbc84e853d10b2204420e86af0d2613741ea85a109a1181e3918f2a8c0303ec72745fb879255d2186c30d2411179607f816b0285177e2f584830ae5177698f90530cbd164e1e885bb1125163e1a580188b0b0e9c3ef87e11fe61e447ef816d036515c617294168a8716fc9dd41f187be07c229ac563117114362d885e487db0e8c1f641018b4e0402283c5bb258108660258218894b069c80944138066104a234c04b244d114e02591e2887f00e4645440f8abe163a191c4530bbd0c4e1ec88a4842b122410a408184be020214fc44108d10a7631590e88503012c8fe426787be0c8a11ac1a7275507c6a0d853483d7172c28641e98422474a0f2c50b0501073e27685610c69039e93e802d9066007644495a2803336e42eb401385d6051c872400b805a08d40058267077255643438019003a141c2c28013135a26444cf83af0b4a1ce44428805250225844d3401da28e00660f481e507720a7c05795590d0e00644d68cab11c100661dc955900270f64073400b846a00b40f481e5001655641518fe9078e0f14057801d003227a400988ee8033007405782d503e226b4009c5a928ae348a005c235005a00640e783810796079434381e70016004c35182d5135a267c1d485a50e720b7444389430fce0fa41a2826d292a19e41a580930a8626420e7c68705aa07ac0f4804d05ae267c0e7829d073e0f1447042d78e56530214ec9ad016e32aa0e7c18f07a20b544d683a90b4a0b7439c8943110e19e43f3952b2929006611a802d132e0b5c14e840f04ce27a44ea801901cf1a1c026902903ce34a46af82b10d7e240200cc00b002622d44cb82d31292177404985a503ce00641e5831301ce073c27090ef13c2136478782b120f50c4e0f3843f13c2139418982af05623b1435f8ebe887f136483d82b105661ee43668ec6881f099c14e899713aa0b4c4a483671292180430681e518ae52542a1808f0d961b244d786ff139a135c7d342d7805a07a40f2829f005a1a1c21f89d4846b00b420782d7046a079c00581e903ca1294aac82a307020f1486382c0894b099c4f481e703d2079434389d50b4a10fc14f943b094a21ec7f9888911ca418c49044a583d6079439c8733075e1b9c9a289ae887f099c4f485a507420f1439c949911dd08d601681e7015208d42b88e0285af103c01681e903ca0b5c0d684a5087e27a445a85930f32221c6cc86871fd2522c4d745938b5207a40f28d23239602bc80e89ae887f079c00581e903ca0ee421f90c7053d0b5e01681e705ae1ae405442d7881e00b40058013116a23bc1e2955913aa0b5c2c989490bba09ac04984e123021afca5545dd83ce079413886790d961b244e6807b09ae39f22c9c1e70016004c11780790122164c11887cd0d9239922c9c1e703ca396c72986c90bb90b5e2fd800b0026164c117809105ad17ee0f3800b002607941a28593045e08e412282510122394a2c9c00b0026315c4a488c70125103e207802c894b0794139440f894a06b420744a58c0e18040f381e90c1a07ac13381f1034a0f14aac83df058612942b8c6bf1abd103e0f281e928760a7c1c088a6872b23646f6434380b644848868f6c85af079c0f295ba84cf099c1e485b500324c443519558854f169c26c939d051f16ec9944273878e2172133d43b005a07a40f283c70d460a9a11ac3db0ae1076eab2810483130eb467c401d935e07c400e89c1138e076c0f381eb046a0f8413386bd029a0d0c38088eb03121f7c444957a84cf00744e08267138d08d60f8801d1382271c0ed85a3046a00744e081f1138e076c39f83cf051d08d638a87210115076e2d1889503b64df4a8b887b110a221c7f988050fce55a44dd818912360f3c2de88db03963f7c02a80ff0b2506260f381eb07c205842fd8338803b09cc2af81f1046a0b5c00e89070c9e0e0436f401d831209cc300800b003a183420782d7046a23fc0f842d7831207c446683d106ae0e5416b83a707d21f843c888b285af0f4416b898a872b09cc0c48877077e262c0c488cd06ae0f440f882d79f1a282a11ac18904e61804005801d0c1a103c13982d70e0217142d584ed0b1e439c11a909307290b5e0f8827305ae0f441a283a707d223cc3f086e711a10b5e16b827303e2) (q (ReplayFast.packedGroup 6 0x3bcc82a8873030e024a014c0271ee2009479e864f2115009e0138f1703e60124727805d24063d3401480271e2e009479e804f24460fcc0ba8edc809f013c79541758f8a3df2027c0491c9e01749018f4d0052009c78b8f7f0d863de411c91c6805301740248e4f004a3cf421a804f1ece10e47a6802926463c1a02ec0491c9e009c1238f16809f013c0148f07004e0124727920b067d013e0138f1703e60124727843504d6065c0138f17004a3cf4317803b08e219ec04b8f4d0caa018421b8f791d863d6c42387ee805307dc013c0251e7a009c1318e4f005210f422788591e9900a602e8edd004e097478382631c9e098479581e701ea3a7c02787790f6200a4108404f81de013c0e64029804a3cf4013825d1e0e098c727802904c23cac3bb87ee80bb009479e802704c6393c1308f2b04ba3c1c11782150f5e1dec0778ec304b210f4710402784323c1c0f4817500ba393c0128f3d004e3b7401980ef1d8612f47a6843d00a61ea43f7421980ba393c6ab80f501de3a7c761804100d6114a10ac24b0b2907a602e821082eb017472780271dba05d40b484dd1e55017602e8e9f03d203ac76141e980ba3a7c0128f3d1aae0a047838627004e3b7443c8f7901f23d6c3658f750952456442d87f3082501760128f3d1aae0a04783862700ca266c1ef80271dba00dc10c81e910f20ae424791d71f1602447a684350912051c7b38ef300ba085210cc4871b4d07a601b806513360f7c0138f5b03d21ae41cb42158a32212a0f4c037004a3cf46ab82811e0e01940138edd065a3cac9268f4d086e09148fa4027804e145c0248e4f042a46547b3843f0a31012602487cc804f009c024c6cf1efd009e0128f3d004e488c7838627006a0cb477987cd1c9e020421a84751e9a01748ec841e804f01247618027051901260138e4f1e56009479e8d5700d621e410c8f7904a23c1c07d8f5b097a1b2c7a68f75087a014c3258c6b213e108a013c43f00ca266c1ef8d5705023c1c01c8f2b03ce009479e833d05d600840138435090e3d6c0798ec301463a7c12287f6804f00e47c54025804e393c0248f71004a44f478b4025804a01247b880271c9e120414885151de6062c783922303d23caa148c0491ee2009c727824784d207ce0c58f06804f00940248f710a06009c78392231ece3cac28487211ef9009e012804700923dc401392151e99009e12380250a063d9c22380530836009c0f98ef30a3205c414841f383163c5c01285031ece0cb479581f30cbd07de0c58f1683e718940138acb05ee092c0fb41cd9de617e47614049804a14247be804900a31c747b340498a06009602881f31e0e01240e68ec3004a3dc415f847f0a023df49c38265083905de117825302ed0b7e7b382df0c0d0afe0128f7100a23d9c0f98f07057e0b7e1f9829e857f0afc7b8429f8e3a3df2028c1cd1d86014412ccf4d097a08463e68e4e80a3393c3e680251ee211241088f1700a2095476e81f31e0e073476182591ef21b047ba8ca910a203d416f425980a2012442280f50c2a3a7c7ba829b21b908460128f7104aa3b740f98f0704223dd430a82591ef2190414f8f4d0892014c33880fb01ea21447ad82df9d3e1dec92291691ecd0a7e0e687ea84b308447ba80251ee207cc78381cd1d863b7443c82591e56229c12a84490c8a1d74710421b8d7e3dfa108c0251ee207cc78387cd009231547b3871d0e463df47958259061907ce0e68ec3004a3dc476e8031049207cc108884f0f62319c4158e9f050e010c86e42119c9e3dc4124821b04223d3210dce4f1ee2092410d84c505bd086e22d84bd1eb50846224853283e7062c78b8f71049200f40f987b1109e086c14f8f4d0c8a08449238f2b086a097c9c3429f898a12f4369421b8492186c3198d011eb647a410d8f4c83e70924633882b239e3a7a0e6c0251ee20734783861b049207cc0778e4f08d611ec7a68f5b053e448c8f442df9ef2190492342118c8a491c222821083e7073478380251ee20a340758e9f007a062c78b91332b9a18dc0f941cd8c7601240128f711aae03bc72782df04b601940e688671e9a198402c8f79209e10d48b580eb0ff63a7c8ad8c8910ae3dd216fc0ef1c9e00947b88f17219e1eec3fe8c531e9a0a7c7ad847b209d0afe3038f66851b03bc7274025804a3d6c9148e9f218a0a32012c025046303cc7614025804a018472780fb1eb648a407a8e9e804b08c4783802508fa3d9a0bbc82f1e5500961188f0702ee00947a6417780924852012c2311e0e43147278d5708d23c5c11d8edd02ee00940288447225d08c60c58f1704623d6c91484791d3e03d47278263007a4e1a146c0f51c9d08c60c58f17227a18020f9c1f31e5508467b3850103e71c7c7be4187830e3b720c5c85d1e7a2044727860d1e9a08c476184c51ef207cc7ad8cc51ee200f4235806703da084415f818b08ae3d9a118c1f301e63d6a0f9c8111c9e18347a6885d1e7a33147b8861b046212ec6808f791eea0ac4146867d10ee3b0c86787b50f6e133c3d887c722921a5431181f305be169401888ca90bb217476188111c9e08c44498f5b01f23a7c01b88952455229e2628f4c912b2174761860d1e9a1e9c8008895114b13147bc4895846237ca449c85d1d8621de30684bd1e99217601a860d1e9a20447278067046207b4108805701d6) (ReplayFast.packedGroup 6 0xaa64168072853f097414dd05303110a662d28960852f0ff41ff87da84f70784144827a852b0f7c98742918aee15d43838522851b40840d7428b879216d499c409d8de6079c0fb802e812f025c04e428187be0d8c987426387b2375498a821f07261c04a4f82c284c30f441d495a90b420fa438d872124de55ea12ec59f12c1096e1e4954a84b3041460c41c1804204dc05e81c084ab0f14865425181324ed2125c6310d06062a005c00b0d35092600585f8810b002c042424780161c62006c00b0019091600586648483002c32141b7801606da0efc00b03bd08f6005839c838f002c0e341e58016079211cc00b0a71052e005814a846b002c15441eb801607aa118c00b0a1508b600584cc8443002c11a421b8016131a06dc00b01b5086600584a6842b002c24942118016112a0fbc00b08190566005815883e7002c20341e98016100a0f3c00b07350776005845c839b002c185418b80160be2010c00b0041061e343937482ef15fc83f41758aae56a208ac3b929c904360f78302813b384c74740979c1a384c64e4081869e43ca028c8891fe6170c02881c880bb1c1c012405ba4de568a029c1392805014695a8de6809f13b42af854480933b141788ea0806b449c6b7402f84425352014caa927ea2d5a013c275007609ba012c02f004e3dc40128f3d00521154727843b1e9a019c2288f67086a025a017c0271ee2009479e802908aa393c2268f5b08763d3425d8f79086a014c033802f1e0e00d43da87b7099e456c7bf86cd1eea19f48ac8e9f1b4e096c89c8f16806b009c7b880251e7a00a422a8e4f089a3d6c21d8f4d005e3c1c25d84511ece10d401a85371de60d0cae28f16806b009c7b880251e7a00a42268f5b08763d3421a88631e2e12f435e402f80923cac01480251e7a009c7b8844d1eb610ec7a684511ece115472783f903ba00d4027818d03263bcc76e80ff21160bd43d387ad0f0204540d684bd1d8600bc02a8e9f0eb600dc04e80c2809f00a421a80251e7a009c7b8843b1e9a1154727806727ba3a7c017c0271ee2009479e8029089a3d6c21d802f1e9901260138f71004a3cf401484551c9e11347ad843b1e9a019c2288f67086a065c9ee8e9f005f03ac02d4029804a3cf40178e4f004e3dc4014884d213a03bc7618049097e12f47bc8f4d0c8236c2024c02f042100ce4b2907e805300cc7b38051004e3dc40128f3d005e393c01486190ce219147a6846d0f9900ce02880271ee2009479e91611ef2009c012802f0052153424a84bb092100be01480271ee200bc78b818b1e0e00cc7ad848505bd00ce0198f75005e3c5c0c58f07004e3dc43238051004a3cf483a90af1d3e3b0c14d91148067009c7b8802f1e2e191c0288029004a3cf430c86712b8e213c4268ec320aa46ac7a6846f1eb6423c0008845114900be0288029004e3dc40128f3d1aae0194017863f0c8a3d3423784731eb63d9c02780331eea128c3408f0704b6219c31c829e8067009c7b8802f0c82086c7bc402f804a3cf402880271ee231e40138f71004a3cf40178033006a3a7c76e8f0704b648e46448f7d1eea012420e405180ba0144727405d804e09547b84051804e3dc404080511eea017478b822f004e3dc46ab8d590076493c14c829504a63164795405d804e08f47b84051845e009c7b880251e7a095411e824904a6393c78b8f071e56012474f80eb12823b0c43c8f7880930fcc7be8029004e3dc46ab8d59052e0aec7bc80491e9a11cc0284049804e3dc401480491eb612140284049804e3dc4012840b1e7900a60148e4f004a3cf40138f712c2a012202dc4bd1d85014e0138f710c821b12024c84f0ff21de40128f3d0052393c0138f710c3209548b080ef1ef23b0c2628f4d19b2014c32291e91ece108c9198f5b0a2e059c2b985eb1efd00a60128f3d004e3dc430c83f900923c5c032805b1e9a191402e81750052252c8ab8edd006605dc3fc884f23d245847ad8f791b4e198443c8f7f1d3e08b476185eb00b2027c21185170ae64ba40cb818d08222aec90387f5021a2e120bbc0251e7a05d40248f1700ca00a48ab8edd0066009c6468f70805305d40248f17004e3dc412d8f0704be3cac38f8f7d0052141476e4175804e3dc40248f171ece05d412f860682eb3d9c027805d004e3dc402d862b23fe181a02ec0271ee20174040c2491e0d01760248f1700ca009c7b880250076094c0bb8f2b07e60204288405b80923c5c03280271ee2016c02e8097849205dc01d8f0680bb012478b805d2b8a3c1a02ec05b00923c5c032809722ae3b7418388630a6e017474f8037056e3cac903921e812f012478b825b1e0e017474f80971eb605d47bc84c5046105d60138f71004a3cf432091d10461025e0248f1704b63c1c12f8f2b00b601940138f71004a3cf425d8f79229a45841208edc80bb009c7b880251e7a46443fb873e80b73d9c02d80491e2e097c79580270e463dc202dcf67009e012478b886300ca514c04b404f804e3dc40128f3d006e00ec74f828b1e0d01260138f71047a01247a6804f20763b0a027c0271ee2009479e861900923d346378f79009e12fc7ad404f804e3dc40128f3d0c321a4a024c04f00923b0a027c0251e7a009c7b88619215e015c7ad88450d890126033818b1e0e00ec0138f71004a3cf430c84c51ef221148b0805b109e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0c1224213838610740e28212883b070c03f844b1211070e1228fe5094e04a497a81c30b7211841fc83fd083a275c26c85d3210620d44b7880d078a4bfc256441d8b720ffc1fd88d708a620cc41a88191fee53ac38a951683874bd409484a708c201fc503807f13c616cc0e1841d0d2241844c244b18696270a20ec3f907fa1074a6541c380fe02bc05c81c3078a2612253ca0d025201fc50d859f0b7213641fc83fd094e175441a880d095a02e44c683c50375129e03f8a1b0b3e16e426c83f907fa02bc253446180fe16842d28a06883f0fe41fe841e85eb0fe41fe8915083e24aa0e8c3e304320742122c24500fe232417a859f1181108e1ff83fd03464702122c423027a091446a83e126bd114e1ff83fd0bae12c4419837510110916211813d048a11842298139124612fe1f091d48977168446e903e89630ffc1fe801906f64702230c3bb21a604f4230892b0b3e0bd2230c13908c2467a253c5d71bae12b2230c23d00da0fe41fd8f2f0a063d0a22fc5091e65108e122845f08460fec1ff85b90a4a413441b85d70b4211842538939079627aa253c3fb07fe16e4292904d106e175c2cf892b0b720fec1ff8525209a20dc2eb859f08fa275a251c6e709031c1c251447d87920c32230c2450b720fec1ff8525209a20dc6a585d688bf0fec1ff85b90a4a413441b85d70897167c47e442387f60ffc2dc852510461e946ba424580fe0914484429183ce06f2122c5bf00fe0fec1228933034604f4148842288170f24201c3e100150f2e1dd830d87ba002a122c5cf00fe0bdc4f182db130a0f141f0824485ef0eec1ee824482ef0f740bb91a085eb12ec1bd844a842723540d184ba80ff12c417b83f905ea100c10989f525ea451c462847d137a0d441868a170dda0f6403f895506470d8c6fa407f87f20fec03f866f08c2129c394430da0961d5488d88f9202e3efa109c2f508060c8c109830d05ee4bd48a383cb0816154c1ff83fb0e0e120429183d71032228448e886d06a24bca205c92727fe22ea1e5d04b05ee0fe41e587552236405c79f43cb93fa0f2c49c44038646084c25882f711ee240c46a83cb87ae1202191c21305ea0c34258943d048204e4481840b209a223c0eb93d311c50bd610984b105ea0bdc1ff83fb139e277447885530b7e1c1c291881910da100c49191471362117c1e5832313d649fc37688b709470d44392445f85ea12c44ee82f70902273a201c4b105ea27742df83ff07f60bdc4e785530e0e148c826888f1bcd0c3625885bf0b86240c120892e84270bd410989d7061a100c10981a107f6117c2a984bb052224aa22fc2f7042627c2186c4030b7e06b40d082f7287a04e425f840b0b3a16a440f8803061a15342b6883d13fa233c22f84d31af10c362e4830c8807128c109c1a10b4e133420181a10b4e131c2d585c904261d5c2f844cd898e0bdc1ff83fd0b7e12ec25f87db0aa604e4446943d2b46249a263c4b105ea0bdc4e789dd0aa612ea25fc3ff07fa16fc40e840a89770ffc1fd83fd0b7e1c1c414440389620bdc4fa8403125d084e2a685a7034212c417b943d027212ec4fa883d09ae084c50b44bb8b7e108a258c55f0961100e26b85c30b4e100a258c2f5096212ec99a8922897712c417a89d709620bd42e2847513d6170c0d182f7139e0ffc1fe85a51012202c26b85a505ea0fe41fe84ab095a1a44057896f0f2e02dc478421387f20ff4109440387f20ffc1fe81a1016e100a258c75725b112a6380804e894f1f7443a44938b5a1d542f8430d8b3a17c417a830d0eaa23c42d389d6861b0c3448785a71419108e1ff83fb08450bd624982f507a21204251c30914010a9688191e5054a4ba224ac07b0c21124e17b82f513e1123e7fb87912796184c80444898ea2032a027c5c5009d0fce1f9851d1bcd121e0c7859a85eb138c17a85f68903154c225447d8aa615744624247878a1e5c05e8fe3017e091a23ac5ad0ea217c222fc3f907f601ec22f44698b86202217ac54d05ea12042af847d08ea0f841ab846907a2121c1919147142e26f40fac5a503ea40fa243c3d10f56240a240c54d0ace49fc23ec453125d11ee3ef840685eb170c2a6856d0abe11d417a835708f24c0c50b447983460ffc1fe85a5261a0e6a23ac453118911c634386e70bf50bd62e082f507ea563a237c119029511ae2d783c50f2e02f47f180bf07c20032234c55508a511761248fe2882b105499d445786ae1eaa229c3d108970ffc1fd8707254a16fc4104417884e561c9a38f8f09e213cc36192e10462105c06d4423852e206c292441fa5921a4420ec883101e12c2209c791203d10463ab948c881b17242d785f288170ffc1fd87070a59101e1ab89a08807204c25643f383460ffc1fe857d0f4a0722185c30b019a072c64c87a30e022244a0784df073b109c3f686e0872f0fec2aa8291072d0e6e1d48dec872f068c1ff83fd0b8215543ed881b05e90d0e0d183ff07fa20243ed887b111a4ec43898de681db068c1ff83fd0afa1e943cc81cb01da06d219ec42712050c362d485a511f90c2e21386f885f30ea49d887151bd90bde2d5856b2b550a46148904d111e568a17ac3ff07f604f429242f18b9a4a520fec1fd0cee09da16fd39b0df64d3a15fc27d07060bac15090270082008215dc3df043e0b0c1ca8393068a4be215bd5131899) (ReplayFast.packedGroup 6 0xd2c4999421297e1aa49b541c7843e01fc0df89e301460e9c97c839505ca12c20dfc07f014606fc2d38a06837f0ff41ff807f014606840df88090f1e04144e18189140d06fe03f80a30b6e170c2df89331422424446481051386472c08787930f160d449c689f90ac2109c0b09294824313c437240e98e261cda051c0e900fe24240d280a30a9a04840e38933067a1cac2da83c922224b2c0df86f3119215542ae8a1113f213b42e6859b049610a40b082f0867b03a403f8a1b1212028c19e8a110e0e15542df88c9037e0e841e283c113c626144e192bf0dda22345038ff722950cf6074807f038e4cd449941c781d201fc05185c3038e232419e8a1b07420d0c4f1433d81d201fc0e3833d11910d0e2308342838f01fc07481c7073a286a0e3c07f01d20484051890922221bcc9658555142213b42ae89f90a9a07cc3869108824303a403f812107e62842090c07f01d2048449981c7143624241cb84f287e701fc0748909038e286c1e485b50e560694051854d02be43640df88c90aba27e486f85cb084e127c94a81630041048603f80e91212071c50d83c9014615340df88c90aaa1574508812113f1071e074807f1212028c3988759074223242aa8a11038e0e7603f80e91212451c4e18461073a4a8a1d0c0e900fe4bd4484439d83460ffc1fe8468810702249a08083004106e60dc813103a6092410a806d05e10cf67f2890881d303a41ce80a30a9a155c2a788f712060cf427681552b0d0e7607480a30ab6227214bd3272419070e217958681d303a4051854d0b760e740e1855b119e28342cf92f513d6440c8f284ed07fe0ff48a3906113920cac87e834b220a24e40d1930d1bd9070e7f280a30ab6155c074839d0a9a22ec0e188a10243048498341c38146155c2ad88bb09da16ec2a681a307ae23042cf8297111a070a1cec37d0ab6153c7f288c486fb153c50b40e9814603a42a7837c85eb0ffc1fe81a324da0bd21c8c5b304a90df62ad88c5083e280217ac3d707e503a607485bb0b420ffc1fe81bf20c24ba48818381074202bc37393310e6e21ec40481a305e903a6051855b01d10dd644682138e9a1d3c38086a9073904862e684ed024204c40e980ab02b2008421582f083a7173427685b3034a074c7fd85ef02b20e448b141c391d21d32074c5bb0b420fe41ff83fb07fa230426c8299106620d4404880d1fee34bc6ad8d351a7612b496484650d9a02bc454904f0545028e0e1821301d20df42d0844b01460dd499a841d11410dd62dd837486f713644eb43758b420ffc1fe91c10ac63502051c44b0b4216ec1fc83ff07f60ff420e837b2382175c1ba88351fee1cdc6978d411a6a119c8a3904f1a42140c0518cf505f6247222fc5b309da129a1bdc5a1089616ec1ff83fd23820dec6b887012b5216842eb8839100613b41fc83fb0ab213744e7444b8b4216ec22544539ac2175a20fc5a120c24ba4057841f12f9112e2eb88351fee40fc225437d8386084c0748453142e117c4628a010b761364983810902660df44de445388a6271423844798dce3352238c21308a6091449c8a0d01d2167c20e445388be03a42dd847113d6233c506859f08a511c622f80e9042611e423883d10b760fe41ff83fd0a1614342cf85d3106620d4404880d09561a1c2fd85090a0a371a286c8c10bb620fc26687e7134626da285c3d1021216d439581a509b2230427684cd136e0d244d187df0fc622243c5957b03021c0409c85cb21be152c24f842f03cd114e1ab845288e3117c23c810901d216ec10988b713ae136426689b106fb0d442cf83f907fe0ff42e98833106a20243e8880d06ea0df42558471060111e6983821288bf11e407482130386117c09485bb07fe0ff498389eb2122468449c85830b3a068c1eb8a0d0fb6223441a874f0ba61aa426984d50dc227f223cc3e50426070c22f8129260e01fc2b193de88bf3f9450b40e98426070c07441c7848a24ca074c07f142203a40e3847911920d5c1a8845f13c511e6074807f25ea133425889e2838f01fc50d807f142203a40e392f511920d4422fcfeb1385071e03f8a1101d2278c0e389330b9a117c8a389c288bf01fc1a490051191071e0e387df10f6170c0d18461052e223417c92be838f170c0d183ff07fa118440440e980fe4cd449985c301d2278c0e38a1b08f2281a0e3c07f01d2278c99a8933038e1f8c3c587df1fe6260c066850b07f24c1c282845e8a1701fc26785fb2222440c08486cd1192061403a8684838f01fc6f6949d074a03c64e1955f130903a603f80e925ea2322074d2d700fe4cd44998109038e068c2e182970f3a260c1fe83ff10121e240c2880b00fe0fe407480f1095a281a0e3c07f0b6606941fc83fb08c2286c39585cb21be127c0f38163085e4a542818f2e814717341fc83fb0b0e0f74ade80a320fe071c0218f330a6e3cba279cfe5119113762b09108899f21942da939f0bf51336099850d10c9131e2e6858707ba410c983824920fd129e2b0850e8897451c4de442382c20554450441d87fe0ff40d185bd238109162e682f6842701fc484844b042623c403f89090b76070c48183f907fe0fec1fe91c10bae068c41c88d51006424444e855911ee0cf42708de309b223f2109c07f121216ec21188d50386240c229821306ae2272109c5cd2009070e0e1821311aa)) (q (ReplayFast.packedGroup 6 0x1f64404417f876e156c1ae82e51156387409c956500ea05fc0c1810906b20c5c0fc8abe8a2b16ec28a8add26562ec228ac5a10b76176441a87910a2a4cac80f8bd48a2b0b44567450f89b2312a258c5bb15360da41ee8feb184a388c584800b8776002a1b4c36909622a645af8c37020a308c1a48c4f07520f3c2e182d52842268c60286a90fbe3fcc4c180cd26320b745d1450d84fa528a258c50f0a1a0da425885150b2a0b6c53085c185ba52b452945958a1a0da425885150a1e16ec2e0859511b517062d083ff0bb116564198ff301e6260a287c3690962143428a82ab0b2a2f1c13e94b10a1d16de14c8c308b2b2a144ed85a10aff236c2acc07f076620cc41a88891fee1564977457d80fe0ecc1eb85a10bb241ec419883511123fdc2accde72b3e1ce436e86490c3a1a2c4214515969614542ac82dd163115662d08b5909b255b435494aa8a2b0b6c594450d96c20da42588c390a1a2f74a5682dd1749143616d8c38896312c42868515150a149616a8a6e8a2b1454292863d05aa3fcc287c50f186114562d0851517e22b74200c4010a4703ac07c95068a2b18f416a879d15e61e44288c3b519f230c2286cb4b05aa2cd2285c2db2a1912c62918b6086d30da462784b107b6313c5af81051846142c13e94a310f61442285cbdb16be51bc16c8ba289e70414a268c228963145460243698a1a12c41ed8369153613cc51783bb0a15143e41982988a17142c7f988892946239414185b30452079c7f144f3a8b229842508a9286d30f6c1b4827d0a1e227c46d436986d20f6c279827d0afa51642ac457d8b7a2c242d194a30d6113ce29b85bd0ab213cc2b3c55b265915662d088db106a3fac7fb8539a07e2ba229bcbdd28de0b645d24533a06e20d2286c4b10a1a2a6c53792cd1fe620cc296c299152514962d088db106a3fdc8a384dc8a1b12c428684b10a47301c9668ff31066097462544b18b76290c7f584b08a3b40fc5c34515820a308c5af92cd0f3a3fdc288d03f0b4a3122287c3db04fa2d8462594a310660972286c5a111b620cc41a8ff311123fdc9668d751bce40fc09c870111562f9a285c83304ba2a4a279cbdd09e6236c1ae84f1a8b620ca1b4c36928de13c41ae857089e313cc16c8ba5170e55cc27844f397ba2ef42d084f19ac2236a1b4c5bb16c22ca425884f10ab616841b485d7106a3fdc17290e30dce1f52278cb2905b22c6226ed03f17cd12c65b08b410ab6168422944ab89562ec416c8b7c89570b441698b6e894f2ca41688b3488e34c1c124904288d3084415f42ff85fe1d32230c0bd08dd0c8e1ec8322889716d46d74429815e219219dc3bf03f20b9419d442387ba173c12d8ffa883f0d5c00c41878b420e240c39078883b1f8413043ffa10209821fec5d907f720fc3f3949c87f31f7c419887b07d2235c390951687e70d741db82e51bbe03b2106c34b0729081e81380410c7252b41064035840e497c01a43a185ca0d7c97c439d84fa0f7c15e93bf25ca380c1158210872f0f5c7c69057068a0df6a2d878e86f70f7c16343759fe6222419ec21f11c903c67f98d7501e2260a17ac75716f5071ea5192a282871d5494b411386ba50ba078c07f0dda0154a45902526fa221407f81130ee2050c691875f0f0903b63ce888d1bce35d4051c701027222aa03fc0a300fe168c0d083ff07fa16ec99e91c1106a176419e80f1038e0bd41eb8375274626f41d680ec86eb0ffc1fe807f01464cf444681c71bce1c043ce8d7502724bbc2dd85a3106a17644c180cd0d52134c0d091c1052f153414b41c7867a071c051807f07fe0ff499e883506ea424412e892a86eb01fc2dd80a30b460ffc1fe933d106a1764ab484d9140103c619e81c700fe16ec05185a307fe0ff499e88350bb206848e08807110a03c43cc837b06ea42441be83b51a464d94ab48a0086f701fc2dd80a30b460ffc1fe933d106a176426981a12382153440388850f3a223497789831aea379c35480cd02721c0414b834306f90dd603f85bb0146168c1ff83fd267a20d42ec81a1100e2214078879912720ed4691936512550d0e3899008867b0d0c051807f0b460ffc1fe933d106a55a4462833d07ae0f5445084231b9a22ba19ec343014601fc2d183ff07fa06842dd91c10aae22ec99e88352ad20cf4462434380fe16ec05185a307fe0ff40d0855b23810cf62ec84d30a9a0dd20e3c07f0b76028c2d183ff07fa4cf441a85d906f601fc2dd80a30b460ffc1fe933d034247043f0888d074e0f44abd871b07d106fe1de823881e3028c03f85a303420ffc1fe85bb0af901fe03f8a07014601fc0df89e3038e23240788a1b0c0a04144e140f18146169c03f81bf13c6071c46480f10f221f8419e898501761a2219ec07f037e278c0e388c907a2557c4d189c281e3028c2d3807f038e23248e5905701e1092e27694d0838f01fc0df89e3038e170c2df893314224e4c16a89a8838f01fc0df89e301460f440e3834513421f7c44492bf254a1c04a298a10838f01fc0df89e30146071c4ad835504960cf43ef89a0867b01fc49981bf13c6059c1e88889257e4a943808a1108464472125c07f037e278c0e3895b06aa028c1d383d10fd2268409c87df11124afc952870128a228420e3c07f038e26a403f81bf05aa278a0e3c07f037e278c05183a707be087c08289c3038e) (q (ReplayFast.packedGroup 6 0xb5456e8c0502162ffa0c3cc370a222bca0a2c1d7030d00ce1f1827d078a14e401981d1043208d42c58ffa8067051408c8032830f002c285818705aa41845d841878a16061c005462b86ca3e12287cb090b464cbc3c888350b76143c2ec41dd83ba14e400886298d7207c2312c3ad0369188ea5888328c3b18f47f988330b7a1d0a308c0c704823a822e0d27f001516de09683bf0f65104e5a592cd1862104c3ce45818b5e171c271928e810719dc04193428a730f14a6f414ba0c2002a083c0bd0b02052c11a81068a6f569c005451d89b214745e3847b0b7a075c5a5451d89b216849de8b4b0b7a176441a87911fee407c81f8af3181e06941e2839c88f716842ec90512591091e1ea85a101a6091c31e434389b64caa13dd37f226e4cba123cc990f3a1b6c7fb83428483090405c80b7159d09065ea80b51601061e8308bc682ff16f43b9863c8217407c3c888350531002e085817f1872002c5b082db05aa0b745ee8c07295a2e92005c10b153605fc61c8c4b00160b6c16a8bdd180e091c2db8b0882ff042c6258a9b001605fc5b0818705ea2c242d387570a6e0f6c13e94a30f1e472c70e8c24830f301c16882d30eae2f745d283b928ed05fe0858c4b001609041ee8b09016e1d5c29c410b830e042c0bf8a4305b6298416a85c114dd061e085827b030e075c1d482db05ba2ca45b786b90575115e396907084f7042c13d818707a209f428e82dd08ae1874580861108f5187613e83df295a528c55f878f2739115e5ac84571559147616e851d0b4a2d64a568b9c8a3b1ae41e281a504fa184c1ef839d295a528c43d851c8c2752ac58c4611a9622d6213dc1d7030d091e2d7824680ff01fc13d460d80fe21aa303c07f22bd000e03f80028c0301fc40a45f980fe20922eac07f102d173603f8840882301fc3b341878016042c20882db030d104620883ff0b6f4e743c887e1080d104620883a905aa2b745ff8b350b4a0d5c6f687e11fee1374a6593b102661a1c373923105ba2df2208c2d5082112c61e783cd166910462358adc821710440858a8500162a4c17a8a2f03ae290ca2c84a114c110460858a85001629bc9438a2f15260c4c52183dd08220b445304313a7da407a085c10b062612c2192c3db077209f4192918a86270c4c00587570b6e1734a4592e31839173600583130b6e407c3cc88870eae138c35c929f0da916de2db87572916387460e45b78eae407c3c787991fe6221c2db85cd0b52387496684dc8b9b407c3cc8887204a38745a045b7816e1d5c1ee8539a91a031c3ab8ea0812f025c706431380162c041898aad0b4a1d5c27185b715ba0f6c35c86d70daa18a470e853910f646d4a5145b786262ab42e183d70b4a1d5c966879d0f463fdc448874f0d521b543438739075e387457443138eae0f74a468acf05a20c4a258c10b15e612c46188b4b203e12843c78bc71fe616dc8328bf08b6f4b345a544b195e630c480f80b709421e646558bc7110e1a1c80486e7277a2fc425883bf05a62e3c91881f9279d042e005928702150da603d82b381a6260c3d080fc8217042c1598b4b18621ae41b48bc7259221ec7f988891aea260c6f38139019a1c04a38859585b22e3a1b4cb4b186216940d283c504fa52c443d903f073a303a159c00b021630c42718bf11696034c2d285c7259a32643ce87a30e061c147fb8891207e4bbc35582b309ae43bc61542b380fe303c17282d1178e16944ed82d3171e0d7c0fc91c91dfa1b9c399868d0ed5042e0eb800b04822fc4120846b05a22f1a005c3690016042c1598c37277a107228ac5a923950ace085800b0566301220ec2db17b50ace16a8c368217002c1b4841d0a2a0da4159810a8acf0b6c5ea452d89b20ffe16a8bfe85670b6c15993bd05ba1d8c10f8b6e85670b545ff83ff0531042e28a85a100160da408593bd18622f1c26c92c90d2202e44418885101e201441d84ae8217002c5f88515021616846188299106a3fdc159903f181d0ace1ea8c310532168426c907b10721dfc35482d305662e3c29693b701f914b603a807b03b6484c615451586d2002c61c82d5180e4ef416d8bdc8217002c1b4810b083b2a140bfc2d503ae29ba085c10b00160da420e817e8963522c607441d8962075c28882d505ba2df43028be703f24e0c20e45118a221e4441a85b689632bcc16a831383ae2b720bfc17f03ae02c40d0cbc7030f0b545d8417f95e60b6c567410b80160da461c8b090b462a6c0d383d105b6067c5ee8c25077e0b5460383e304fa47dc97281f705ba40f45d2822303f208448f8400b86d2002c62783cb15322c1c2d481052886308a005c00b03ae0da2058c5bb0acd002e2588369016212c41b483dd0216002c517410b8b4214b441a87911fee4f2c81f9009021211e453d40b1879616ec05884d309b2136c085817f030e522c60e41878b4214e42ad876c82ff16840bf8bff076a16841ea8c3d0ab64e940c387010ce619e4455936f062505fe2dd8add0ab64e942eb8701106e1e2c0bf410b8b762c042b38bd4816316ec2d085d9106a1e447fb80b10a72407c98f8c1c816316842dd85d9106a3fdc3c8851501622b749e59009021211e2058c2870b4216ec2ec88370f1620d47fb8791106622241ea907b0e9a1aac380817f0342407c69193cb20123664058810b0c3a1b7434b88550f96) (ReplayFast.packedGroup 6 0x386070906106d2451c1e285d1038216742d0859f04aa3f8c05e84ed263a079c217837d0a9a141418b82b7062a308216bc2eb05ad0da683080e1228e17440e0859d0b3e09546068a83015e156c1a8839906e24c74a568c2917de136c1b441c187ae0f1427685b321b237c47f181c10b9610bc1be854d1ae23e0c380813922510df62e59587221615021bdc5d9049620ca070c0e120c2451c1bd83c50ba216cc7f1810906fa0d5c2ad839906e2104c59f84d90b3e55b416a86a929562cba209c55b06ae0f442dd83a31346569424a87df09a613644448b5107f715841094399878a16cc7f18f2d1e421d64282831686fb290451d859f07f625821bdd1471692167c4b088370f1620d47fb8a3d0ab6145c59d8351207e2d3c9839043021202f49d6938d16262d1c0f38561085608947a190851e210c5e35185fa848310bc2a34153a1da054c9a340e184820f140708214848337c40e9423589c2105a110c00b28e60052106c0150ea6002a103c00b138a00520e8c75329c906861de9476830f316422b81f7058502762e7921b044100560059303002a31240828c23186e02749388b06813b005461b800b013a2d7c20e85b507920414351874905aa30141038272813b075c16a8c04806714249834015862e027400a8187029609042b3825d106a0b6c3c89505159d005618b809d002a002c35183c706f60b540e882a717fd005600580150066002c35185fb0d720e640d082dd041a134c26c84db0da62e7433c8c3c841b1ae413e80330b76176441994b10c2506861e386a3204e09cc020859f16b2557c0e69209183a088c1d1820c802b0f1c16a823517fe097441f87e7293a2f9c1b08014830f3f94005409d813a0c5c0c3825d0acd061e1e88833107e22243f3957b0e02068416d82dd14c22dbc4d183df11362ef204ec317013a002c35183c7030e0dee139827d204e1ae402090c706f5061e0c384d9152632ec580418782960df441a883f0f221f9c0c380af2a0a074204ec00b0d4617ec18b93072086057c0848505017a104c1399535241218e404e44138a5a14942ad835705aa176c7a8883709c21e2c9c68bf886fb09742ed855b1525061ea4e82d5046a061c15143179862104c1be8af300161cac26c85bb04ba0a7c9958833106a303c5e38ff30f220f0c67c811f06e604241b082e50f66501418b86f503ca07e42308b4b259a01441158bf088c30b941b084a5266605341f091bd1a8d0df60058c3106fa2f1c12e88331fe622242308b4b05a2260c9778bf1019a1aa498c859488c330c4005837d0b6a0f24984933286fb0f2435185fb04ba20cc7f9888906fa2d2c4c18d75259a4bbc6f380cd02722fc43548701048651c413e943e882730c42098bc704ba0b645c7883308c21ae41ba8b4b01ca4c62230c1a1082716ec542800b08262bcc711955f181d104e00586a30bf606941e3872b082609cc13e902707be0af402086392412115c0fb94aa882730c412e88331fe6002c1e38bf1259a100c5a54395817e00821bed307024a118482141dd8f0e000a0a5c5a30b3e2c02093c6a50d3a062a005c00b024e052c1be8bdd05b22e941b781dd05a2301c1ed82d9174a0dbc6fa850e86fb002cad3814a83bb3e14627414b824e30e416d8bdd05aa301c13e82dd174a002c9a083671ace087ca5681fb04322d82093c00b024e052c31581a108260774258927f06ce087c1be83a905b62ca41d0839506962ef21becbc715e62d2c1be922e89634c2c20981dd034249fc10f84b107520b6c5de820d165112c61b38b4b29a64be2253c3df25a9104e16e82d9178d07765b782db171d068628581a08297002cad3814b03ba129c16e841307a212c414c8b1907fe13745ce44b1957e52b455644a783ba052c13e8af308262d2ca58878f10f6348c8128d99015e4e2c607441383ae052a0eec14b024e077400543ff8b521e346f3414b894e052c0e885a908260b542588b350f1a379c1ff84dd8b524e743d587990e2a221c9d8441388262fc2253c5c1024d08d611a8b8f05aa2df211ac2dd05a62fc20e8caf305aa2b72093c00b024e074411a83db094e2f6c16c8ba306de37d42798b06894f002c09381d1046a4bd40eb84a705b213749a881452a6d1376556946f157d129e5678145165108d611a8bdb05a2301211ad2f5046a4f0c0a284a6846b2b3c1688adc83a314dc093418783f22f9a0a2c5bd0b420f5cac08d2301f203acaae4127828a049c0c381d105b62b3c594851117b507465e382350a15061e0a2812703a2061c16e84dd05ba168435c83d10a3a56042918d2329562afa28ec6b90c25061e093818683a3074416a8add180a2cd4288c5a90801074661b8bf115e6091c5a54127828a049c0e886b9046a0ea416d82dd16520aec5b74235855630dc4ed8bc7169616ec2d083b305b215f41eb8b8f09a6136c0798c2b039619e43ce929d2305074609381d105ba08d426ec299174508d60e88127028a09f416e823505331ae4a55423596322e74311829883a3049c61b851d1861049e28581a1028a002c0e882d505ba301459a8b7d0b4216f45ff84d90bb220d441f8ff70fce545c1cd86e7068a049c26e41d1828a30dc5f88b4b0c7a3fcc4198c37169616f42d094f90bb1049e0938cb4828b05140e893bd046a0b6c5678bdb02162f5211acbc715e6128461841d1830e)))) (q (q (ReplayFast.packedGroup 6 0x1044324275879216d40af90cb20fa01aa137d0bf092100ee13782750076024a133c1a52991007e13e801e847701346e4838681bb023c33c80dc84671c047ea41db8e5e12720a9c3b9257104561ec84568037012400d811481bb0dbc13a401f8452054c00f839e8037006c0248d0b04661ae40ed80dd20b508ce024801b1a16172c0c7918b04fa0ee4193832504ce316489484c50151038e071823c83b70f6c13e83b909c21ae482d80a909e6038c1cf815385da08ac234406982aa073a00dc06909c2006a035c72b0b62437a034c01b0a4a012403581db00c201a40a941db80d6006ca9093350b29065632b87ec82a7024499a952e80d7006c2138525009214d484486850992468421f81ce80d3172c1dc909102a61afc75e401b80921d4c03484d3009214941838599077217440ed86cd0d9e4cd475e85c100d6006a034c0490ea6012429283070b320ee42e881db0476548499a90e12a5e01ac03680690a9253ec00d86c328be0fac9a390d7046606548d04549860e012429285d10b32076c99a952121c201a4036806b2a5e08ec26d84d90b9644a438085870036517c14e8549056e1bb460a4587aae6548c9d28b7887d71b24a2f90d08193136c26c8af91516032460a423b8ba2012429283070b32076ca908e49266a1704870823b00d63c3a183c52500920ee418391c501310c1e2e5852500920ee42e885870d0a134c3a981db0d9e170400d830707b20fac196832f225117062dd95730bb220d47fb85c125fa2e040bf8b1c8b832dd40bf8b108b334f5484880988b2f43641b44595a1c201a40e7452580920ee429289fa8b271bb49be458d89da1ab4049806300ce4a522c5c5cb2b0e1514216870b03c914f659c92fd165d14de570903f15a914d621390b48a5b1b0c13a44c98b96132424f94908a4b0d8c024409584fa4f0404a803b279914761eb84948a17029c264450990fa4f7227bc5a10b3e2a5a120c069048113ce2cb86e1031d117e2d0859f1805081633b94bc81c30ebc1d68af68093038422f8049019654cc10293350b7614946af8d5d10663fcc15e84f309ee2d3c31e8bf489ef042c5a4824717dd13ce56b863d154d11862d8853488bf01242e89560863f0efc0fc835f27224e841df9240840b17449d780492abe1d646ae82bd0ba2038499a80492abe1d646ae85cb275e54cc27683d108be15342b08d711b7e10043808835107e3d743c887e705ca08142a581390b1a098428e8ab0840b172c1df842d0966457427b8121063e08140f2445faabe17443ac845f09c24c747ae84d905aa2cca22fc5bb0b9654cc2c585d910662224abd870108be0554839445f8ba21d647b483d10b7654ccaa485d9107e1f9c38d90148803174426c95a9056d0ff62ab8afe86f716ec1fe42b18b461002113c5a10b462bda037c5bb2a21012603784e10ac213b431a80e10ba2089c158875900923d7426c852285631a8c2d883c70e921bdc379853c809301bc2b082270ba2038427084ed0c6a172c2138541086a1d647ae8f4f0092136415882ab05ba0cdc2cc8f188563172c876837d0d522aac59f859316b9089e03782238ac213b40b0863480df038422f86a30b620f1c3a486f70de608c40f2822301c2172c22f85b10d460f1c3a486f70de608c40f2842d196e0ac41bd84130bb64cd428486cf10661cc4113824b00de168c55342279fe613b42b185010e1a152c3348139044e35d404c850b168d117e1bd82b101c24cd4a9984130bb620cc41a84611fee117c8328bf5207e2f821bdc2b1266a13b42a6950306f61a8c2d883c70e921bdc37981e5085a0df21bdc2b101c24cd4a8185bd0a9a54cc209837a8563038427986a30b620f1c3a486f70de6079411882b1044709f41399027287e010411190c705890ac627985b1196e038499a82b10b961a8c1e387490dee1bcc11881e5085a14b428486cf0bb620cc7f984ed0e1a152c3348139044e3f7c58745098b961a8c1e385b10e921bdc37981e5085a13b429e870d0a9513ce15885d101c24cd42ca85db106a20fc3c887e70eb23da42b184f30d7252ac15483711e5913ce16a949d0a6d0ac627685090d460f1c2d887490dee1bcc0f2842d0a9a172c2a088490e024a54118933501c214f426985c109e609cc81382b1058917062d1859f2a9914f60f2842d0462172c0f5853d00d243b2284c0e1266a13b42e585952a6615342ab85088b2b174426c84db056e30544388b508b170b54a7e44f38aae13ca2b3c4d9056d14f61e386a30d7209cc81384cb05630104863406f850e3da47b08f510d9e1b1c7af8f630c82185433e869510aa14f48db86af1d764e9415884bd1d7a1c040378f108a6f2f949ce8ad48a5b136426d8af9182a0d2c54641538ad2054a292c5d912c2104c291d31d169114769ce8b5c8a2300f47c8450f89b624b2285c50b0a1e10ec67f450f9e8a1154723450b9e5e3cd42248e448a1316ec2ec883320da2aa459e829f16a113ce2dd90411ad5012643e806900c6012226ec3cf28cd12c61e28fe2892b16f4682415389c2109c0a94461906620d47f98ff70c7a117e59d903f169d10ae0b1815b004110761e28214882f4cec195845e860b1c34385888a82b3012c18240bf817a02fc0ac441389b642ca056c5830159090e0aa824287331364a834395907e1f9ca334369817a0e520e0c6a3204d) (q (ReplayFast.packedGroup 6 0x2b9a0bac4d902e912462cf84908467156c52341758466006c0ba859f009216ec2ec8833106a3fdc2c8859508f6156c539459582ea006c11985bb0092167c2ec8833106a3fdc2c8932b21062b8416c8323170116465da92fd07b22ea41ae82e524ae4cd458f4233a66a16542cf859102fe13b4262910907aa08ca2c8c5910b2a006c0ba859f0bb620d47fb817f274a0b443808b2d25fa2c8427685b3253604cc88486fc8b23006c2cf80c70b2205fc26a84c509c23a4a2cac0490b9605d42a6859505ee006c2ed88350b3e4e94380816111560b442cc8ad3053e2f022cccff70f22407c97e8ac68b2b165402483bb0036165e0d285cb0b6615847f19311031e127c8ae45958a9a16462ed88351fee012400d81750b3e05fc21fcfeb087d135605c953c884f109c029443f83164b2421f44cf8a9a092a262c5570ab628fa21fcaa11642183c51b442f94e6327c5f54429855e3aea1bdd0090e6e0ebc552418b948e2d1464f8ab082eb01243a983bd0e5605d42a685b10e8e1d1434386990d3e1bcc0df818b09a601340cad0df046210b40ca86d683170dec0ba842f07aa16ec0248753077a16c43a38699037e1d1434394730b3e17647ea8833106a1c04406818b098905d6024875306f605d426984d508521d4c21f94750ea6167c2dd83d50bae41e441a86a90f221b5436b86a30d3206fc32d87b9019a1b6c5929057155110a653585bb07b2387482c8be31c462b620bac0490ea610fc0ba418b8e56099c20a84970fda12bc282842882eb01243a983bd0b621d1437987470d3e1a640c581750036176c419859f274a1c04262c5cb085a014c8948161018e3a8405b82d1154105d6024875302ea10fe2da91111b8246820bac5db106a20340248753077a167c00d8175018e330c2d8806b0c2e1d1a217c55b0aae29aa20ac72b04ce127c2d881a503b610b421781cd099d100633986d686f713641bd43fb89c20fea1bdc4e100921d4c7ae405391123fcc2e592f11aea379c2c8805282eb02dc05c8ac4816716c420a4049898a10fc1bd8049016605d42ad840082eb2a5c0ba8a8a8b0f4c74a8c44c5a66a012421f837b0b764c742624585874a0ea45ec4213842655220b5c16b140911be092846e85bf0f0c16f45838b4616120f5c59103d50c461e2859682b30c440ac42a987ca0aa2070c3a301c107061e381c08443006c110457b84fa359a190c3df1135088e1e787e883d7160c1904031806237420dbc3bf036d0126024872b06f610fc05984d3044607ac0d285b50792532400d940c8a930334279c58920d907ae2ad84f30a4616f46408adb03d603340e58ff3059e1f7c56689a30a6b557c57341eb8ab632042d881eb0a160b3c566450b878e1a8c3a441eb8de61bdc0f5422386f6088c29280b2809302cc21f837b0446069c395850b0b6a0f24024879e8a17149426d850a8a4b136c545450b99762be2111c43f06f64cd411184270b9602cc26985250b6a0f2400d825b2086142c9884525a63a148e65d8aaa89e70f341e78b3284470dec111931d1481084e4448212898b2904599951916ba0f3426244cd8b420ea400c44c987520e9c58244c58752107e2ad841e893b168c1d38018887f02cc21f8412852f16f4446879d106a379c9778d751306175c38086a90272033414b443f887e174424e87590ac2131224ec0b309b22a0a21fc0b3082610fc1bd8522887f0dec2dd8a830ab6006c5e2932d15e2096c6c5437b89b202ca18ac55b20f104fe98e8c288167127409f80b3266a117c18a837b0b7a176441f87e7079e0124130843f17690dee5998b390b7611ec0248b1e862b29cc51c85bb00de176441a883f1fee1f9c17c40b3816604fc24e837b0992167c266855b062a2f92264c37b027e13241e785bd093a176441f87e7134613cc1c383a500922ea2279c4cd016513162ad8f6886f702cc09f849d14da167c1bd84cd14cd02ce24e80b303bb168c2cf8ada8167145c24e813f09920f3c05985bd0bb220cc41a883f1fe61e443f381c91346131456a8387074a557c56240b3879e16f453688ad144a167c2ec9507106620d441f8ff30f221f9c0e48fe12a0a268407f80550bca00ac05981dc899304fc24e9335166628e42cf83d10b76176441f87e713462cbc20384cd154504fe24e85bb17de04fc5fa847b00922eaa09fc72b093a4cd459883d70b762fbc2cf85d910663fcc0e481391faa1c0483d86a9092a03342648ad7034a16d48b7813f085e53240ed81cd093e133e0f384ce899329a42dd859f0bb220d43c890570c1e2eacaaf8be0898b0e9c7f0816b1bd9127624e9335098a13cc29284c92a311496264859f0b462aac2ad84cd062a2cfa279c4c502fe4cd400d9508898b127499a84c50b3e2d24264c55b0bb64fa441944c582fe131211cc239039a1afc2fd41eb846207aa262d3350092543a24ec4c5079a4cd426484f30b46167c27b8a2d099a29e424e946689e74cd4262817f09930b3c0248a36898b4cd45418a3d0b3e05fa24ec5bd0fbe1f947f988050392176c09c8557039e2a2a001c7810005124623d92c90d2215ec92d446995062a2423d8a5c851f545461a8af7051e2f2a21fc3a5070d0a3e147905687d7415c8e58bb6870f156c1ab94f2864f566c57b432585a229a2183cbab01722fba056cffb071a02b42f740f581ea390a107c20f008a) (ReplayFast.packedGroup 6 0x4c6498880af171a0a0c1fd815a82e7274c61a95150afd05ae0b9812102d6006c16d8acc82d704840b9804902d6075c00d82db164d05ce064801b024201245e28af10b464c6c3c8883503ae06fc5a4416b874e168c2de83cf02e6175c00c816b1f050ae68e58c0c84270e941d38acc837f16f427741458a462d22064c1450242012406481bf1482469429241bf824203240a284db263a2a2a078d02501e221ea064c04903ae0124a1a81450242174406485a10b0e0ada064c5bb0192156c2eb843f05710326064801b018e051407c8ea081930124a668753028a0124090801b037e3fac064931d06fd06fe5ec8b27083e236a0a2c01b042604840a291b30b7611a40248145037e16ec10981452366006c0908e1d2b6620d47fb87912a66091c99584eb16090516109804916f601240909435084629045168145152d108e024821324d60edca1a95330036031c7508121084603ac28e4247848e2b32234ca5f265628b2109d3350242006c3a98049055616ec10988bf14822a5c2be8a5e842716ec00d8753009256cc4198469092e084ca8c449788d256cc21fc8351fee20cc2dd812100361d4c024841f087e084e1dd88890d720f5c1098de688d304843a9801b009216ecad982ab083e3fac9958423160a23ec2be443f96ba567c373859488472aac3078b3e883f20d47fb883317b22c9c97e945b06ba2eea145c2e103da5122131c6a90515048602481d7024106fe0d385b103b606fc3b1410d86a20eac08641918b760f4420f41218242098c0c88a3d00360b6c51b41918092098c09085bb003628dc0c89435148d064626c80b90b3e1a4484192c911061ae440784af098a125c0c842638242098c211801b009213641eb85bd0b3e176483d86a9087e11961ef828a887f20d43c8843f20ae0b6c514443f94460ac452e44238036167c26c83d70b7a17647ea8469106a20fc7fb87e705f20dde16d8a6484c70484024943504c50d3626c847a84c7006c02485bd0b3e0f5c13184d920f6125423d86a9019a0b1410f828f85b2295a131c59f14ca097441988351fee40fca2d835d14b507a635b941282b70dc403c834d1c8643ec746412184ba048400d8049106a3fdc147815b03d2096c2da83c9208608ce98880a51ace2c320f4c2330b7613640f482db06ed056e26c812100920a3c41b878b106a3fdc4198889286a006c11985bb07b610041ae82e50ae2098c10f8321025e056c0b187010042386c141947e880316ec2cf840121060b645a28b1d06a20d8c10f82630272060cab1807527fa2d5a200cb2d207e2c82147c121034a006c13a828e87f70f7c85c428f8ba20a3c3ac88331fe6222409080491aea260c9778de702720334354870128e240ac1fd822907824ecca5342b996f60122147c28f024106fe3a9822b037d0a3e1dd804907b620cca518283003616cc988412184ba006c02488350f223fdc090842309b250d4119843e8243006c02485bd05720a3c1e781210b3e549c20f428f857220d47fb8049051e0486419888925de1aa46f387011fe635d409c8983019a40ac11583df09e2528c200828502410a3e00d84d9064e042c14742b9906601241ed84d905720fc41c294a2857320cc00d80c700920f6ca518ff31aea04e444488e50572379c38092ef099e131c21a85611ea2151c74a86cd08ca3d844a08f32898f51bc04c957c86ef2cb4ad095a885fb0ddc17e41798096007a0b9c3a702f2160c6f6878f02e6182a0bccfe1074e160c0bc8dec884754e41ab8422846708cc96495a0897316c428544238ab616ec2cf85d7106a20fc3c887e72a720f441f48a8d074a2a820f4cb4f21062c8a090c1e9024207cc9cd4401906622247f9833d06e10fee1b88f2d06fb01cc1a6c34d21e501ae24b806a85e7125c13342138e02172c0d284ed0b66165c1fd85450a824c24988818f09723ae20bac5bb14121d2a05dc3b30d22415c05d878f0f2a1cec3eb87c305e502c61188400809301240ba80b114da084c0ee845f048a2ccc2ad8415263a014ca7e892c842716ec0ba801b01622ebc4ce8a6d0ab64cb42eb8adb10664cd4599855900a6105460140b182ea012405885a3084613dc51684c709da290420a82130a9a0df2211c55b042701240ba801b0162084c16885a117b210542638b27263a014c2878bcc8427168c00d82d1159902c60ba801b016201241ea8a5f0b96084c51684230aae2a2c98e82f71481108e52f83d5042628b4ac985991482108c54b42138b764c6c996932b0f1e153426982128163156c0248175016216ec2c893a52b26175c38088370f164cd45ae85cb09da06c420a8b3f0a82152c1a885610272558c5a845918b22156c2ccc5bb0b96175c41988351fe63fdc9bf87d50dce0bdc2cad2fd0c122cfa2c8c5bb0036156c2eb88331fe64dfc15ad335164d02c602481750161091e8e58bba8163091c2dd82b50162156c2eb88331fe64dfc99a8aaa856b16ec00d8bd9159a0ef43a98e231a6e2eea123c01b0b76091c15a837f0162156c9d285d70e0220d40b08ff7115613ae97e8ae686ff02c455542b582fe134c15a4247959a156c123948b274a2c9c5dd870102c222aa18acb3f1c462aaa15ac5a1052e3fdc0d183d50b76145c2ad831511b64bf4a808d711f061aa415a8805019a1c0438181390276483424b87db09d61efc1bf83b51156))) (q (ReplayFast.packedGroup 6 0x37c60e4145826605120a5d4a117dd05160378049028a052c11c8833106e22243b7806f0092052c2a8847d181a1c1c1a893d3104e53bc3928bef0d5219ac373801f0bf62f1434f820f015302a416c941d171902a600f820f08fa0f841e4872b034a0dc40c380a9043e4d2c141827103ce4454432414ba8ea30c20a2c3c90b6a05142a886b304722d2459f88370ea61dbc2518744828b0f240e88c30822b0454037804902be03a46254115814604548a380a2822b01240378145047220cc44486b3022a303459f83bb0e0e4f4c413802517ca1aa400f90c1065e09d208ac06f00920514359814b047220dc3c5855109760d4461a8115064601e45d0414b89762d720a2c5bb18963074091c55b08a5028e03780490146048c2d1814b2a660f440a2955f04260d5c8ee8506828b34545734123814601bc024812302be2c02091ccbb014701bc02480a30b3a15d42d1814b2a662bc42a883bd036251cc3a9874515ce2b34373870706a20eac392947710da21bc55e88890fa207bc17f40a380de028c0a2824702461cac11c8833106a22243c881b115e24f4c1728bef094a4c6c5e24123848e08e4419883511121e447fb812315e230d49e98d231b322fbc0578687240a48bc5e24123847220cc4448551034e0f741db8261160a1c1c9e9823715b61b9c172835d19aa0c64961942702460564141802084c308e441a883311123fdc3c892a527a60dcc0d9810904c2044c601426188f24022123c247047220d43c8947505722bc2123c239106620d444487911fee09848e58c2127a60ed41238c0c84c32c1425d8ae6848f472c0da8c2117ca02bc6cc8687208e48bc123414580de0124618804900de2c042dd855b1c46175c60e883505ca0d741db8ddf0362312a051c0a300de05142d193ff1555051613180a30b7601bc13081b10289098e051806f2a66051403785bb2a6609841db8263050a34da0a2c6b302890a161728239106a17443ac83b706ba377c3598b5c84c71acc5554261847220cc7f989750629028e02485bb00de052c5808c31009201bc5ac83d70ab6388c6b88f83014630720e6c10f280d02c61de85b125ee1d1434f86990de602c40e6401f87c20f140d3827d003d08e62dc86a684670efc92841e980f24fda099c2e502664a6ca05835f05bd06fe14183fa8153087c1e48d67058a07a4142823880df02a41f2859f009201ba0c5c687063d060e1c98385063501be26c80150e0e01ba0afc5510e0e022a06fc3a3032102a6054914701bd056e2488baa81530124054801504ba20cc44480df02b6057c0c5818307c6098c413418384ba20cc444818304ba20dc3b7878b106a20343e08833111213642a8859f0e0e4f4c41392a506a20c1c5d5899506f20dcc39294ef05b21b9c37786e90c8217ec3438293095e0bec24c938d0b9a1b7a0c5c3c90b6a097441988890b3e012400a86b3037e410c12d823282bf13642a885d10eb2057a06fc15b0b3e012405480150aa216ec06385d7106620d444487911fee037c26c855100921744952837319f2057c56483270172563474940df8b3e012400a85510ba2175c41a8791018e0fac5718ac909b202e416c83ab1d2a3a8474986c70bbe1b3474d88df1d2e15cc0f690bf0c821c1c1a884351d1e45fc130401f803e115c350821103ee4f1200fc27d07c20f140d290270542380c05e801f073e0b0406f82be82d70f14201415b8152056c0c580490b3e06941e2825d10662224205816a831702a42e88759009200542a884d90ba2057a0c1d3d317c105ae00a85d1037e4ebc1ef827d0e0e209c01286a902d505de373831682b7012405480150b3e16ec2a885d10bae20cc44488350f22056c26c815f0eb20f1c0d385d1275e1c1c9e98827254a0f8401286a906e633e456b827d02d70ccc161415f9ed23d742b9846d08ee121424184351e9e3cfc7288f730c8a01e48c6961e82b7167c2dd80150aa2175c41a87911066222415b816a813b1cac2da815f013a4c1a054c18b0092081c05485510ea6373a054c3bb061a02a208ac115030902a62cf8049040e1acc2dd85510bae20cc44484d9015220dc3c588351fee056c200835d05ca15c4097821f06421c043a586a9058a437494d415b8b3e1acc2dd85510bae20cc44484d902b611ec1688b3881530f2c05441158306042409c817681530124103859f0b7615442eb82fd04fa0f6c41988890776069408a88270d5202a41158211208e380c15080bd003d0bf62cf85bb040e15442eb88351fee20cc44486b30e0e4f4c59c853d0c4208da13ac2c50b664c220c5c4d903160f746be82751fd6075c2dd85510b3e174c419888905fa042c9e9842e85fb16ec2a885d3106a3fdc419888927a614da13ac04904e9062e024818b04e90ade67c83732549062e2cf85510d66167c2dd85d7106a3fdc1ec8feb1afa13640c5810b06f61bb45524275841a08843084261906620d444487d105fa1d320dfc6b327a62cc20b5caf30d662a9a0add3d3163d048638393a48093048406480491506006c16d8a5e81d30ea41e885bb2b5209841fc87e111123fdc074957a80930324024801b02d60694090827502b505ce1d283a31775056e00d85d10b0a1d641e8855b2b520e1c7b48561056d012602481d70ba203249d781211692006c5e2816b034a012415586b902e616d412d83c92086) (q (ReplayFast.packedGroup 6 0x20d43c89325079e3e0c02a883305ae059c56e8bb1074e5414144824485fb2fc400ec01d106655a42cf8bee813f2cc459a83d10472167c599407f85ae059c090851705fa16f417f8bf5079e361c57085a3074e175c9928f83106620d402a87911fc2541407f802b013e41e403f824483f32b741838fe106da07e408491be860f2b745be835509390bfe23082d680ff19fc03f42fd88c22ce217cc0a314710bae2cf823882434f0c09042df8f2220d4ab4412182420b5e16b80a314da13648a38a25021629cc2dd932b2abe2962153c603289504869e18121054e028c51383d50b46012411c8a7a854f048415382eb08fa0b7a175c2a702420b7c0648207014629fc2a787070b424e9216fc0a314e904869e181208583168c11cc70709a1048609082a701460b7c11c85bb08fa01245168a2f0b3e13649e982c114110b7e05185bb00922a0c00a859f09b2153c50493d284730b7c0518a29151216841ea80490472002a171c3dd1be90b7e05180c9228e002c1ea85bb14664a9416085a1112220142e984d91459048605185bb009204841108a9314c2136499541218a9e168c09042d78146299a0bac54f0e0e05d2166c54f024101be610806f14fd0b062ad854f145d0ae682b8a60817703a454d80bb0a9e4e92153c2d5017f02fc16d8ba90442153c383808b0b3e2f9205fc2d505820a9c11080bf0592077415c40bf854e08842a7801b014602fc536859f01150a9e15382c905b6028c52c42a787ca554416d82a7175d0b0616a82c10442153c1e8870708be35c2160c2db176a16840748bb485730ae4ab442bf8146289a15cc8331112141a15bc5a101d10aa69c09256853b1bb4392886d10de20647fb942c8527158c6584285853a43a431886d084eb001409b42638d4a1bdc2fd41c382c614140e14231871a0e4c1b3833883031a8c2d882310a161bdc0c042318b621bcc285418183ca08c433a41778b6205da08ec2eb023a47aa06fc3d71fe62224a4240a9821e060406f80a90f11045e1a58116841f0f242da92cf041d093e2d3819e848b068c44487d71bce1c0c171415582aa172c39a8de683c70dd43ef412b85ca490a08dc11b0256008208bc3551711000e001811683c307840f187d684771bb41d7805a84734a944468ff7207e451c53a4203840600820c5c24f254902068a38a32808301041fb808082971d5ca4740bf8e0e29ba05dc7071535020602080bf010202ec541823b02964ef451e414ba54e2a242d2827d07be071c0a58a74817702ec11d92a7152e062c9de8a40831752b40c5423794420d1c513418b84fa0f7ca5187df07360aa40a5c3bf073902ee35c93bd017652ac16e8a3481771ae413e92a7017616941ef94a3058e1f7c43d80cd05f2326205dd4ad05ba295a040c08114da0b545414081808202fc040814b254e2a2453484e307aa02ec51e846b145102ee80f878f11124a9405d414ba54e2a242d28a69259a1e743c88ff7203e40fc5148a7526e60b4c5274081808202fc95383d103160b5453980810b4a1eac0a58a2483170f4495382d514e616940a58a25016e40c4655818b14cd052e2d783c51fc60424465814a83e34cd400a41598abe092a05fc041017e056452f82db150505660ac8a5d26062a2425092c9145221ec2d78ff311120b6452781f104270e14141931083e3418c19e8a3c82b34c0c16d8a650b4a0b74524815903ae28da0acc35b042502fe05f94ed14d102fe16a832514b902ee8838014808302ec05f93bd008202ec05f9435153a2a542d2810514fa09f41ed81c7148902fe02080bb152a29c40ac8a9d03e2041453e83dd0b4a0f5481f887b110a22243b885cf254a407c54c8a3120fe02fcada41f1952a056454e85a514e229140828a7d0f364b320acc04128e602ee020823701762a540ac81d714c62a7452286ed229621ec7f9888911ca087c16c8a5482b30104a1a80bb8176041453e40bb817629145318041152a056454e8a710dda452c43d888511121dc482b8a31048a08e20acc0bb148a51d402040bb94e2298c0208a9503e22a7411b8a6307a6068c13c80bb14620c8c0ac41f1808229c43a983bd28ee05661668a5480832a1c54a810514fa098c0208a9d0b4a0d6c81f82db148a22145318771003e0624518404184c62a1c35c942904e60704685804102b207c2131ca8705aa29c2130d3f32549091e8ee92be84734f4c54c42379fd629f2109c3a114b5073609c84a8832304e42548014830f10542074177878e1d249cd943e82bf0fec1b8415984fa0f7c16b408194d20d545254073810201ca0a5d14714cd051607f860c822b37c40f392a90041037e0e691ca815315dc3ba40a3814604540a2806f0092037c1038551228e02a438383570a0e3454447876f05b61c940bb8bba8153451c23e855100de3034383835102d6052c39286e7015244420a5c7070aee15d4436888910324f4c0a58526815311f45e291470bf61a7c35f86c9041e0b440548bee828b028c08a80df009201bc10385510b3a05640a2813327fe345459f415987921d4c6e58744828b4ffc5a44115809201bc06f85a11896028c08a8c351a2a451c610411581be168403780a30aee04541e58b5c822b01240378c4b0aa204f41eb87070ec1037e0518115028a057c08a80a301be0514037804903220e94aaf8bd481bf0514037804902be) (ReplayFast.packedGroup 6 0x31c16d8b2716420b5405b818909b22c7c74987950f2212f43bf88351d2203f42ed8447161a4a645924147a07e2d7208ec147023904d60a080cd278604d416d8acd0b3e0e620a2d2ef0d520aea0a0d3c3000605040a285a303062c8c5e28bb7005716f426c802a83074f0c0a08145018e05242de80b526563a0c20984d92a4a023c16c8b8c8293000c59d829f169105160a093c315922a9c0638af10b3e136413c80b91d262b5c75086cd0d8e1384162957d2b8a237a0a0d3c30006050415882db164e0a7c5904141a786031c09a83cf05b62b342cf84d904f20974ab68495158a053ca9486a9058a097c278413585b62a82099cd15002904be2ab8c1482072a945908b3f09422d1206bc09f1a2a2b7206acd15159d02261e7839480ab0e8c2dd83d10b1d012e2e8856680570a6c2ec402980062f1414f8bb68007015417780290242012c00181dd028a0b34015400385de00a40a2854f000501566c380a28007028c6c380030112012c17780290056089c167823e8007028c6c382ef005205142dc85d7106a1e4401583d31f06050441986db01ae0354044804b0146059c09782cf00062bdc476810280074d5c02a957f2b3a279c001412f87a60bbc0518167025e2b4cad48ac8825f4d5c02a81b3036a26240014089a46a028a038c0d327c9012e9d180a2805301c409a80a3025a075c01481330112012c0ee80e91561022609980a300520db403883e50ba2168c04480150eb23cb41f38238825703a45964089814600a40d6836d025a158c0a4819b200e018c04481bf004101c609a80a303ae4b9c6c38b23154e04ac05192e71b0e2a9c2d184611696153c03840559fe6068c0e581e100a9012e1e0836d025e012c8df4135874200a2099c6fb014604b4014836d026a376c9b0818307160ba4173820103ee086c163412f86da0f041729341017605440978020810b00b45e34071814601c42dd85d7106a1e4482b8b4880e30f0c1b5811a8053028c03880290e560f0c1728361035500a68a380a3025a06642a6813300e217440d880290b7a082c1db836b282a4d9c3738245010a0ff42b3932a848b028c2d0834d2b3e4fd444288050bb2136c0428af88417028c2e8807f029202143ac80c7112e0a22014c1b1014604b40cc854d026601c40eb820b076e0daca0a93670dce155c042802884172a9c095c12b169d06c60cc813300e206c4105423f8b42168c569420b8146153c2ab800b17860524042c085037f031c35d4199a28e04cc0eb819903634b9c0514199844e06c42de8199037e0d349968af0837f16f42eb88350f222b2480f8bc483632c8c1058aa68357044c941419995ee4cb45e54133a28e04cc158814e82670f940eb85d1018e04cc3ac8ea0829f0b7416d8ab28267135472f8b26825712845a4407181460d84038411b8ea646ba089c2e502a202ec08d40718146401ca1780a3274601c205dc1ab037d01c6051812b05ca0f7c2a681d70ba21d647288f2d025a158c2b78113033216ec0388f3f02723d3c21e956b0bae20cc7f980bb047e095c78c8f73045650ac33d41138a020b2205dcb151fbe2e2a051c2ef0102028c2e88113275e4f22051c14f0a9e028c8a38244814701240a794f7014602ec177808103620bf4099854f0092056c5498397145d053e05d9147057102860d185d710663fcc41a83d720f235c44c18d75029e19f432487090a3e18048e080a109350bf605d8a3d150a0f5c13d42b981460b5c2dd85d7014620cc41a88890f220bf4ad1804903f20ae451742fd9482287c82b8a3685af168c2cf8a2c8593449c281831c848b028c0248245145d0ab6032809081770bbc0eb80819fd6027c0a280a30592048416b8517055a0bf404080ba85fb0bf42d1859f026628b217ec3cd04710ab61d485a103460f342dc854f11ea55a426693251f061b9c41a834506aa0b3c15680d702821e440a787c90c1a0b848718a2323922882040c5a301010b5e1e682390b46451c50f42c9813e028c0908a3d028a0f4c13dc2eb150509160fc80a314c2128454d41038766040a0a2cfeb028a00520fcc0a3152505160fc809f0c3a07e413d8245028a088402485630992027c1e985bd04960b3c1fc8bd884f70124230951503f2027c122827904f50a262ab8aee84f72bc42de801b04f62f1213cc4d902fd07e604f82d503f109166c3804883f3048404f801b29fd040e13c83d30b7a068c2eb8f831ae241e41c488330e0a1c0c355868f0fae1754081876483bb16842d18ab082b7028c521415582ce028a0a2c461009102fe06280a704cd027e0158121165e05145d48221017e2f8404f8ad50b4600b20a2c02b02422cbc16b814515aa168c997878f0f22222441a956902aa2f9a0a2c02b05b62f8404fd2f505ad00b6016956880573fac015407f8a9e002a015c02b0b4203a4015807f0a9e2fbc04f8ad7094208845d5409fa536088405784d902b501fe09082d7005601fc2de85a10bae20d47fb8d8715ae402437385b7175612845f7405580aa05140d9407f8b4203a4598402b85ae48d416b8121005601fc9d1854f0aae301c98e8bfc80ff2ce42a78461166900ae16b812100fe027c0ee8bf5180e0f3c11c859d0b46402c57040038056000a0eec2d703f20b240ee41f985fa0f3c1e185bd05ae175c41a87910592091411c81f8848b0f3c11c85bd0bae))))) (q (q (q (ReplayFast.packedGroup 6 0xf5468a827a805b4244064401d805a007401a8b39013e02b40428a38815b007401680351672027c0568028806b0074016803500520be201ac01d005a027c1108d1528e62cc2016c0d7006a00b400e811902aa287a08dca3d0bba2cea08cc15514820a7c51d40d780520884016801d059a168c0ee94732abe046c55240858b4216ec091402d803a00b41ea8155010a0bac520402d803a00a411092f5005a5464166402d84420f54aaf802d05d62cfa016c2cd0b3e34545a4401d803a00b40a0802d0c3a0492016c01d005a00a41108119013e035c2d0823a81af0f5c1608ae0805b00740a3802d04420542016c0d728e600a401640d787ae145c16080d6828f00740a3807102a305443a9801b0c21054600d8014828f01c4110401d828e00740a8801b040d05461eb815505d629b200ec09f00524bd41108d150039051e30e8119024b049403541198c7a1e8c44881188283055404f8a6d053e2892092c63d0f4622441e992a4823300a49e982208177099c103408f877e0d8405d808f05ca46fc0a88202820f0ac4576400f801e00a200dc049003600a206dc02914ba4cb451440ad89760882007c0db023211bc056800f06d1036e29c822d07160f140dd81071fc502b62e78125023211bc06d80ac827f546c5e2413580c60592097c45703e5046e68a8aa681af035c56b402d80d200b2089ca6f1a2a29a2081c3ad106a525c41f40ddab4e00a205fc59f0a6a54ca059c361036d02c63518176811f0d8408940858092056a040c3df231101ae02481f880d3055416b4055877a046a028c4f70081012e04f8be8806b0bbc040402b8b66105a014c03500524f0c97a804b0282015401580510b7a01a426c9329203d01a601a802927864bd402a80510b7a012c0a0802b00062b1c26c81348057000c5698b2d00562f0202ad3c3006a00a497a81410096000c5ec8bbb164e16f425d903f001622147fb88050bb2134c14b405180062c84550829f164d012e2d1859f159900d601a85bd00960154034932d0a9e014202ac0350052000c03592f50b421cc42de834d11f62b9c02a823b207e134c05f406b809615bc01a802925ea01a4a998b0509b216f42ec8833049625440054069809600a43a984e10161014698e800a809700d42de800300a24cbc995932d0f3213644438069009640940974069831e01a402880350b7a00a4995932d265e1e3c7f9863d0a9a136426980b525ea0ef43a985b10e8a4bdc0638bf70de61bdc0f98cc30a9e1df416c81951739012e2de804b265501a601a85bd0686014601a85bd00524bd40288069069a2be2034c0510b421cc401a85bd00524bd49e1800300d220d47fb903f00d501a626d85d880a300a497a93c300a22bfc57c859f0109014601a802925ea014403483fd09b6176c4198ff30c7a51bc5704069a98a00a2028c02925ea014416c8ac280a300a497a800300a20b6455b405189b616c401483bd0ea61d1437392f5006a155c2ed9435106620dc7f9876f0c7a04ac55a403580a215bc0148003006a0dbc33c808f04ee42fc9d440358166037401492f52786077401a8069207e22143b8932e80d300d405980dd27860a7c5ae4035800601442b780350166037401492f527862a7c034813e81bb00a497a93c30006040a059c0510ade00a400183bd0ea616c43a292f70de607cc33980b306de0374047866704de09da059c02925ea4f0c72f80c700a21d4c05985b1077a000c9688ea303de2a7c14f8b1680a3050401492f52786000c0288b3d15522d5c37684bb26fa2d4c08483650525014601492f52786050400180510aae00a497a93c30282077400185bb0bae20d43c88ff720ae051c08141498cde0d3c92e4051954a2ac41d5855700a22aaa09fcaad0a9e0d9409f414187de00a209fc1ef069e3e2209acd610bb104ae1a7950a817f3fdc14b800a8167031c0018e5f167e138426c8eac810b2aa4a1a8ad92ace05fa035caed15ca239c55284db00a90146348838880534f0c001802900a202cc5e28b23176e167c2de84d90bb220d44068ff725fa2f2c042812910ca02bc2cf81a523ca102403584ac810b02cc02893c316462f142cf8084816700a400181290256153405985bd017e167c05c84d90bb220d4406854f0282005205fc0b3025601442a78557027e0052059c12b005204a402893c3169202e426c854f0aae124400a8b47169e02cc39580bf10c904ae0148129000604ac2cf80b909b2176c41a880d026a158c0a0d10323ca116420482f3095904d6095814109b2176c4198889026905069e18051025600a405c84d909223f945a7412b8052000c9e180511fca54545a48c0d186a16f422940898c621bfa02ac5bd02fe15f2028c00305b6015402881410255014602a85bd0b3e01440448c7680a3167c02a83cf0b7a0b6c00184d904f2176404f883305ba2d9c1b3821f00a1050602a85bd05b600a4001817317760d2c11181391a2a00542b184ed082a561a095cbbb10e22f6202ac2db27862c9c2cf812b05b64f0c593859f00521cac0a0801500aa155c0948b2510ca02cc05f40558006015459041418006345459040198b76006209ad5a3002900661e8801880530504066813503064f0c0a485a303324c6c0144199a8ba1e3a0c1c13502824f0c55380cd13063fcc419825d15e104d609a82b1278604d40a080cd0006) (ReplayFast.packedGroup 6 0xb54025821f07be007c9df81cc8027004c00d802c802709bc0df834504f6004c00fc3df043e0534a5f946d04620bb406c92d5010607da009c2790232004c0ad80b5253206d41ef821f003606541d681cb0b860f5c06f878f2b3a06bc2bb8109052607e43838553004a1d8409c8dd504620bb48ba92d48027087c00983df003e15ec0fd94af019a08643808c99039509ee13781bf04f2006c0ca827b04de0a269e181be84f7037408c83ad03964b343ce879119f206da13cd147005509be1ab83510036065212ec151027a049212cc7590db1095e1e888d28007000c9b141178006045a020c0030081092e0018258848b000c959423f8006291211dc003130108e60018a62846f000c5d9422d80062cda113c00314e108860018c088437000c4d2420b80063132102c0031615080e0018c428403000c58341f9800630da0f7c00316a907860018aae83bb000c5ad41cd80062d0a0e5c003169906fe0018a868377000c61d41b7800630ca0dac003185906ce0018bbe8363000c60f41ab800629f20ccc003184506560018c108307000c613417f800628c20bcc003151d05de0018bde82eb000c595416580062f5a0adc00317910556001895882a3000c52a414780062e220a0c00316fd04a60018b70824b000c58d412380062e42090c003174d046e0018ad08233000c57a411380062bf2085c0031605041e0018aea820b000c560410380062e7a07ac003173103a60018c0081cf000c56f40e18006301206ec00317e5036e0018b6281af000c62340c9800630fa05fc003183102ae0018bfa8153000c5e840a3876222c2050c3d70b86123c446879d1bce07340e4409f8b860c2a04ec351015100362e48f6f01560032045c0f51d1901fe033843280ef130429740718a3201dc012406f8b564aba015c02b00320a94103402b9fca00641038569025213b4015910880d3000c9a4405b80064c82028c003299d01260019422805b000c08b8c11069e2e42014c003185a0d2c60c401d9eb203ec7264019a28e1604001801d25ea3044001801d28d2021400c401da5ea345400e401fa956087c1b3820503ed0076001801d003230cc00185a504764f1a00ecfe50006345461d4019a5ea006400e801f26162f8483082db1751007e97a801d24fe007400c801f05aa4c2c59d83d320c22edc0c58c0c803f0074985801900e23f945a2401d803200748a3804a803b4f0c00c801b000601c45a1401b8006041200cd3c31a2a160497a8003169a00641d786ed27d6016a00ccd1525ea000c7f285811875003e240886d10de22243e892c70e99000e00c80030146003c97385d1275e02ca00cc01d0b76007c00d801902aa296c99584d914f1007e00f801b00320074014802d021629e2014c019003e003ca1a801b00dd007e00d8019003e055453a82db14b5007e110801b0032055406b8a74803b006400f82bf003700a4ad380290092006c0858019001e303415893bd167d006e0148019003e003c00d8c13020e4ef45a2401b8092168c00e82df001e00a40e080af0092168c00d801c809300a4ad3801f00322b8c1e8801d005202fc11c402d84421544045401b922e08e200cc02d0032006c03f402d819200b400c854f00920052016c0190a9e007200cc02d003201a4028408b801e08841dc85331b1d01a62d180690b4616ec2eb88350f224c7c31280b7152d014602885a100d316ec2294051803e006401681551465006606e800f005a16ec02880190b46175c41a8791263e01a41e88a8d0116040c83c8345068e1c04354829514ad01a62d185bb0bae20d43c8931f1fee007c01680e1001e2a2406d83890216402411086f10142075c08d40198032014600e8d15003a12ec028802d003a363c4198889001e568c9b48b4e80a300b400e8d15003e12ec57b402d819200b42dd801f00a201a42d185d7106a20fc3c887e7263e044c06d4069805a0062028c02d0b76007c0078069003201442eb4019803e05540348019145100b6016800f0052168c00e8d8f00a320d43c88625015e0702016c00f0052123400e8d15003a007c0078af104ba20cc44493692b462a9a00cc3d10746007c007808b003241e43808345069208dc3548294803f055404f80a300a200b453f85a1003e03a453a401f805a027c0518a79001e0f6c028809f014600b453f85bb09b2097423d883314b609f4a51801f147500b604e802d056e014404f8376805b014404f802d0092002a016c4bb013a014404f800f15122994073800b005a291ca37828e81cf027c02880e709b22a5a073c09f00a20eec2a787070146176c0738837148e1dbc1718323004a0d1487a8a57065e426c393411385b6527452d405180a2027c00d820701af0f440518d150472167c53c405180a20326a1a800e80a3027c54184d90b3e006c10380a3079216d400781750d520144232800e815b0d8ca36409f805202760078085878a0694042406b84fa0f7c22b81f700d5021630f86b900d709f41ef8457207a08ac0bc821105410146351850b04fa52aca1f403586a24e3200ec2210051003e0078035003a4f0c0a0400f82aa007400785cf006a048417b801b022500d60aa8051006a0f5400e81210036021414f82c100d502165178069047101469e1801c806b007401a802d040e0f741ea800f013a014411c4035803a003c090801b002a)) (q (ReplayFast.packedGroup 6 0x63c16e939d02da03641d081a5057a2daa0afc113014e05643ef949d1786044c0ac878f031203640d2818f0b0201043ef949d04fa52b45c583c5069e057c12841598b860f5c7f988891aea1d34ad181908227029c054824b022606d426e82d50fbe419405541138496170ca3980d70b4a40fc43d8ff31112260c9bf92ef019a17fc05540a7814e22343ce81130b864dfc05588e5043e0722089c0a70f3a35d409c888d0b860f5cad1874d25de1c04354804f002a4dfc5fc82d905022e5a053c3d7050e1e4482b80d91fee4b240898ff30fbe05640c3824b293a06d497a817904960d441e4872b0b664c1c82193110212029ca0480ba830f044c7f987df0f22415c06c8ff7259205643d188910b860f5cad1874d040e1c040c34159850e035c2d981a507ae451c60d949d185e0eec825926925ea4c440848041014e0d44a048c450b8a13b4243411383463fdc964879120ae03642e181f526fe2ff417a8c2f0226137468a87df02b231120fac0d729d2092a0d1c983019a1e4482b80d90b86068c9bf80ab0d724c640e4c2d901e9068e6ba81391fca01044ba82070b8a157c20a9294833b0d540c782bd034a03640ce90a10fbe41940cec18f057a069406c83a7061e1a1c1ef81a9011e09f411983bf147e0d4c1f487e1273640dc5ab416d97c62e1414c8bb88293123c95280148277032444483e50aea4afc3808707002a1714276855f009e41b40b08b5082574ffc5e74113a28e306a088c29b066903869ce8799110e1e3c44483cf0b4e0b5405582db175a4a9c2e192bf17fa1eac38a93b081b3044c06c8aff0ea20384554811301b22bfc0888aef25f628ac09593ff15f504ae96c8112822304440898ae51a2a4b6457d411181b2032c57f40e18226036457f87510226036457f883d15de4cd457d80cb1a2a2b9206cc0d915de0384089812b1552044493f8a2a82230364577811302562aa4a1e8139022206fc57d412b82222bec06c8aef0e62044cad193ff0e0e224451587a306ca35d401281390ada06740cd8341025a2b9415386ed1eca146c7a541118226157c06c8aef2602044a070cfeb15c9036606c80e115520b5456c94ad05ba2aea070c0d9277a0b5456c40d985b601ba068c5bf0e0e0d5c0fa40cfab861062041d3cb1835014e86d8dbc806b020c067803500a5033e041822d043603c4073408381064f0c11340838106039c01a80dd1a2a4cd4070403587960eec01a802d28ed00d61e5822d25ea089c9ff80e10b860f5c3768141006a0be443d88811fe61dbc0e4816d084e04ac0554035879608b497a822705f24ffc070887b11021e2c01a84270155014e11680dd05ee0d6a016c02d0ea608841168053044e569c11b92f501b1014e3a98221075e170c1eb81a304364ffc07083d905f221ec4408ff31112109c029878b1002260c0e492ef1bce02ac20d80e901a2033c09d86490e0601ec2ae84d7006a118c2d28149022219b40a0841106c617e433f82a885f340fc17bc5a501d108fe0e6823f03c10bce083945903050ac617982b10096039c10d80f104410bce0e681e101b652ec0ee42b1a59a1e743c88ff705e6041c158820485e70bcc0c1818904150bce99f903f05df073418981b0842f0aac21a822f0cf2087c74b8e8b0c8e085c800884d248e42c474490bf1d1d0bb63a885ec85d74cd400542e9820a0b4c07342e785ce06541d3810685cf0e8c1d6811885cb05d4168822c846b031c05c8e8c80d3065416d81b2809301a402440b9846a02e40b242e382ea0f2c03742df839a0f2c08342d7816e31f2167c6ed1e42141479442cd87265042164c21f07be4ae41c292aa8583006c0c48194857f0ed400d8cf928aa065215cc5fd08090a9e1539150856f0adc1a8834f02a10ade0a383590355052637681490e6d0ac699f903e847f036ca45823e84a70ac41c78f0104a63bda158c121025204142508102854b060c0d98107094206c214fc65d0e1a5064429429d83760a7416e829902410a760dd82db02ed02e605c80b502150a6e1438235016a2be214bc64d22d904fe11a813f016a2bc214ac3bf078e0a9a147d3dd23cd09ee1e883d501b909e60bc80bf069206d2137c04b05aa0652123c1b705aa03a211ac0b7017201ba00fc2d1003d08c611a85f484330d7c27f41fb8ad6413a0bdc17b1ddd07e61a8940881e3344407841f587a2091a0dfc351043105363aa80ca82370f3c81840d5808643e2037c1f9023603540a68aa10b9207d4564849315a650f409c806f144606fc0fd82198b7e1c1c2aa829c83eb0f440378a2301aa07e408d814d1542172423a8ad303ea2b320fdd335159d035608d80d50bd615340fc814d154217248838acf0b7e06fc38383e120fe04e414e875115a5035606a8ac90a9a0534550811b287a04e40fc92d9159e20f40df85bf0e0e0a7456940d583f2046c96c80d483f307e40a68aa103ae55420fccfeb158d06fe0a68aa102360d4493f8a22829b0534511806f823615b4037409f8aca137c04f414da7fe2b3c08d855f029a2b241e7811b06ae06fca938de107d22b3c38887de837f059c08d87511446046c9ff92d9159d05361fb811a822f1c1c10640df9d9e390ca20944e81b3039c00d93f50dda012a041d48b005b006c025401f85a604a2009c01304de007c1a5801b0355007e00983450036045c1a582db0366) (q (ReplayFast.packedGroup 6 0x6c0ca8651266a0662064c9c5030502fe0838d15023102ce115812e815306cc68a815a814714ac2bc852881430fb4047c2631be216cc0d28207017613b420a81db0b96127c215854b060a0452041c323024a0b640ba400d810600340da84e3001a020c0da85f7001a020c0508c0b036a023c2448c2e811f020c00680a31786023c06c84a11851028e041800d036a157c615856d15020284605818f27fe2d1c0d380a3010600340da808f01b24a9c61783b5111a1e4467c8c2881474a9415e90408143003404181b5011e0364050854d0ada157c5408c2b0b7e1c1c04e8139027a22f45a340a1810600340508c2f260a06d2050c6ed010600340508c2f0e5606d42d580a3034e1724054855f09da166c0b08d8b09820bc2007c3510aaa1c1c2df800e8153020c0068c2b014602cc54085550e0e16fc04780d90152302c1d6810f06a2003a059c00d010649fc0da40a9810600340508c2f0df63d94041800d014230bc61587070b7e06d405185c9011e03642a6856d150200941f0907f0272217c19b8331013a302c37d8f4b1e523c541ac912c81470034041812a8143003404780831a364de406c40838166020c41e80a1011e03640518c4120ae052c5e940a38142020c059808f01b2348c0a58110810702cc06581ff2236032405f80a90de6020c09380ed085a1c342074083811e0364050808305a202fc5dc81891799020e06580c9017e02a404780d90146043c0418c1481470284059808f01b2047c0518bf702862f32076c08f01b20f5c0418c15187a035e08781f881970324050808f01b2032c28a91cb0b4e3102065c0bf011e03640508c1b203e305205fc0a91c3a0d741ec808f01b20fcc0598755188202cc3aa80a1011e036482b902f17a502a60548a3f0142023c06c80bf16ae145459e80b30eae387205fc0b30eaa02fc0658b3c817f02a451f80a1011e03648e585a716a1028605980bf014203b441e80d7167903b605980bf0f1e22247f980a901ae29dc6ba8de712ea04e4380804f182d035e059814d014302cc3ab80d7017e03d40508e1d1679028606480bf0f1e3fcc3c880b3011e03644ba80a101da305a07ac0d7017e1e4460d80ed16ad035e05985c901ae4a243ab80b281af02cc3c780c9287a04e48a285c9034e206406b85e9031e12dc2cd933509ce002c2aa870727e1035e059878f017e0324a1e81390f32221c3c9878b1032222404780d901ae153496c800b0a86387438385bf1836009429381e9066e13a48048d99104e4f4c78c86eb0cfa192c30340d7913202ca064c0a9008102fe04780d928aa0f646be80b30b561d5c04780d90f261e2c3c78ff301522a440878351017e1724a1e918f0be102fe5ab80a9152202cc3ab897525b23112059c0b31c3a02cc0548179011e036405f948b015205e404780d9017e043c06b83bd28ee032407a8099016e01e471b8e3d02275294a5940b3815205e43a980d7011e0364a45824a8153539c3ab808f01b20324ad380a907de128406b408f822604b400680b3208216040208c290266081c0478c2f03164ffc5e1846b168d023e271800d0ea210340474133861202ca096c1d702260034095c08f1851044e94380b3801a06d41e581ef01060322047c083168d00a62b68040801b003416d802905aa2eb2014c029001a0b6c0eb8b24805300a416a800d05b62eb2014c2db001a1ae4047901b05ba0aec5b5400d801a023c1e8802918360b545fe819d27722e6a014c00d016600a409640b3845e02cc014c029228e0362059c00d050e0b540b6402987a200a41f2812b0266044c0c782dd05aa101c52880b316f104ce095800d025b0b745c2412b81c20034014812b13420b548068be324fe52b459e412b87a200a41f281138fbe1f84444814881c30d7c19d400d87a200a4006858101b240c4014800d011e038493f8b5681c3023c16a8bfd295a0b745cd400d81c20364047800d05aa02145fe400d87a2003402089a30fc23fdc08994c316a1044e1d181130051038600683d120620e8c047802916ae044c548400d811e00a40068a9101c211ac06c40e187a2268c3ef819f049e04ea006c3e50266063c01485c9034e0f442d584ed0b3603842af83c51be207ac00681d282270f444d187df11120d241f285c307da379c0c8822281c340c406c40ab81a20052047d303005100362d784ed0abe00340dc83810f2e4c22014c24b00523454047402984960f9400d8029005605e41e889a30fbe22247f9827903de4b346ba898325de379c0558139019a1aa4380947101ea026403c83711c85029e2b98cb31e4100a606c801b07ca0f4401487ab0191023e99a8202810704b40478113014e020c02080e10b8a13b42af906d0f1e04aa096c08f0226029c3ab812d02be020c02080e10b8a157c05087f101b1057e3ab8bd3252e2ff2096c5c326fe1e8c44887570b56568c931800a82571d5406587f101b2169c8e592a7177103869ff800b254e04aa041c3d725ea15b497d836501b2169c070800b254a223444887910f4635d409c819b021204b4a0f808281c315b42e284ed196241b408488a2811f044c04785ab01a6326438380150abe4aba047c113014e05643ef808f17da03845d684dd05ba03645f1937316f1023e08980a702b21e3c0c783df02be061c6058bc307420af40d48b8b011e010404c93e0830f) (ReplayFast.packedGroup 6 0x565c3c740ef848a53c423580ff2786026c95385c907c20b4c03c8bf517de02dc80f87950f261dfc3c580ef002a045c07e80cd03b204e40e94117a03e1e4c3b7878f111202dc2698cab0d0e15541ac88270e0e524c39340ef9b16058406680fd09a6062c2b28230813753d452782d314d1015678f80fb1c85007e00f814105b208da01ac09b05a2000c02a803528de026c168800307b240b4058c9c50191026e00183d9205a4f0c97a89c52b4e08ec0ba809b00dd00d6001801b006a4bd44e280552b4e025405882d9028e513409040b1803608ec04dc1b301e205da04ac06f05b2041202ac01b0006569c9e18175045a073416c83db024a0dbc02a8df501b651340f040358006569c9e182ab05ca0b44966879d033e0b4400195a7003606cc1d6879119f20592001d3c3012a091401a81090006037400d802b0232072c1b38293002a49d43ce8791025e06da001c03502124f0c00d802b012a091401682d50006039c11683670526066c00a8139246e1e743c8939d048d00d69e1802d012a016c00d826f048a026c16a80b1006a06a2058c095048a0d9c9e1801b005600b47ff805b04de026c16a80e700060f1c35180131d7a3adc07581d48137006c01581cb02320374069859303760f1c3518fff06ce004c75e8eb6812b004c00d802b005a047404d8fff06ce50c404a82348137006c01582ab2786012413e80b10352026c16e8105024a046c0a3409b809209f4058801b005607ba04ac27d0af60f1c35181de805b15bc2b1802c806305dc16882d90442015406d946f024100b60188365005a00940188117013500b62b680310032006cad391c5077a00b415c91a30412094a016c031238a0e141c1809b005a087c6ea84a7031a14b2016c0310ada569c9e182e501361c046a1802c8033006410340318ada00c2006cf53001a3cc2045c1ed032500c609980950062004c1b381fd1c86022c07d80ef1e3e3adc8998f1b029a52da0c9ce451c96052c7234133812a00c402d801300360d9c10f9343011609b433b94808247031c05c95212afa38d425e81990d9e3a8207fcab905a62b5a04ac56d012a00c4024801b00560b9c2b18015024603fc16e81950dda12e40dd40ff802603fa091c01300360b9c726807d01ff095c09140958ac6005427e856d048a012404a8cb70d72006c142805c812b006c13e8759078e1cf4a1f40318ada00c40cb93c3048a012413e801b005602c400d8049048a025416e81250242051c08d8104812b004c00d8195024606ec376813307be3ca47918095052a444a018c56d0ac6004c0cb81931d9e063477480ff02ce005401880250a4207d4431833e806308bc1a08f1d03f23c8c1348ef700623e0479441f982963c6c2808f290062413c77b41f58ada065c0098f1c8193032402541ef82320a7415f81b683db07b479a814d1e8907b60c1800d1e5d066674881831d2d000691f8001033107ae32286190ffa21440ce41db82e60f94123829905ba040a0b9c1650b56076c3a88129177605cc1a581eb008203445ea85c50abe05e40c4807b0b1a3a020f5c16507ca1604824806f164e26840f4c1590fbd076e0b285ab03b601042b692af02c9076e2c2816507a20f941ab825707d22f543ef8159056907561d3828c82e3390c79081711dd105e6272817883a715540f441c980fa01ec0a841b9815a0b7a0dac0c71c69064697a804082f31594176414982f23d147af81491e6905e60da817903223cba0dacf4302963cca0d4c29d0441068e15c91a2833f4bd4037419d886a19c20ccc4350841003622a800c83231144006407d80fa00320c5c4d7001906262ae800c830f113c0064185889a00320c1c449001905e6222800c82db110c006415f888200320a6c43d0019052e21d800c829310e40064143886e003209dc45b001904ce337800c825f4e74160412d84fa084a02fc65300bd04ae0b3837c80af015c14b41298912006a093ce1703a9017e02f87830439047e0088274806b00d4025407180e2178a03dc07b001904560db82db02c904360868b6d05b62e32086c2d905ba2f12080c101015a0eb408781ad017206bc3cc88870f261f4c063810d204a044607681768203040405681ad0172031c1a88e8c820306b406380b9015a043c1b1812902060404076812081eb02b407686ed024103b63a98ea081b30b640bb40c387b202b4087801b035a059c06c80c3283e1e3c6be823f0a1a0ac2064c0350441030e06186a30d0e02b41dc80c900f24ae408180cb288a0482064c0c30d4602b408780d9283e1e4c3c580c9030a155417540c3815a043c06c941f0f261e2c06180c9030a155499a9473001503662ce85a90b4e36bc10540c986a202b2061c15300f6003403c81a707720a1c1ec80ad075a043c00d81ad02ce0adc08185a703121e4c3e980c904fe032c18181ed0546030c021803f22e603ec2708ee281971bb4a3981208193380c150828b073d02b600d80ad0192032c02583d701b1032e1ea80ac8193006c05680cb035a0f5c1ea81cd00961d8c6e6832d00aa0a92056c0cb0036032400d80ad039a4cd40cc8261076a006c67c81b081b34ef40e640ad8196006c0d680d90e6203b402582f3036648bc3c78ff31aea260c09c80cd015a0b640a340ed838a006c17740d98196006c06440cb8036065406581cd00260f3c3d581b08197)))) (q (q (ReplayFast.packedGroup 6 0x29402040af815a01d47f5832301461a12056c19100f615ac126807a801f1bb400740ab80ea05c40b7817a814b00641b291408147028c1e5802f0249028e051808105a6021406440a3805e0f2c0d680aa81030eec0e8407180d6002682185b50792069412d931100b6029415586b907be002405982ca80d7410c98385b507921cac28590d50dee141437984fb0622023c0f2858b086201c47c0894d029100be271803509c600bc035801f00d600bc271801b0102028c064408189c20264271804100f6091422580808147138c035801b259a0b4c3ce8103028e04847fb94c280d7138c02084e100f6012c03583230103010401380c3017206d2035c4e1009601ac191850880d700bc27081c51dea138c00d95b5004e01ac06980b080d7010406f8e83017202dca4594730415012e01784e3038a13840408ef500d6012c0698e8300b6091c05b8391004d012e13d80410036037407480c90096410c127802680d700bc270808109c6010400d807b09a602bc28494c7017a0acc0e2806a81030714271802f0082006c270807b09a6020405180af015a02f4159806b8192042c03540ad89c600bc02d40a389c616cc017825500b5020600d8041004e012471d81131c6a02dc123402f89c6138435c8081014600bc16480ad2956048a056c4e30082012400d80df004e138489d93dd1d0a02e405b81c1041618140db40a389c6010404080490036037c01384e100f6026471d81131c6a02e405b81c12916082a040c081015a08a435c80a2815b1ae407182c481470f6c2d9823d025a0b1a040c5b3025a1ae404284a701010276010822c81070f2c041404f87ea028a010c04f013a4f0c02783cb004202b4076823905b20542076c1c50036013c0dc83cb0042040405c80c701ea0b64a458110813b0f2c01093c30082030c04e804f079600840e2801b021a0eb405c80ec821b06e40d995a7008103b604e804f00360f2c01081c5278601040dc8049035e1e6444380ed204a05dc1de947c81db013c1e58021278602b60618040813b027401a8040813b013c00d81c503720d4402783cb004202d416880490036059c143836322fa013c16480ed0191013e027809d1fde016a04ec16b021a0f8401380ad266a00542df85550e0e4d7c04e410d8512006c99a8015278634540d5410b879216d44ae41078b5615ac28184f50a0254fa082c0990392390a024c049004d03fe033913a81cb039479840fd818e025a077c07b0081039e2f4848681cb39240a68f4081b339140b68f2e819f05cc5e240bf80a217ac0a440a19c8a06147254095830e3cd2037c1831c9101a62338503019e10ca006c00d1c91014606c80511e6a050c7a24051830a057c7974049821e02b2013c027003601240f09335017e0802024c027009201bc08c82d501ce52b416e81048093009c16d8118804f271401080490409008601082e9277a0252010d3c302fe4cd4100836300a2039c0728dcd043e1da48fc8d6702ba055c1628701020e0a0c01086a9004e16fc335874b111e15541a8954080a30d8c1ec902f05a201ba024c1e10e62006c083804905620f6413e933f038d01260f0806f02164b24024887b0d7222246f382d90e020a04082404985a2039a015c01b005601240ad81bb0eb23ddc34881148093006c034804905b605dc0ba82390692078c1cd40098e621cac00d85b5079217ec96586e700d602843a98013260e042400480ef00a20f441f487df11120b6c0a2817481df0f7c00981a5039606540ad83ab06ea1f3c18082e1025a0e7a050c06b25961d4c02d406b8bf60f242da801b0e5606948308daf208602f4020806b009608b405080dc80d709cc31c806a81bf02b408340d99e823cc40a58f5281af081409080c301b102ae09282d905c5027e11682d30249026e04a8121024a05540784081809e2c3405580490136020452e858100de00b404f800929e2138c35c80d70f1e407c08640d78b8a3fcc2a489828157012404f85c501360204004804f161a53c416c8a4f005a160455c922f0f1e3fcc4c180cd09c61ae4279409f81360204004804f161a012400a809f05b2293c1eb858115720984917409f802a026c0408009009e2c340248a5d0b0201bc08683d704c2407a04dc04f161a012404d8079021a0f5c0b384e327fe00542af809f013206240c58e788137013c5868081001201245b4815910f64b2408640818012013c586804905b60b740408a4906ae07a41cd408180120b6c02482dd009e2c341e794f10b02053c1ff85a90e021e3449e80f1254a2d9c12180148013013c586804900120b6c16e8b730b5a1d440408a49005a4a2a040c75102ce4ffc00a8179013201ec7284009809e2c3402494f10156059c00482d900f22f2c2d6875102522edc09583710e82026c88892cb0dee1bcc0fb81f3045621fc32b80808013059c1ef8b9307ae1d440948b8306e2035c1e4911125961bdc37981f703e608ac16282c301020e4c166829f0e1a002486e95ae81af2ae496c80d7002902ae02480df05b2293c0558b9281bf012452e8bcb015700b4982404f83ae013a04dc06f021e037a027d3c3048a53c4235809b01de0b5416e8ab5074e02ac122804f29e103be07781f0809f05846c585c9034e16ac2af9295009e198c38582111c0614ea077c24529e24a9c0778b9316ee11ac07f8b8d203e) (q (ReplayFast.packedGroup 6 0x1b2443e867b0c5e012200bc011005a010403d84f50a0600a40138011031e010c01680170132011c01d815f1c960354a904043804206940de84b10b36010c83e403b89ea008462e8e4709863e4c021803a808f00b400880990052005c724403b89ea00848cd859a8053003c0108006803f392c0af8e46803303640a181871c8d002601184b300110006033803d00010026023859b00120062000d1970001004e025802902ce014c35f801f0d92012c009801700a20134002868510c6026403f806700761624301914d06be0224289404d831e012c00b80130d921a1c026805300a201dc36480530096005c028806d031e004c343804d041a130c6e1805c80a7012c00b90170a225482025c6cd005f008401740498546025c46f80ce800301a4000404781ce0002022c0bf000100fe0838000805300a4000403983f6000201bd303000100d696f80008067439c0004031a20e0002017d08d000100ae8778000804f178400040238b8e0002010c5ab0001007e3a88000803b1d5c000401b8be6000200cc5f10001005e2f580008027179c00040118ad60002007c4e300010026000856b031d001e87f8000800b157c000c021006a001402080270002030c00380050082000400f943501ae006c06f802701360b640ba823b01e1001e00d80050082037c0138001138a030c1b1948b0061001600092f500020c8c0028007005e0eec2d995b521f64c2434240058082001c8a380010776003c04083d9064602141f882b70192034c1ea80090b66468408484fb02fa001409e820c8013001c0008081228e021406480d30646003c1e5801127ae0024726401180023b04004c2d30196051a003c0010796020c1918085013d00162d995b50622070c8d04003800e00140014001803a005c0088001000e000e01b82908003004400c801d002e000c010809309c200040c080088003000c00b8019000200740118011012613841358259002600ac35f8ec5083a016a015c0030032000400e80110126138413587590dad008e31486b921b20e1425340138032004400b80cd21120c44a35805a8023004c00c801d0002097c001801b002e00840208011000a021c03080630c5232cc2b98f1100e210a4064401380320074000825f0036005c28b80130eb24ebc78c8267093e008c008800500c218a476282af0191008e148803706220312009c01700421cac04780088003006400e80170026014c01180870002145c05d849f2862079c98340018032007401180870002005c00180210082004c00a813d1dd2214c98394308047000c0208013014e007400b85b30006008c2e5858c8047004c00e80170006008400d854d00463c7c0c581b70362076c1438009298e082c16781bc8047004c0298019045e007400b8003005500060098053003208bc00e80170006010400081891e4215cc0118f1f0057145c2d981a5017614c424f84b5096e3c747938eb70c96016421287ff0f7a015c785806527ba0a42011c02103160772000c019045e00740018041002619e47918023002a1554790847308fe3c7478d864503d618640ce90450001008e00c867909c2005c00d80130ac220c438b81cf0a7e122c019832a8033008400980030082005c2d9801d00360dc4082801903960b740924019a882008c00c80148047145c27685610d5a02449fd82ad00ce3adc7858f1d01a6017a00ec0030036004c00e8371020a138402a401d8006010400e802300f600ac3ac8e508057005c010847100e1008e00e80170036138433c95210046337412c847100d6083a011c27704e20ca410f8225065a049a00ec023003a55f2011c0030082555c03d401d8042005c342801d0012016c01586c12631007600186851c72005c188857b044a012c72082af0139005e001801b008201240118039007e005c089957c802f00fc001801b004601040108049003a0dc401c8137002e536435c94ab018254842708122807f000c00d802300820084024801d06e200e409b801721e2047c013913b007e53640e786b92956005406080a9016a085a01fc0030082012400d80230072047c89d84e10226422201cc03900f638ecadf8eb101d61424742403989c23b5407c80f31d0a431c75840238006006c00e8371008201240138039004613840468ed501f638ea011c0030082009c00d801d06e200e40118005045e012403d8e3b04ca09ac9ee803d1d9a3b647428ed10c360b5c9074039804608bc01f8039008e011403a84e100f638d47228e3f016e02d43138c7d12d101d601c803f2a41007600180410092004c767801d007e00e47468e4300f603dc2708f1e803b000c00d8021002601040248ecf023e0b9c8788ee9003a073c00a813d01a2072a00ec07b0d69006609a813d1dd1003e2d9800f077602bc22e95b4801f029400c80410102002c00e800f0aaa3bba00ec00f015a029400c804100f202040058075079604e40b7825d06c605c2007c0ad014a0064020808100160f2c0d6801d014605a409e801b01b605d416f83b3001d028e05680a50032010403c808100160c8c8a38147037e048200ec153015a029400c8081008201e40909147028e1bb405185b300ea0eec7f185050039029605292f50ac203ba052c3bb015e029405883630156058c10a40b1814a01e405780cd015a0f2c0928c99047a1c0412040a580ea) (ReplayFast.packedGroup 4 0x6f49cc94c700322184006401d804613d42818042802f003c01883a7006e002c00f80d100810006011818f000200ea00ac023003a003c010801a80230024007801f0316025c7248f1f298e0044135806700a10026011800f001200ca008c28f0125001e5a7813d009e25d2001c01f002e02640018015041a06840054003801e00840018013000d000e20d8011003e005c04c800f000600a4028801d003e1424007802c8007004400b8035003e000cadf802e8023106c00b90c5003e003c01e841905720094290809300c6004200bc045002e18b4899800f2a41005e20d800f002d011620d800f003100be20d9589008900b61348048804f010400fc00f005a00ba00bc01f002d006600c80e4803f007c0b6813b1e89003600680270141005e7a0806f1ea500467758ef102be3bb2004c02d000a00440048017004a01ec03e870714a5005e0048017005a004404c80050346003c013c00d02760252004c017005a004404c80050042391462e8027004a068c0458e4b0cc60614387800d0dc60022013c027000a0084383800b1b5e50d42554027802200b404c8023008e451c013404786e201cc7214027805a004404c80171c8a009c7258185001e0032013c02d00220264013800f1c91009e00b802d00220264002802109a6006400d88610cb2))) (q (ReplayFast.packedGroup 3 0x3c0198023001e522c01b8005001600ac001807b0002005438393ff004a004459d84bf10be3d040c58c0c8023008c00780050056000c00a800100120384063813f1c6a0d047484001804e000400b83570021005e011800906be003c01f80328003008c007802b004e01ec0068033000a000c00b83570022008c01985010a0600ac01c80011df63d047a58ed305f6062c57340118046003c015802700f6003401b8033000a002c010801b0026004426480d0801b008c007802b00660014001818f0042006c00f81a5003a003409884f90032014472386c32b7e132a00cc18f003e130c07f800f0d090036007801f0962) (q (ReplayFast.packedGroup 2 0x12fc42f8f4103162bc2003c023001e00dc0008015001200440038109021e304c010802b002e086400d8c35002603f2003c023002a00dc0008011001e001c76a802b031630d2003c0110046005401b8001001e0084019802b000a140c00d854d0016000c3838007186a004c1f084bf10d2092404b40118046) (ReplayFast.packedGroup 1 0x46003c0008027005601ec0064001803e0104011803700020054003800f006600ac002800b00061c1c9ff8025154e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36418 : (runProg 6 (evenMask 217) (s36418,get4 s36418 0) p36418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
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
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h91 h102 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z4599 u102 102),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5554 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z165,Z3876,Z165,Z165⟩,⟨(R u93 Z1077 93),Z5002,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6868 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R Z5159 u102 102),Z1330,Z1330⟩,⟨(R u106 Z2176 106),Z6198,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2999,(R (R Z7405 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4349,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1484 93),Z5338,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,Z4905,Z968,Z968⟩,⟨(R Z1788 u39 39),(R Z5623 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6672 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),Z5058,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,Z6058,Z1934,Z1934⟩,⟨(R u120 Z2773 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4210,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2209,(R (R Z6293 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3068 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4388 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5388 u102 102),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7689,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R Z4928 u102 102),Z998,Z998⟩,⟨Z1824,(R Z5759 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4087 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1195 u88 88),Z5083,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),Z6096,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2869 120),(R (R Z7079 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z525,Z4256,Z525,Z525⟩,⟨(R u91 Z1411 91),Z5241,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2236,(R (R Z6321 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3205,(R (R Z7453 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z721 u80 80),Z4450,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5441,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R Z7762 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,Z4960,Z1024,Z1024⟩,⟨Z1842,Z5974,Z1842,Z1842⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4134,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1254,Z5113,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6144,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2921 113),Z7224,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1442 91),Z5301,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u106 Z2270 106),Z6350,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3320,(R (R Z7469 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5510,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2467,(R Z6568 u64 64),Z2467,Z2467⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R Z4604 u102 102),Z931,Z931⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3880,Z181,Z181⟩,⟨(R u24 Z1098 24),Z5010,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1864,(R Z6026 u64 64),Z1864,Z1864⟩,⟨Z2742,(R (R Z6932 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z459,Z4171,Z459,Z459⟩,⟨Z1346,Z5181,Z1346,Z1346⟩,⟨(R u106 Z2182 106),Z6208,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3011 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z594,Z4361,Z594,Z594⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z7515,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4910,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,(R Z5708 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),Z5063,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨Z2787,(R Z7000 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u106 Z498 106),Z4216,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u91 Z1391 91),Z5216,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2213,(R (R Z6300 u16 16) u80 80),Z2213,Z2213⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4403,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5418,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6496,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,Z7733,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1002 24),Z4937,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R Z5802 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4103,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1199 u88 88),Z5091,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2025 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2877 120),(R Z7106 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z542,Z4270,Z542,Z542⟩,⟨Z1425,(R Z5259 u102 102),Z1425,Z1425⟩,⟨Z2240,(R (R Z6328 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3209,(R (R Z7457 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z747 u16 16),Z4463,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z6542,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3555,Z7776,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z4968,Z1031,Z1031⟩,⟨Z1847,Z5988,Z1847,Z1847⟩,⟨Z2626,Z6840,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),Z4138,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2095 45),Z6154,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2950 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z567,Z4319,Z567,Z567⟩,⟨Z1450,Z5316,Z1450,Z1450⟩,⟨Z2277,Z6364,Z2277,Z2277⟩,⟨Z3327,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5516,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2475,Z6576,Z2475,Z2475⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4675,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5603,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),Z6640,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3885,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1868,Z6036,Z1868,Z1868⟩,⟨Z2754,(R (R Z6937 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z473,Z4184,Z473,Z473⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R u106 Z2186 106),Z6220,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3054 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4370,Z605,Z605⟩,⟨(R u93 Z1492 93),Z5368,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7532,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z990 24),Z4916,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1810 103),(R Z5719 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2553 113),(R Z6708 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4070,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1155 24),Z5071,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7038 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4232,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u91 Z1396 91),Z5224,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2220,(R (R Z6310 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3158,(R (R Z7445 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z693 u16 16),Z4427,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6510,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3496,Z7741,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1006 24),Z4942,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1832,Z5954,Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4116,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5097,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2029 103),Z6120,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4280 u102 102),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u60 Z1429 60),(R Z5268 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R (R Z6336 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u120 Z3304 120),(R (R Z7461 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4516,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5468,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,Z6550,Z2435,Z2435⟩,⟨Z3564,Z7799,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z4974,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨(R Z2651 u56 56),Z6848,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4147,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1309,(R Z5139 u102 102),Z1309,Z1309⟩,⟨(R u109 Z2121 109),(R Z6168 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,(R (R Z7301 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z574,Z4328,Z574,Z574⟩,⟨(R Z1465 u124 124),Z5322,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2286,Z6378,Z2286,Z2286⟩,⟨Z3337,(R (R Z7477 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z904,(R Z4555 u102 102),Z904,Z904⟩,⟨(R (R Z1656 u80 80) u88 88),Z5536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6586,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z4688,Z959,Z959⟩,⟨(R Z1761 u102 102),Z5612,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u72 72),(R Z3938 u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨(R u45 Z1879 45),Z6046,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2762 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z486,Z4200,Z486,Z486⟩,⟨Z1355,Z5202,Z1355,Z1355⟩,⟨Z2197,Z6252,Z2197,Z2197⟩,⟨(R u60 Z3061 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4380,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z5377,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z7590,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z994 24),Z4923,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4080,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1186,Z5077,Z1186,Z1186⟩,⟨(R u103 Z2008 103),Z6084,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7074 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z512,Z4247,Z512,Z512⟩,⟨(R u91 Z1407 91),Z5233,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2225,(R (R Z6316 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7449 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z714,(R Z4436 u102 102),Z714,Z714⟩,⟨(R u93 Z1528 93),Z5433,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,Z7748,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1017,Z4952,Z1017,Z1017⟩,⟨Z1836,Z5964,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6803,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4126,Z340,Z340⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5105,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2045 8),Z6134,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z551,Z4293,Z551,Z551⟩,⟨(R u60 Z1433 60),(R Z5279 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2260,(R (R Z6344 u16 16) u80 80),Z2260,Z2260⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7465 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R Z4520 u102 102),Z776,Z776⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5479 u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3591,(R Z7826 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3868,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u29 Z1044 29),(R Z4982 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6006,Z1856,Z1856⟩,⟨(R u120 Z2673 120),Z6856,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4152,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1323,(R Z5148 u102 102),Z1323,Z1323⟩,⟨(R u106 Z2166 106),Z6178,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2990,(R (R Z7401 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z581,(R Z4336 u102 102),Z581,Z581⟩,⟨(R u29 Z1474 29),Z5330,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6386,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z920,Z4571,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5545,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6600 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z4600 u102 102),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5557 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6614,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨(R u93 Z1082 93),(R Z5003 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z6016,Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1333,(R Z5160 u102 102),Z1333,Z1333⟩,⟨(R u106 Z2177 106),Z6200,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7406 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4350,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),Z5341,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6398 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7494,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z969,Z4906,Z969,Z969⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z5059,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,Z6060,Z1936,Z1936⟩,⟨(R u120 Z2775 120),(R Z6958 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4211,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u91 Z1388 91),Z5211,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2210,(R (R Z6294 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3072 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4400,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5403,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6444,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z4931,Z999,Z999⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4088 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1196 u88 88),Z5086,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6098 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2871 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4258,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1412 91),Z5242,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2237,(R (R Z6322 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3206,(R (R Z7454 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z722,Z4451,Z722,Z722⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6538,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1843,Z5976,Z1843,Z1843⟩,⟨(R u113 Z2615 113),Z6815,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4135,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1278 u27 27),Z5116,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6148,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2933 113),Z7249,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u91 Z558 91),Z4314,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1444 91),Z5305,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u106 Z2272 106),Z6352,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3321,(R (R Z7470 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5511,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,Z6569,Z2469,Z2469⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z4614 u102 102),Z932,Z932⟩,⟨(R Z1733 u42 42),Z5598,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2518 113),(R Z6628 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3881,Z182,Z182⟩,⟨(R u24 Z1107 24),(R Z5012 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1865,(R Z6028 u64 64),Z1865,Z1865⟩,⟨Z2743,(R (R Z6933 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z460,Z4172,Z460,Z460⟩,⟨Z1347,Z5185,Z1347,Z1347⟩,⟨(R u106 Z2183 106),Z6210,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u91 Z3041 91),(R (R Z7412 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5363,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7516,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4911,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1800,Z5711,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R Z5064 u102 102),Z1148,Z1148⟩,⟨Z1945,Z6068,Z1945,Z1945⟩,⟨(R u63 Z2802 63),Z7011,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z499,(R Z4219 u102 102),Z499,Z499⟩,⟨(R u91 Z1393 91),Z5217,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,(R (R Z6306 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4404,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6500,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1003,Z4938,Z1003,Z1003⟩,⟨Z1829,(R Z5805 u102 102),Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4104,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1200,Z5092,Z1200,Z1200⟩,⟨(R u103 Z2026 103),Z6114,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2878 120),(R Z7157 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z543,Z4273,Z543,Z543⟩,⟨(R u60 Z1426 60),Z5262,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R (R Z6330 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4464,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6544,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3559,(R Z7781 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z4969,Z1035,Z1035⟩,⟨Z1848,Z5990,Z1848,Z1848⟩,⟨Z2628,Z6841,Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4140,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5122,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2107 u42 42),Z6156,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z2957 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z568,Z4320,Z568,Z568⟩,⟨Z1451,Z5317,Z1451,Z1451⟩,⟨(R u106 Z2279 106),Z6366,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3328,(R (R Z7474 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5519,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2478,Z6580,Z2478,Z2478⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z946,Z4676,Z946,Z946⟩,⟨(R Z1737 u42 42),Z5606,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,Z6644,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3886,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1120,(R Z5023 u102 102),Z1120,Z1120⟩,⟨Z1869,Z6038,Z1869,Z1869⟩,⟨(R Z2755 u56 56),(R (R Z6938 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z476,Z4194,Z476,Z476⟩,⟨Z1352,Z5197,Z1352,Z1352⟩,⟨(R u106 Z2187 106),Z6224,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3055 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z606,Z4372,Z606,Z606⟩,⟨(R u93 Z1493 93),Z5371,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6424,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,Z7546,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,Z4919,Z991,Z991⟩,⟨Z1815,(R Z5720 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R Z6712 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z4072,Z256,Z256⟩,⟨(R u24 Z1158 24),Z5073,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2004 103),Z6078,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2817 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u106 Z504 106),Z4235,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u91 Z1401 91),(R Z5226 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2221,(R (R Z6312 u16 16) u80 80),Z2221,Z2221⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7446 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4428,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6512,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1007 24),Z4946,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1833,Z5956,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4122,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5100,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z547,Z4290,Z547,Z547⟩,⟨Z1430,Z5271,Z1430,Z1430⟩,⟨(R u60 Z2250 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u120 Z3305 120),(R (R Z7462 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4517 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z5471,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),Z6552,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3566,(R Z7802 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z4977,Z1039,Z1039⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z6849,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4148,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1316,Z5142,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6172,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2978 106),(R (R Z7305 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z575,Z4330,Z575,Z575⟩,⟨(R u29 Z1468 29),Z5325,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),Z6380,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3339,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z905,(R Z4556 u102 102),Z905,Z905⟩,⟨(R (R Z1657 u80 80) u88 88),Z5537,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6588,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),Z4703,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u72 72),Z4050,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z6048,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2764 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z488,Z4202,Z488,Z488⟩,⟨Z1356,Z5203,Z1356,Z1356⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u60 Z3062 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4384,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),Z5380,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7605,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z995 24),Z4924,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1821,Z5745,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z4083,Z267,Z267⟩,⟨Z1187,Z5078,Z1187,Z1187⟩,⟨(R u103 Z2009 103),Z6086,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2829 103),(R (R Z7075 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z513,Z4248,Z513,Z513⟩,⟨(R u91 Z1408 91),Z5236,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2229,(R (R Z6317 u16 16) u80 80),Z2229,Z2229⟩,⟨(R Z3183 u61 61),(R (R Z7450 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z718 u80 80),Z4446,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5434 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6528,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,Z7749,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1018,Z4953,Z1018,Z1018⟩,⟨Z1837,Z5968,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4128,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5106 u102 102),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2048 8),Z6136,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2893,(R (R Z7199 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u91 Z554 91),Z4295,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1434 u27 27),(R Z5280 u102 102),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u60 Z2261 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3317,(R (R Z7466 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z830,Z4529,Z830,Z830⟩,⟨(R u93 Z1581 93),Z5494,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6562,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3595,(R Z7829 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3873,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1065,Z4985,Z1065,Z1065⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨(R Z2678 u124 124),Z6857,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4153 u102 102),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1327,Z5151,Z1327,Z1327⟩,⟨(R u106 Z2172 106),Z6180,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2991 106),(R (R Z7402 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z585,Z4346,Z585,Z585⟩,⟨(R u29 Z1475 29),(R Z5331 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6388,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z921,Z4572,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5546,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6604,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R Z4602 u102 102),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6616,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3878,Z176,Z176⟩,⟨(R u93 Z1083 93),Z5006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z6020,Z1862,Z1862⟩,⟨Z2731,(R (R Z6902 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5163 u102 102),Z1341,Z1341⟩,⟨(R u106 Z2178 106),Z6202,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4351,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),Z5342,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3424,Z7495,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),Z4907,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1791 u39 39),Z5641,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z5060,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨Z2778,Z6984,Z2778,Z2778⟩⟩,⟨⟨Z496,Z4212,Z496,Z496⟩,⟨(R u91 Z1389 91),Z5212,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2211,(R (R Z6296 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4401,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5406,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,Z7708,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1000 24),Z4932,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1826,Z5777,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4099,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),Z6102,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2872 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z539,Z4262,Z539,Z539⟩,⟨Z1413,Z5245,Z1413,Z1413⟩,⟨Z2238,(R (R Z6324 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3207,(R (R Z7455 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u93 Z1534 93),(R Z5455 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,Z7770,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z4964,Z1029,Z1029⟩,⟨Z1845,Z5980,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6817 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4136,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5117,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u120 Z2073 120),Z6150,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,Z7254,Z2942,Z2942⟩⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨(R u91 Z1445 91),Z5313,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2273,Z6360,Z2273,Z2273⟩,⟨Z3323,(R (R Z7471 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5512 u102 102),Z1606,Z1606⟩,⟨Z2472,Z6572,Z2472,Z2472⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z4615 u102 102),Z933,Z933⟩,⟨(R Z1734 u42 42),(R Z5599 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z183,Z3882,Z183,Z183⟩,⟨(R u24 Z1108 24),Z5015,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1866,Z6030,Z1866,Z1866⟩,⟨Z2751,(R (R Z6935 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z465,Z4182,Z465,Z465⟩,⟨Z1348,Z5193,Z1348,Z1348⟩,⟨(R u106 Z2184 106),Z6212,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u91 Z3045 91),(R (R Z7413 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z600,Z4363,Z600,Z600⟩,⟨(R u93 Z1490 93),(R Z5364 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3437,Z7522,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R Z4912 u102 102),Z985,Z985⟩,⟨(R u103 Z1808 103),Z5712,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),(R Z6700 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z4065,Z244,Z244⟩,⟨(R u24 Z1151 24),Z5067,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨(R u63 Z2805 63),(R Z7015 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4220 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u91 Z1394 91),Z5220,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2215,(R (R Z6308 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,Z7735,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z4939,Z1004,Z1004⟩,⟨Z1830,(R Z5809 u102 102),Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,⟨(R u24 Z1202 24),(R Z5093 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2027 103),Z6116,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2880 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4276,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1427,Z5263,Z1427,Z1427⟩,⟨Z2242,(R (R Z6332 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,Z4514,Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5464 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6546,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3561,Z7797,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),(R Z4970 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z5992,Z1849,Z1849⟩,⟨(R u60 Z2642 60),Z6842,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z357 8),Z4145,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5125,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6160,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2959 60),(R (R Z7299 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z569,Z4326,Z569,Z569⟩,⟨Z1453,(R Z5318 u102 102),Z1453,Z1453⟩,⟨(R u106 Z2281 106),Z6368,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3331,(R (R Z7475 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z883,Z4548,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2482,Z6582,Z2482,Z2482⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z957 u27 27),Z4686,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u106 Z1753 106),(R Z5608 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2523 49),Z6648,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3923,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1128,(R Z5024 u102 102),Z1128,Z1128⟩,⟨Z1870,(R (R Z6042 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2756 u56 56),(R (R Z6939 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z480,Z4195,Z480,Z480⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨(R u106 Z2188 106),Z6228,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3056 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,Z4377,Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z5373 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,(R Z7551 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4921,Z992,Z992⟩,⟨Z1818,(R Z5723 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4078,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1164,Z5074,Z1164,Z1164⟩,⟨(R u103 Z2006 103),Z6080,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7069 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4236,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u91 Z1404 91),Z5229,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2223,(R (R Z6313 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7447 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4432,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5429,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6516,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,Z7743,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1008 24),Z4947,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1834,Z5958,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6799,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5102,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4291,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u60 Z1431 60),Z5272,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2252 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3306,(R (R Z7463 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R Z773 u80 80),(R Z4518 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5475 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2457 u16 16),Z6554,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3585,(R Z7816 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R Z1040 u88 88),Z4980,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R u120 Z2661 120),Z6850,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4150,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨(R u106 Z2164 106),(R (R Z6173 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2979,(R (R Z7398 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z579,Z4332,Z579,Z579⟩,⟨(R u29 Z1471 29),Z5327,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6382,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R (R Z7481 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z906,Z4567,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z5540,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),Z6592,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z962 u27 27),Z4704,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1786 u39 39),(R Z5619 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z4051,Z194,Z194⟩,⟨Z1141,Z5049,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6050,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R (R Z6943 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u106 Z489 106),Z4203,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1357,Z5206,Z1357,Z1357⟩,⟨Z2199,Z6264,Z2199,Z2199⟩,⟨(R u60 Z3066 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4385 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5384 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z996 24),Z4926,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1822,(R Z5755 u102 102),Z1822,Z1822⟩,⟨Z2574,(R Z6763 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z281,Z4084,Z281,Z281⟩,⟨Z1192,(R Z5079 u102 102),Z1192,Z1192⟩,⟨(R u103 Z2010 103),Z6088,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2867 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z519,Z4253,Z519,Z519⟩,⟨(R u91 Z1409 91),Z5237,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2230,(R (R Z6318 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3195,(R (R Z7451 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z719 u80 80),Z4447,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7750,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1019,Z4955,Z1019,Z1019⟩,⟨Z1838,(R (R Z5970 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4130,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5109,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6138,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1440 91),(R Z5283 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u60 Z2262 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3318,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5497,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6564,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3874,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1070 93),Z4986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6010,Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4155 u102 102),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1328,Z5152,Z1328,Z1328⟩,⟨(R u106 Z2174 106),Z6192,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2992 106),(R (R Z7403 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z586 u16 16),Z4347,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1478 29),Z5334,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6390,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z922,Z4583,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5549,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R Z4603 u102 102),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5575,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6620,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3879,Z177,Z177⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨Z2734,Z6907,Z2734,Z2734⟩⟩,⟨⟨Z455,Z4170,Z455,Z455⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨(R u106 Z2181 106),Z6204,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7409 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z593,Z4352,Z593,Z593⟩,⟨(R u93 Z1487 93),Z5346,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,Z7498,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4908,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 Z1796 103),Z5645,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨(R Z2785 u102 102),Z6998,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z497,Z4215,Z497,Z497⟩,⟨(R u91 Z1390 91),(R Z5213 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2212,(R (R Z6298 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5410,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6494,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R Z7711 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1001 24),Z4935,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4100,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2024 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2874 120),Z7099,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4264,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1424,Z5258,Z1424,Z1424⟩,⟨Z2239,(R (R Z6326 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3208,(R (R Z7456 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z745 u16 16),Z4462,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6541,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3547,(R Z7775 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z4966,Z1030,Z1030⟩,⟨Z1846,Z5986,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4137,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5118 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨Z2946,(R Z7291 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨(R u91 Z1447 91),Z5314,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2275,Z6362,Z2275,Z2275⟩,⟨Z3325,(R (R Z7472 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4545,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1611 24),Z5515,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨Z2473,Z6574,Z2473,Z2473⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z4616 u102 102),Z934,Z934⟩,⟨Z1735,Z5602,Z1735,Z1735⟩,⟨(R u113 Z2520 113),Z6636,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3883,Z187,Z187⟩,⟨(R u24 Z1111 24),Z5016,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1867,Z6034,Z1867,Z1867⟩,⟨Z2752,(R (R Z6936 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z471,Z4183,Z471,Z471⟩,⟨Z1349,Z5194,Z1349,Z1349⟩,⟨(R u106 Z2185 106),Z6216,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7415 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4364,Z601,Z601⟩,⟨(R u93 Z1491 93),Z5367,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6418,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7524,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4915,Z989,Z989⟩,⟨(R u103 Z1809 103),Z5715,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6704,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z4067,Z247,Z247⟩,⟨(R u24 Z1154 24),Z5068,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,Z6072,Z1948,Z1948⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7030 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z502,Z4231,Z502,Z502⟩,⟨(R u91 Z1395 91),Z5222,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2217,(R (R Z6309 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4426,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5422 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6508,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,(R Z7740 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,Z4941,Z1005,Z1005⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4115,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u24 Z1203 24),Z5096,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2028 103),Z6118,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2883 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z545,(R Z4278 u102 102),Z545,Z545⟩,⟨(R u60 Z1428 60),Z5266,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2248 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z770,Z4515,Z770,Z770⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6548,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),Z4973,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u60 Z2648 60),(R Z6847 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4146,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6164,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z2961 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z573,Z4327,Z573,Z573⟩,⟨Z1456,Z5321,Z1456,Z1456⟩,⟨(R u106 Z2283 106),Z6374,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3333,(R (R Z7476 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z894,(R Z4554 u102 102),Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z5533 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2483 u80 80),Z6584,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z958 u27 27),Z4687,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6654,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,⟨Z1138,(R Z5027 u102 102),Z1138,Z1138⟩,⟨Z1871,(R (R Z6044 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2757 u56 56),(R (R Z6940 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z483 u42 42),Z4196,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1354,(R Z5199 u102 102),Z1354,Z1354⟩,⟨Z2189,(R (R Z6236 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3060 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z611,Z4378,Z611,Z611⟩,⟨(R u93 Z1495 93),Z5376,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4922,Z993,Z993⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z6730 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4079,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1167,Z5075,Z1167,Z1167⟩,⟨(R u103 Z2007 103),Z6082,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2820 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z506,Z4246,Z506,Z506⟩,⟨(R u91 Z1406 91),Z5230,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2224,(R (R Z6314 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7448 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z696,(R Z4435 u102 102),Z696,Z696⟩,⟨(R u93 Z1527 93),Z5432,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3501,(R Z7747 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,Z4950,Z1009,Z1009⟩,⟨Z1835,Z5960,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z4124,Z317,Z317⟩,⟨(R u24 Z1212 24),Z5104,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2043 8),Z6132,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7195 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u60 Z1432 60),Z5275,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3310 120),(R (R Z7464 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4519 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5476 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6556,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3589,(R Z7822 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,⟨(R Z1041 u88 88),Z4981,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1855,Z6004,Z1855,Z1855⟩,⟨(R u120 Z2667 120),(R Z6855 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4151,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1322,Z5146,Z1322,Z1322⟩,⟨(R u106 Z2165 106),(R (R Z6176 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2989 106),(R (R Z7400 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z580,(R Z4334 u102 102),Z580,Z580⟩,⟨(R u29 Z1473 29),Z5329,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6384,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z907,Z4568,Z907,Z907⟩,⟨Z1659,(R Z5542 u102 102),Z1659,Z1659⟩,⟨(R Z2487 u80 80),Z6596,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z4904,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u39 39),(R Z5620 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z6668,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4052,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5057,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6052,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2771 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z491,Z4204,Z491,Z491⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2205,Z6284,Z2205,Z2205⟩,⟨(R u60 Z3067 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4386 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5385 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7617 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨Z1823,(R Z5756 u102 102),Z1823,Z1823⟩,⟨Z2575,(R (R Z6779 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z290,(R Z4085 u102 102),Z290,Z290⟩,⟨Z1193,Z5082,Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z6092,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2868 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z521,Z4254,Z521,Z521⟩,⟨(R u91 Z1410 91),(R Z5238 u102 102),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2235,(R (R Z6320 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3202,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z720 u80 80),Z4448,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6534,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3521,(R Z7753 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z4957 u102 102),Z1023,Z1023⟩,⟨Z1840,(R (R Z5972 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,⟨(R (R u24 Z1223 24) u56 56),Z5110,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u103 Z2061 103),Z6140,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u49 Z2901 49),Z7212,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z556,Z4306,Z556,Z556⟩,⟨(R u91 Z1441 91),Z5298,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u106 Z2269 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3319,(R (R Z7468 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4532,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5501,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2466,(R Z6566 u64 64),Z2466,Z2466⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u93 Z1076 93),Z4989,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨(R u49 Z2694 49),Z6863,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4156 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5155,Z1329,Z1329⟩,⟨(R u106 Z2175 106),Z6196,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2994 u124 124),(R (R Z7404 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4348,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5335,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z923,Z4584,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6610,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36418 ok36418)
