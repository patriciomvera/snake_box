import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s24643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918826693899681832) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 7527136358968959959068) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532541) (lf 1062957274601717828) (lf 532541) (lf 532541)) (lf 1908841)) (node (node (lf 1122313) (lf 1008923970718318659) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 900812290088566824) (lf 2751766537) (lf 2751766537)) (node (lf 14430052551) (lf 129751768203276) (lf 14430052551) (lf 14430052551)) (lf 7986913337)) (node (node (lf 7527046286980976582794) (lf 7527082309176361648144) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 7896107282434980642868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758963857) (lf 108864805060676) (lf 13758963857) (lf 13758963857)) (lf 3309863)) (node (node (lf 810731505810817156) (lf 7379481339386699038744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 698140415144149006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305037) (lf 1153055658313941062) (lf 15101305037) (lf 15101305037)) (lf 783715955024183312))) (node (node (node (lf 1335435) (lf 1008900885470511148) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 6641602572536254922782) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 1099008061853302892) (lf 4362592287) (lf 4362592287)) (lf 893005)) (node (node (lf 110510650499205) (lf 6198808649475800924176) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 7896017206044386557996) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512069) (lf 134149948997646) (lf 13490512069) (lf 13490512069)) (lf 140753999085758)) (node (node (lf 96217938927759) (lf 7896107262643771342864) (lf 96217938927759) (lf 96217938927759)) (node (lf 3020234769) (lf 7896107289032050409536) (lf 3020234769) (lf 3020234769)) (node (lf 65426780905495) (lf 130857722298476) (lf 65426780905495) (lf 65426780905495)) (lf 3440961)) (node (node (lf 118208171548823) (lf 864774696976515096) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 882790749048438804) (lf 35737953558581) (lf 35737953558581)) (lf 1990885) (lf 783715955561054232))) (node (node (node (lf 9463472261) (lf 98961684193332) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 7896026205547059920926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744825) (lf 129751499767816) (lf 141300197744825) (lf 141300197744825)) (lf 16040911023)) (node (node (lf 9597722763) (lf 711647911599128592) (lf 9597722763) (lf 9597722763)) (node (lf 3020251173) (lf 7896125292435443646508) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 17181081620) (lf 1679437) (lf 1679437)) (lf 3383707)) (node (node (lf 79724190736521) (lf 7526974227183351070744) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 8265105227498765598796) (lf 16308920467) (lf 16308920467)) (node (lf 6510256201) (lf 8707908128071660404772) (lf 6510256201) (lf 6510256201)) (lf 3211609)) (node (node (lf 1677910037) (lf 8264852999531353325596) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 13288824902) (lf 106115288719541) (lf 106115288719541)) (lf 7315693637) (lf 783715955829489692))) (node (node (node (lf 1543626759) (lf 1008916274136809507) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 7527046293573482151976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 8707754990291166740488) (lf 1613893) (lf 1613893)) (lf 16443654372)) (node (node (lf 95118293049483) (lf 7379472327789397770256) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 7896107279136445759534) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 135250937036836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3440925)) (node (node (lf 29139004497941) (lf 7084306412609045069848) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 140747891343368) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 9003056044246666379320) (lf 1810635) (lf 1810635)) (lf 3375485)) (node (node (lf 101165338624136) (lf 6715398554930970476572) (lf 101165338624136) (lf 101165338624136)) (node (lf 417835) (lf 1107975678689460260) (lf 417835) (lf 417835)) (lf 1892455) (lf 878297595452440606)))) (node (node (node (node (lf 548883) (lf 783720904101576748) (lf 548883) (lf 548883)) (node (lf 10551960982613777399830) (lf 900805693018800156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1044943975603830854) (lf 4094009373) (lf 4094009373)) (lf 128108474212521)) (node (node (lf 79791760533807327459983364) (lf 6198790635077291409424) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 963862685006069800) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 9002749775282748817420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958521)) (node (node (lf 17043571204107) (lf 7084369458605781860368) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664227982) (lf 963869282075836468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 134153572876356) (lf 16309215443) (lf 16309215443)) (lf 3375413)) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 828747553117241358) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338135) (lf 1153055660595642472) (lf 6510338135) (lf 6510338135)) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 878301994572759086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 774706002963824670) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575607) (lf 78074452492296) (lf 12953575607) (lf 12953575607)) (lf 130307900154029)) (node (node (lf 92919001391241) (lf 6715317483540607893520) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 7896026213243641315372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512009) (lf 1153022669206519822) (lf 13490512009) (lf 13490512009)) (lf 17248821441)) (node (node (lf 10671480971) (lf 8265060158517142978576) (lf 10671480971) (lf 10671480971)) (node (lf 368657) (lf 8265060184905422045248) (lf 368657) (lf 368657)) (node (lf 135804116066455) (lf 134156391448686) (lf 135804116066455) (lf 135804116066455)) (lf 3195205)) (node (node (lf 100615985488019) (lf 8265042148516679974936) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 1071941933398343700) (lf 35737953558553) (lf 35737953558553)) (lf 1990887) (lf 918841536568459288))) (node (node (node (lf 10000375941) (lf 100066497560630) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 8265006123018195828766) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 17180983304) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 893033)) (node (node (lf 1155085) (lf 6420223621556246741008) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 7084360467899201519662) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124496039062568972) (lf 127553416003606) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3293449)) (node (node (lf 79724123619464) (lf 6346391613663047041048) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 698139315229851656) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704851481) (lf 1153055656032239652) (lf 5704851481) (lf 5704851481)) (lf 3318163)) (node (node (lf 31337759285257) (lf 7379454319987958022172) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 15973179502) (lf 106115288719513) (lf 106115288719513)) (lf 6778560549) (lf 864780749122306076))) (node (node (node (lf 4765048839) (lf 112155823800387) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 783718699776720936) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 8707908112678497615880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 134706416615604)) (node (node (lf 95117487743109) (lf 8264916043329066860560) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 8265060175009817395246) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1630351) (lf 129753513033766) (lf 1630351) (lf 1630351)) (lf 3359007)) (node (node (lf 83418980732527781374738436) (lf 6420241640352802766872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 10403020812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 1153052358839484472) (lf 1663131) (lf 1663131)) (lf 3473789)) (node (node (lf 1302683) (lf 783712102706954268) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 1044926383417786406) (lf 1548459) (lf 1548459)) (lf 7449927719) (lf 89620801552414)))) (node (node (node (node (lf 1204357) (lf 864785697394393132) (lf 1204357) (lf 1204357)) (node (lf 104464276209814) (lf 963856087936303132) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559213) (lf 1107994370387132486) (lf 12953559213) (lf 12953559213)) (lf 1049465172316979368)) (node (node (lf 79791760605869320014209028) (lf 6715299469142098378768) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 7379481350381815316524) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 82472901722126) (lf 40136939708425) (lf 40136939708425)) (lf 208914994790460)) (node (node (lf 9961376916589078724614) (lf 7896026197850478526480) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3154485265) (lf 8265006136212335362102) (lf 3154485265) (lf 3154485265)) (node (lf 5704818709) (lf 130855172161606) (lf 5704818709) (lf 5704818709)) (lf 3408183)) (node (node (lf 47830836371475) (lf 7527082313574408159256) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 1062934733740933134) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818524) (lf 1153055660998295662) (lf 193520556818524) (lf 193520556818524)) (lf 107212048072720))) (node (node (node (lf 2483101701) (lf 95663149137955) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 783713202218582046) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 82472499068936) (lf 12819292335) (lf 12819292335)) (lf 1067481769849749676)) (node (node (lf 6198790635083801870468) (lf 7895909104260166680592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154485291) (lf 864785692092792876) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1153056754067488782) (lf 128106595131529) (lf 128106595131529)) (lf 3195139)) (node (node (lf 11745222791) (lf 5829873772398985314328) (lf 11745222791) (lf 11745222791)) (node (lf 532497) (lf 918844280784126024) (lf 532497) (lf 532497)) (node (lf 135254360244374) (lf 6789149506826970382372) (lf 135254360244374) (lf 135254360244374)) (lf 3162439)) (node (node (lf 118209782210711) (lf 963853888913047576) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 747682760361295894) (lf 35737953542169) (lf 35737953542169)) (lf 1925315) (lf 1008889885857701912))) (node (node (node (lf 13221666949) (lf 900827140743299136) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 7896125284738862252062) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1153011673687425032) (lf 565315) (lf 565315)) (lf 16577880243)) (node (node (lf 42334217707533) (lf 7527028265980833103888) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 7379517380278345973806) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 1153052356557783062) (lf 15906480331) (lf 15906480331)) (lf 3293453)) (node (node (lf 14161191059) (lf 7084261376612771282968) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 828747552714588168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 598041) (lf 9003056034351061729318) (lf 598041) (lf 598041)) (lf 3539297)) (node (node (lf 84122774184073) (lf 6420241642551826022428) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 747687708499165220) (lf 101716973658265) (lf 101716973658265)) (lf 15638241445) (lf 89620667334684))) (node (node (node (lf 13355786375) (lf 1008918473160097859) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7896017203845363302440) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1153051256106614792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986667575)) (node (node (lf 112711552868493) (lf 7379481334988652527632) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 7084369478396991160372) (lf 7449468943) (lf 7449468943)) (node (lf 130855441318030) (lf 107764488110136) (lf 130855441318030) (lf 130855441318030)) (lf 3178789)) (node (node (lf 99516339626131) (lf 7379472332187444281368) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 1153049061109858372) (lf 6510321741) (lf 6510321741)) (lf 878285499884830736)) (node (node (lf 10478164980977407000588) (lf 810733700471226396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 140748629696550) (lf 1564827) (lf 1564827)) (lf 16040927463) (lf 1008913529518686238)))) (node (node (node (node (lf 1204359) (lf 94568939421740) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7379454321087469649950) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 1099005862830047336) (lf 12684992669) (lf 12684992669)) (lf 15906726059)) (node (node (lf 92919001325703) (lf 684626313834856464) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 8264925065921484406828) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028805) (lf 107761669537806) (lf 7047028805) (lf 7047028805)) (lf 17249001711)) (node (node (lf 9731956875) (lf 864770298930003984) (lf 9731956875) (lf 9731956875)) (node (lf 385065) (lf 1008906378532257846) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 129757942218856) (lf 1761367) (lf 1761367)) (lf 3522875)) (node (node (lf 100615582834835) (lf 7527091320773662916632) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 698140415546802196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 827459) (lf 734172511369134104))) (node (node (node (lf 4630618117) (lf 864790095440904244) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 810734799982854174) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564847) (lf 101164197019656) (lf 1564847) (lf 1564847)) (lf 1958123)) (node (node (lf 7379454317793767399558) (lf 6420178585559972954128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 900814489111822380) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 127553281785876) (lf 1679563) (lf 1679563)) (lf 3318163)) (node (node (lf 9346855575561) (lf 6641530511643681980440) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 1008916274136907848) (lf 12282405043) (lf 12282405043)) (node (lf 794711) (lf 1153012775078117412) (lf 794711) (lf 794711)) (lf 3342663)) (node (node (lf 7896026202252887867526) (lf 6420178592157042720796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 11007123492) (lf 35737953443865) (lf 35737953443865)) (lf 8929278100447367282850) (lf 756694358065217564))) (node (node (node (lf 1006706695) (lf 1008913531800387648) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 8265105202209998159902) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 8707691939896383438856) (lf 1614019) (lf 1614019)) (lf 958549)) (node (node (lf 81000834017446539126980612) (lf 6420241635954756255760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 7379562416274619760686) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738445) (lf 127554355527716) (lf 14832738445) (lf 14832738445)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 8264852997332330070040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1062934733338279944) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 1153055656166457382) (lf 761883) (lf 761883)) (lf 3408249)) (node (node (lf 828746454143238280) (lf 774704903452196892) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 833265998702641304) (lf 1044925283906158628) (lf 833265998702641304) (lf 833265998702641304)) (lf 16443547845) (lf 1008892084880957468))) (node (node (node (lf 11208417415) (lf 117660831105108) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 8264961092519480180776) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 90169349013516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16577781943)) (node (node (lf 112711552966797) (lf 8264925050528321617936) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 7527136372163099492404) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843401) (lf 130854232637496) (lf 1843401) (lf 1843401)) (lf 3326245)) (node (node (lf 99516339626117) (lf 8264916047727113371672) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 1071941932861472780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 1153055658179723332) (lf 6241820701) (lf 6241820701)) (lf 756694357259911184)) (node (node (lf 846763051944411276) (lf 7527091322972686172188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295240175770) (lf 1071957876786708536) (lf 855787295240175770) (lf 855787295240175770)) (lf 16040911015) (lf 810740302842593320))))) (node (node (node (node (node (lf 90117) (lf 918841537642201128) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 864776895999770652) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1071964473856475204) (lf 4094074925) (lf 4094074925)) (lf 860233)) (node (node (lf 22541666230281) (lf 1008923977362178134) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766629) (lf 7896107275837910876200) (lf 7046766629) (lf 7046766629)) (node (lf 118210990497927) (lf 130851279847436) (lf 118210990497927) (lf 118210990497927)) (lf 974953)) (node (node (lf 7527046286980775231620) (lf 810727103401459728) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 8265042163909842763828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101173905) (lf 127556503011396) (lf 15101173905) (lf 15101173905)) (lf 3326247)) (node (node (lf 810733704834072708) (lf 7527055291976643887128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 10403037198) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 9003074085033454960744) (lf 15101304989) (lf 15101304989)) (lf 878297594512916496))) (node (node (node (lf 1597579) (lf 1008913530458210348) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 6715389548831227346974) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 1099009161364930670) (lf 4228309039) (lf 4228309039)) (lf 892973)) (node (node (lf 92919001325701) (lf 6346382602065745772560) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 8264952087519248678956) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 135249460641806) (lf 128106595147973) (lf 128106595147973)) (lf 17181884606)) (node (node (lf 10671497359) (lf 8265042144118633463824) (lf 10671497359) (lf 10671497359)) (node (lf 368681) (lf 8265042170506912530496) (lf 368681) (lf 368681)) (node (lf 135804116164807) (lf 134156257230956) (lf 135804116164807) (lf 135804116164807)) (lf 3522881)) (node (node (lf 100615582834823) (lf 7896071238244798824472) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 891797948303196180) (lf 31339772813337) (lf 31339772813337)) (lf 1876163) (lf 878297595049787416))) (node (node (node (lf 10000343173) (lf 1008905283517022260) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 8264961087021922041886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 130851011411976) (lf 141300197728441) (lf 141300197728441)) (lf 1958063)) (node (node (lf 11476770955) (lf 7895918111459421437968) (lf 11476770955) (lf 11476770955)) (node (lf 3020251149) (lf 8265060173910305767468) (lf 3020251149) (lf 3020251149)) (node (lf 59928551661581) (lf 1153055654958497812) (lf 59928551661581) (lf 59928551661581)) (lf 3178761)) (node (node (lf 9731956877) (lf 7895909108658213191704) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 1008923970718318676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794709) (lf 9003056033251550101540) (lf 794709) (lf 794709)) (lf 3359067)) (node (node (lf 31337759301641) (lf 6420223628153316507676) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 15570526312) (lf 101717107974313) (lf 101717107974313)) (lf 7315693605) (lf 878297595318222876))) (node (node (node (lf 2617368583) (lf 1008916274136809539) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 7895981175048344272936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 8781541966586139164680) (lf 46734412161093) (lf 46734412161093)) (lf 134706416615604)) (node (node (lf 112710479093899) (lf 7527046280379342618640) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 8265042160611307880494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663175) (lf 17181212708) (lf 1663175) (lf 1663175)) (lf 3473693)) (node (node (lf 46731190542357) (lf 7379454317788934766616) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 698136016963354636) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 9076843020541638803512) (lf 1810587) (lf 1810587)) (lf 3391869)) (node (node (lf 237595) (lf 7084333436405832597532) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 828753601303609382) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7047274567) (lf 819744752982736926)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297596391964716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 7896107269240841109532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 1062958374113345606) (lf 499757) (lf 499757)) (lf 128108541542600)) (node (node (lf 79791760605864921497911300) (lf 6346364587667236257808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 1008898681950863400) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 1153051256375050252) (lf 1646665) (lf 1646665)) (lf 860217)) (node (node (lf 17043571204103) (lf 7379517363785671557136) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959233624260750) (lf 1008905279020630068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 135253084520516) (lf 14430134419) (lf 14430134419)) (lf 3391797)) (node (node (lf 47830836387863) (lf 6715425574329711493144) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 882790748645785614) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338079) (lf 1153056760107286632) (lf 6510338079) (lf 6510338079)) (lf 900809545336029200))) (node (node (node (lf 1089541) (lf 864786796906020910) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 7895981169550786134046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 7305550239107557474312) (lf 12953575599) (lf 12953575599)) (lf 130307497500845)) (node (node (lf 110511187435657) (lf 7379400270195359711248) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 8264961094718503436332) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1153030365788028942) (lf 128106595147913) (lf 128106595147913)) (lf 17248813248)) (node (node (lf 11745222795) (lf 963849490866536464) (lf 11745222795) (lf 11745222795)) (node (lf 4362412049) (lf 963875879145603136) (lf 4362412049) (lf 4362412049)) (node (lf 135254360342726) (lf 135255903092846) (lf 135254360342726) (lf 135254360342726)) (lf 3227973)) (node (node (lf 118208171532435) (lf 918817892505059352) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 1098963531162615828) (lf 4362543159) (lf 4362543159)) (lf 1892547) (lf 89620398899224))) (node (node (node (lf 11074117765) (lf 1008906378532118582) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 900806792530427934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922748) (lf 7305649318299359805448) (lf 140750441922748) (lf 140750441922748)) (lf 16577896691)) (node (node (lf 42333143932939) (lf 6641584550441164013584) (lf 42333143932939) (lf 42333143932939)) (node (lf 3020201997) (lf 810743596075876398) (lf 3020201997) (lf 3020201997)) (node (lf 12249124504285601153036) (lf 134150485868566) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3326217)) (node (node (lf 1543675923) (lf 6420178589958019465240) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 10402988040) (lf 64325255864341) (lf 64325255864341)) (node (lf 696345) (lf 8707691956389057855526) (lf 696345) (lf 696345)) (lf 3375457)) (node (node (lf 1677893641) (lf 7527028272577902870556) (lf 1677893641) (lf 1677893641)) (node (lf 101717107875993) (lf 16375513115) (lf 101717107875993) (lf 101717107875993)) (lf 15906709733) (lf 878307490923020316))) (node (node (node (lf 9597689991) (lf 112163272949836) (lf 9597689991) (lf 9597689991)) (node (lf 2751782949) (lf 7895990182247599030312) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 9003056017858387312648) (lf 125907571875973) (lf 125907571875973)) (lf 16443539636)) (node (node (lf 112709673787525) (lf 6641611572038928285712) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 963865983540953134) (lf 1433647) (lf 1433647)) (node (lf 1958031) (lf 130853024677926) (lf 1958031) (lf 1958031)) (lf 3408159)) (node (node (lf 83418980840614172431630340) (lf 6641602569237720039448) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 738675560435449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120960373571738) (lf 9076897063737167347768) (lf 120960373571738) (lf 120960373571738)) (lf 3506557)) (node (node (lf 1269907) (lf 7895990175650529263644) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 1062940781927301158) (lf 1548443) (lf 1548443)) (lf 7986798663) (lf 86867056287774)))) (node (node (node (node (lf 1335429) (lf 900827139401121836) (lf 1335429) (lf 1335429)) (node (lf 104464276209806) (lf 1008892084881096732) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953559197) (lf 140750777180230) (lf 12953559197) (lf 12953559197)) (lf 128108541313192)) (node (node (lf 84122371432583) (lf 7084234350616960499728) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 7527055302971760164908) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 1153003977508569102) (lf 7047028807) (lf 7047028807)) (lf 208914994659388)) (node (node (lf 9961448974183116652550) (lf 8264961079325340647440) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385069) (lf 7527172402059630149686) (lf 385069) (lf 385069)) (node (lf 7852433429) (lf 134153707094086) (lf 7852433429) (lf 7852433429)) (lf 3424567)) (node (node (lf 30238650327047) (lf 7896017195049270280216) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010591510958326464662) (lf 1071941932995690510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821469) (lf 1153056760509939822) (lf 17248821469) (lf 17248821469)) (lf 963877532305375248))) (node (node (node (lf 4630585349) (lf 963877534318641198) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 7895990176750040891422) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 8707538817509052563464) (lf 12819292319) (lf 12819292319)) (lf 130307833036972)) (node (node (lf 7379382255801213173892) (lf 8264843985735028801552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 82473304375316) (lf 15638012041) (lf 15638012041)) (lf 3219847)) (node (node (lf 11745353871) (lf 6198808653873847435288) (lf 11745353871) (lf 11745353871)) (node (lf 11215908652483279650832) (lf 7896125307828606435400) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1108003719927611542) (lf 8560036937906308562980) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211591)) (node (node (lf 6715326495144419672198) (lf 1008889885857841176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 891797948437413910) (lf 4362543157) (lf 4362543157)) (lf 1925283) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 105564055699520) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 8265060166213724373022) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 7305658325498614562824) (lf 581699) (lf 581699)) (lf 16309182643)) (node (node (lf 42333143932933) (lf 756683907872915472) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 819750795330633774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480325) (lf 91270471270436) (lf 15906480325) (lf 15906480325)) (lf 3162383)) (node (node (lf 12013723795) (lf 7526983234382605828120) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 882790748243132424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792315561036808216) (lf 8781713119864653971494) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3285391)) (node (node (lf 101715094462613) (lf 7084324429206577840156) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 828752501791981604) (lf 106115288604825) (lf 106115288604825)) (lf 16443613413) (lf 85767544659996))) (node (node (node (lf 10134610055) (lf 1008918479804039244) (lf 10134610055) (lf 10134610055)) (node (lf 3825541159) (lf 8264952085320225423400) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 1153052355618258952) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577880279)) (node (node (lf 95118293049477) (lf 7527055287578597376016) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 7896026217641687826484) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679561) (lf 108863999754296) (lf 1679561) (lf 1679561)) (lf 3195173)) (node (node (lf 86321931657349) (lf 7527046284777389129752) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 891797947766325260) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 9003074065242245660740) (lf 794717) (lf 794717)) (lf 734172510832263184)) (node (node (lf 10478164998020038606868) (lf 7896017197248293535772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 882806692436803640) (lf 1466539) (lf 1466539)) (lf 16577798375) (lf 774711505823563816)))) (node (node (node (node (lf 1335431) (lf 94563637682220) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 756691604454309918) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 1108013062084804712) (lf 1564735) (lf 1564735)) (lf 16040943787)) (node (node (lf 110511187370119) (lf 7895891089861657165840) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 7379508371979579588652) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899512329) (lf 127552879132686) (lf 4899512329) (lf 4899512329)) (lf 17249001663)) (node (node (lf 87420906365063) (lf 7896071233846752313360) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461201) (lf 8265105215404137693238) (lf 4362461201) (lf 4362461201)) (node (lf 7986667591) (lf 134155988795496) (lf 7986667591) (lf 7986667591)) (lf 3350935)) (node (node (lf 118207768879251) (lf 7896026202248525037592) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 10403086356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843811) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 900827139937992756) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 7896017198347805163550) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 107761266884616) (lf 1564831) (lf 1564831)) (lf 16040943791)) (node (node (lf 7379454317793767399556) (lf 6715326490739862650896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 7896107278036934131756) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 129752305074196) (lf 15772262603) (lf 15772262603)) (lf 3350935)) (node (node (lf 1140973581) (lf 6715317487938654404632) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 8265105225299742343240) (lf 12148170899) (lf 12148170899)) (node (lf 712777) (lf 8560118002699601379364) (lf 712777) (lf 712777)) (lf 3457357)) (node (node (lf 7896026205551489900678) (lf 7379409283991684235292) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543145) (lf 11141341222) (lf 4362543145) (lf 4362543145)) (lf 1876069) (lf 878294296783290396))) (node (node (node (lf 1543577607) (lf 918844280247222339) (lf 1543577607) (lf 1543577607)) (node (lf 127004935774343) (lf 6420241649148895789096) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 1153022668803866632) (lf 1630403) (lf 1630403)) (lf 958517)) (node (node (lf 86321394720907) (lf 6641602564839673528336) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 864786791604420654) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 129753378816036) (lf 15906480269) (lf 15906480269)) (lf 3293461)) (node (node (lf 1220629) (lf 6346436649659320827928) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1071941932593037320) (lf 103916265447573) (lf 103916265447573)) (node (lf 778315) (lf 1153029269094957112) (lf 778315) (lf 778315)) (lf 3449251)) (node (node (lf 84122707067016) (lf 7895981168451274506268) (lf 84122707067016) (lf 84122707067016)) (node (lf 864792845495894168) (lf 1062939682415673380) (lf 864792845495894168) (lf 864792845495894168)) (lf 16443547813) (lf 1008913529384468508))) (node (node (node (lf 13355901063) (lf 123156241842260) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 7527136365566029725736) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 101164465455116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577650871)) (node (node (lf 6346382602072256233604) (lf 6715425569931664982032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 864790090139303988) (lf 131403384971407) (lf 131403384971407)) (node (lf 1646737) (lf 134152767569976) (lf 1646737) (lf 1646737)) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 6641611576436974796824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 1098963530625744908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761933) (lf 8707908146763358076998) (lf 761933) (lf 761933)) (lf 878294295977984016)) (node (node (lf 990878240020267148) (lf 7896026204447548293148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 1098979474550980664) (lf 1548349) (lf 1548349)) (lf 16577781959) (lf 819747494782369827))))) (node (node (node (node (node (lf 548869) (lf 107213658685480) (lf 548869) (lf 548869)) (node (lf 10551816850382935736334) (lf 7896071240443822080028) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 1098986071620747332) (lf 4094074909) (lf 4094074909)) (lf 860201)) (node (node (lf 40133852274697) (lf 5756068777307456864272) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 8265042157312772997160) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 134149814779916) (lf 15503909063) (lf 15503909063)) (lf 974905)) (node (node (lf 7527046286980976582788) (lf 7896017190651223769104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 918833285667848244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101141137) (lf 129755526299716) (lf 15101141137) (lf 15101141137)) (lf 3457325)) (node (node (lf 810733705035423876) (lf 783709903683698712) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107859607) (lf 738675560569667598) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 1153051262549065832) (lf 14832738461) (lf 14832738461)) (lf 819744752043212816))) (node (node (node (lf 1335443) (lf 810743601377476654) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 1108016360619688046) (lf 4228309023) (lf 4228309023)) (lf 7315497005)) (node (node (lf 110511187370117) (lf 6420169578360718196752) (lf 110511187370117) (lf 110511187370117)) (node (lf 828755251310133384) (lf 7379517379178834346028) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 1153011674090078222) (lf 110514274869385) (lf 110514274869385)) (lf 17181819070)) (node (node (lf 11745239183) (lf 918813494458548240) (lf 11745239183) (lf 11745239183)) (node (lf 4362444817) (lf 918839882737614912) (lf 4362444817) (lf 4362444817)) (node (lf 118211661586583) (lf 135255768875116) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 118207768879239) (lf 8265006119719660945432) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 1044920335634071572) (lf 3825655861) (lf 3825655861)) (lf 1876131) (lf 810737553325326360))) (node (node (node (lf 11074084997) (lf 1008905279020490804) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7379562407478526738462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 134149546344456) (lf 106115624304824) (lf 106115624304824)) (lf 909421)) (node (node (lf 11476787339) (lf 8264852992934283558928) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 1008900880974118956) (lf 7315234859) (lf 7315234859)) (node (lf 12249124504285601153092) (lf 107762206408726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3211529)) (node (node (lf 9731956873) (lf 8264843990133075312664) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 698134917183275016) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 1153051257985663012) (lf 6510256153) (lf 6510256153)) (lf 3391835)) (node (node (lf 1677910025) (lf 6641584557038233780252) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 15838576667) (lf 101717107974297) (lf 101717107974297)) (lf 7852564549) (lf 810737553593761820))) (node (node (node (lf 4764852231) (lf 1008916280780783688) (lf 4764852231) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 8264916056523206393896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336097181701) (lf 9076689871766028861448) (lf 42336097181701) (lf 42336097181701)) (lf 16443654324)) (node (node (lf 112711552835723) (lf 774698306382430224) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 918829987132964910) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663119) (lf 101166210285606) (lf 1663119) (lf 1663119)) (lf 3490077)) (node (node (lf 46732801155093) (lf 7527028270378879615000) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 698139315498287116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 9003074058645175894072) (lf 1728715) (lf 1728715)) (lf 3416479)) (node (node (lf 253979) (lf 7379481341585722294300) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 882796796832153638) (lf 1564861) (lf 1564861)) (lf 7047274535) (lf 900827138461597726)))) (node (node (node (node (lf 1106053) (lf 810742501865848876) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 8265042150715703230492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499741) (lf 1071965573368102982) (lf 499741) (lf 499741)) (lf 128108541542568)) (node (node (lf 79791760605869319544422404) (lf 6420151563962208682000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046897705) (lf 8265105207707556298792) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1153052355886694412) (lf 4899528773) (lf 4899528773)) (lf 1693418338862825528)) (node (node (lf 25840603766799) (lf 7527091316375616405520) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485289) (lf 8265105214304626065460) (lf 3154485289) (lf 3154485289)) (node (lf 1089988771729391762) (lf 17181474884) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3424565)) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 891797947900542990) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 1153052362329145452) (lf 6376054815) (lf 6376054815)) (lf 900827137522073616))) (node (node (node (lf 872488965) (lf 900827139535339566) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 8264916051025648255006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 1152999579059339272) (lf 12953575583) (lf 12953575583)) (lf 130307833233612)) (node (node (lf 110512261177481) (lf 7526974222785304559632) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 7379562415175108132908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 1153051256509267982) (lf 15638012101) (lf 15638012101)) (lf 3162371)) (node (node (lf 96217938911367) (lf 1008885487811330064) (lf 96217938911367) (lf 96217938911367)) (node (lf 532521) (lf 1008911876090396736) (lf 532521) (lf 532521)) (node (lf 118211594469526) (lf 135256305746036) (lf 118211594469526) (lf 118211594469526)) (lf 3293509)) (node (node (lf 100615985488007) (lf 7896125281440327368728) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655849) (lf 10403102742) (lf 3825655849) (lf 3825655849)) (lf 1892515) (lf 83568521404440))) (node (node (node (lf 13221601413) (lf 1008913531129298998) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 8265042151815214858270) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922744) (lf 8707601867903835865096) (lf 140750441922744) (lf 140750441922744)) (lf 16443662547)) (node (node (lf 24740957921293) (lf 6715371526736136437776) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234853) (lf 7896017207143898185774) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 135249997512726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3195149)) (node (node (lf 10134659219) (lf 6641539518842936737816) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 738675560167014408) (lf 64324987297813) (lf 64324987297813)) (node (lf 794697) (lf 1153022670817132582) (lf 794697) (lf 794697)) (lf 3408225)) (node (node (lf 3825410069) (lf 7895963154052764991516) (lf 3825410069) (lf 3825410069)) (node (lf 106115288703145) (lf 16375832692) (lf 106115288703145) (lf 106115288703145)) (lf 16443580645) (lf 900805692213452828))) (node (node (node (lf 10134560903) (lf 963882483530252364) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 8264925063722461151272) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 1153049057083326472) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 2023543)) (node (node (lf 95118293082253) (lf 6715398548333900709904) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 1008901980485746734) (lf 3154436111) (lf 3154436111)) (node (lf 13624729743) (lf 135251071254566) (lf 13624729743) (lf 13624729743)) (lf 3440927)) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 747682759690207244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 1153055657374416952) (lf 1810525) (lf 1810525)) (lf 3539325)) (node (node (lf 1269899) (lf 8264925057125391384604) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1071947981182058534) (lf 1564851) (lf 1564851)) (lf 7986798631) (lf 107212987596830)))) (node (node (node (node (lf 1597573) (lf 918828892922937388) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 8265105201110486532124) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 1062977065811017832) (lf 12685058221) (lf 12685058221)) (lf 128108407095464)) (node (node (lf 92918464454791) (lf 7379382255796850196496) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 783720898799976492) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528713) (lf 91268994875406) (lf 4899528713) (lf 4899528713)) (lf 208914457788476)) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461225) (lf 8265042165009354391606) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 135253218738246) (lf 64327135043605) (lf 64327135043605)) (lf 3359035)) (node (node (lf 47832447049751) (lf 8264952076524132401176) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1098963530759962638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17181712604) (lf 1153056760912593012) (lf 17181712604) (lf 17181712604)) (lf 1008885487811190800))) (node (node (node (lf 1409392645) (lf 1008901984982138926) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 8264925058224903012382) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 90169080578056) (lf 1564855) (lf 1564855)) (lf 1067481769849749676)) (node (node (lf 7379454313395251101828) (lf 6198817656675055681552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 8265006130714777223212) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 101165002326036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3260675)) (node (node (lf 6420178585566483398790) (lf 6346382606463792283672) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 8265060189303468556360) (lf 1466419) (lf 1466419)) (node (lf 712789) (lf 8707610890496253411364) (lf 712789) (lf 712789)) (lf 3227975)) (node (node (lf 7895918115861830975622) (lf 8265105198911463276568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 1044920335768289302) (lf 3825639465) (lf 3825639465)) (lf 1990851) (lf 734173611149213724))) (node (node (node (lf 7231862348606289805445) (lf 105558753960000) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 963857187447930910) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8707610875103090622472) (lf 614467) (lf 614467)) (lf 1108019665060905138)) (node (node (lf 42334217805837) (lf 7895963147455695224848) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 7896026214343152943150) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 101166076067876) (lf 13758931085) (lf 13758931085)) (lf 3211535)) (node (node (lf 14161207443) (lf 711652309645639704) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 891797947497889800) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 1153051258119880742) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 101715094462601) (lf 7379472334386467536924) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992488) (lf 882795697320525860) (lf 864792845495992488) (lf 864792845495992488)) (lf 15906676933) (lf 107212853379100))) (node (node (node (lf 11208351879) (lf 117658683621460) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 819747496795750440) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878448541828) (lf 78074720927756) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577880247)) (node (node (lf 112710479093893) (lf 783705505637187600) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 8264961099116549947444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843405) (lf 127555697705016) (lf 1843405) (lf 1843405)) (lf 3227941)) (node (node (lf 99516339658901) (lf 774702704428941336) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 1044920335097200652) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 1153051260133146692) (lf 6510321693) (lf 6510321693)) (lf 878287698908119056)) (node (node (lf 10478164998020038606860) (lf 8264952078723155656732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 891813891691561016) (lf 1466523) (lf 1466523)) (lf 15638257863) (lf 878296496611885096)))) (node (node (node (node (lf 1597575) (lf 107213927120940) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 7895963155152276619294) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1071986464089030764) (lf 4362592311) (lf 4362592311)) (lf 1071986469458493610)) (node (node (lf 110512261111943) (lf 8264825971336519286800) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 7527082324569524437036) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 129751902421006) (lf 57729259970569) (lf 57729259970569)) (lf 17248936127)) (node (node (lf 96216999387271) (lf 8265006115321614434320) (lf 96216999387271) (lf 96216999387271)) (node (lf 532527) (lf 7527172407557188288576) (lf 532527) (lf 532527)) (node (lf 5839052823) (lf 135255500439656) (lf 5839052823) (lf 5839052823)) (lf 3375425)) (node (node (lf 87421443301511) (lf 8264961083723387158552) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 747682760227078164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 878294296514854936))) (node (node (node (lf 4630683653) (lf 918833290969448500) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 8264952079822667284510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 108860778528776) (lf 1581121) (lf 1581121)) (lf 1958119)) (node (node (lf 1138699) (lf 7379409277394614468624) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8265042159511796252716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 134150351650836) (lf 1925323) (lf 1925323)) (lf 3514795)) (node (node (lf 1140973577) (lf 7084252369413516525592) (lf 1140973577) (lf 1140973577)) (node (lf 16308936883) (lf 963882476215369804) (lf 16308936883) (lf 16308936883)) (node (lf 5839069209) (lf 8707691955289546227748) (lf 5839069209) (lf 5839069209)) (lf 3490125)) (node (node (lf 1253401) (lf 711654508668895260) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 12349300792) (lf 4362543129) (lf 4362543129)) (lf 7047258181) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 109964249694280) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 6641602578033813061672) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 8707745983091911983112) (lf 1663171) (lf 1663171)) (lf 7852433461)) (node (node (lf 95117487743115) (lf 6715389541134645952528) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 7896071250339426730030) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 130852890460196) (lf 130305886822541) (lf 130305886822541)) (lf 3375389)) (node (node (lf 15944596496403) (lf 6420223625954293252120) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 1098963530357309448) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287955020955674) (lf 1153030368606601272) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3187075)) (node (node (lf 101165338640532) (lf 8264916049926136627228) (lf 101165338640532) (lf 101165338640532)) (node (lf 516157) (lf 1071946881670430756) (lf 516157) (lf 516157)) (lf 15369543845) (lf 756694358199435294))) (node (node (node (lf 13356032135) (lf 123151745450051) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 7896071247040891846696) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 107761535320076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1112522164304265398)) (node (node (lf 7526974222789667537028) (lf 7084360451406527102992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 8265006135112823734324) (lf 131404458746023) (lf 131404458746023)) (node (lf 1843345) (lf 135252279214136) (lf 1843345) (lf 1843345)) (lf 3211559)) (node (node (lf 702645114753925252) (lf 6715398552731947221016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 1107970729880502284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1153051260267364422) (lf 6241755165) (lf 6241755165)) (lf 774708755769425936)) (node (node (lf 990895282651873428) (lf 8264961085922410414108) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 891820488761327684) (lf 4362575925) (lf 4362575925)) (lf 16577781927) (lf 878307491728326696))))) (node (node (node (node (node (lf 90119) (lf 1008913530189774888) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 8265006121918684200988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499765) (lf 1107993270875504708) (lf 499765) (lf 499765)) (lf 128108608430249)) (node (node (lf 79790579942186610048679940) (lf 5829855753602429288464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 8265060171711282511912) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 135249326424076) (lf 14430036103) (lf 14430036103)) (lf 958569)) (node (node (lf 1171471) (lf 8264952072126085890064) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 8265060178308352278580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123158994157712) (lf 130855037943876) (lf 123158994157712) (lf 123158994157712)) (lf 3244337)) (node (node (lf 1237015) (lf 7895990173451506008088) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 747682759824424974) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135041180) (lf 9076897090125446414440) (lf 123160135041180) (lf 123160135041180)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 819750800632234030) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 76974940848136) (lf 4228243487) (lf 4228243487)) (lf 7315497005)) (node (node (lf 110512261111941) (lf 6641530507245635469328) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 7527091331768779194412) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012103) (lf 1153012773601722382) (lf 15638012103) (lf 15638012103)) (lf 16510730430)) (node (node (lf 96217938911371) (lf 7896125277042280857616) (lf 96217938911371) (lf 96217938911371)) (node (lf 532525) (lf 7896125303430559924288) (lf 532525) (lf 532525)) (node (lf 135804116164759) (lf 17181802604) (lf 135804116164759) (lf 135804116164759)) (lf 3178821)) (node (node (lf 118209782161559) (lf 900803493995544600) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 1062934734143586324) (lf 35737953558569) (lf 35737953558569)) (lf 1925351) (lf 900827138058944536))) (node (node (node (lf 13221568645) (lf 1008913530995081268) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 864777995511398430) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 135249057988616) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 909417)) (node (node (lf 7453250302387237781643) (lf 6346436645261274316816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052438445024641036) (lf 108861718052886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3227913)) (node (node (lf 9731940489) (lf 6198817661073102192664) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 698136016694919176) (lf 31339638464533) (lf 31339638464533)) (node (lf 696393) (lf 1153052357497307172) (lf 696393) (lf 696393)) (lf 3490139)) (node (node (lf 3825410071) (lf 6715371533333206204444) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719529) (lf 15838961772) (lf 106115288719529) (lf 106115288719529)) (lf 7852564517) (lf 819744752848519196))) (node (node (node (lf 2617434119) (lf 112161125466188) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 7379481348182792060968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 1153030365385375752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 134706416615604)) (node (node (lf 86321394720901) (lf 7895981161854204739600) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 7896125293534955274286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958087) (lf 127554489745446) (lf 1958087) (lf 1958087)) (lf 3522845)) (node (node (lf 46732801187861) (lf 8264898033328603856920) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 698140415009931276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 1153051259327840312) (lf 1728667) (lf 1728667)) (lf 3441021)) (node (node (lf 1286299) (lf 7527055294175667142684) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 891803996086911014) (lf 1548467) (lf 1548467)) (lf 7449927751) (lf 918841536971112478)))) (node (node (node (node (lf 1138821) (lf 819749701120606252) (lf 1138821) (lf 1138821)) (node (lf 87421510402190) (lf 8265060165114212745244) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559221) (lf 1098987171132375110) (lf 12953559221) (lf 12953559221)) (lf 1049465172316979368)) (node (node (lf 79791760605869320014209030) (lf 6641512492847125954576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 7084333445201925619756) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 81373390077966) (lf 57729259987013) (lf 57729259987013)) (lf 208914994790492)) (node (node (lf 81604190059559036492267526) (lf 819734302656217104) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362461229) (lf 7379562420672666271798) (lf 4362461229) (lf 4362461229)) (node (lf 7852433477) (lf 127556637229126) (lf 7852433477) (lf 7852433477)) (lf 3359031)) (node (node (lf 30238650327059) (lf 7379508360984463310872) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 1044920335231418382) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1153055660864077932) (lf 1843297) (lf 1843297)) (lf 918841536031588368))) (node (node (node (lf 1409359877) (lf 918841538044854318) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 7379481342685233922078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 81372987424776) (lf 1581247) (lf 1581247)) (lf 130307833233580)) (node (node (lf 110512261243017) (lf 702640712344371216) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1153052356020912142) (lf 13490495625) (lf 13490495625)) (lf 3187075)) (node (node (lf 10671480967) (lf 8265105194513416765456) (lf 10671480967) (lf 10671480967)) (node (lf 335889) (lf 8265105220901695832128) (lf 335889) (lf 335889)) (node (lf 135254360342678) (lf 17181868148) (lf 135254360342678) (lf 135254360342678)) (lf 3342661)) (node (node (lf 118208171532423) (lf 8265060162915189489688) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 738675561106538518) (lf 3825655833) (lf 3825655833)) (lf 1990891) (lf 107212584943640))) (node (node (node (lf 11074183301) (lf 900825483422752832) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 918821191039942686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906360) (lf 9002749773083725561864) (lf 140750441906360) (lf 140750441906360)) (lf 16577880275)) (node (node (lf 42333143965709) (lf 7379454313390888255504) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234829) (lf 8264952088618760306734) (lf 7315234829) (lf 7315234829)) (node (lf 12249124504285601103884) (lf 1153030366324899862) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3244301)) (node (node (lf 12013707411) (lf 6715326495137909162008) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 747682759421771784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794649) (lf 8707908129171172032550) (lf 794649) (lf 794649)) (lf 3514795)) (node (node (lf 3825410057) (lf 8264898035527627112476) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 16510050422) (lf 106115288703129) (lf 106115288703129)) (lf 15638241477) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 1008918477656555596) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 810740297540993064) (lf 22542605918217) (lf 22542605918217)) (node (lf 918844288368394372) (lf 9003074032256896827400) (lf 918844288368394372) (lf 918844288368394372)) (lf 7986798647)) (node (node (lf 112710479126669) (lf 7084333429808762830864) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8265105211006091182126) (lf 7449468967) (lf 7449468967)) (node (lf 16040648847) (lf 17181229094) (lf 16040648847) (lf 16040648847)) (lf 3522847)) (node (node (lf 99516071190675) (lf 7084324427007554584600) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 828747552983023628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 8707755023276515573828) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 1098969578946330662) (lf 1564843) (lf 1564843)) (lf 6912794663) (lf 1008893184392585246)))) (node (node (node (node (lf 1138823) (lf 918841537910636588) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 6346436652957855711262) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 1071984265065775208) (lf 12685058205) (lf 12685058205)) (lf 16040960235)) (node (node (lf 110510650499207) (lf 7526956208386795044880) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335497) (lf 7895990184446622285868) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 101164599672846) (lf 57729259986953) (lf 57729259986953)) (lf 1711431637323710524)) (node (node (lf 96216999387275) (lf 7527136352371890192400) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154452497) (lf 8265060179407863906358) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726246480931749908) (lf 17181491270) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3391803)) (node (node (lf 87421443301523) (lf 7084369463003828371480) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 1107970730014720014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843877) (lf 1008913528579162128))) (node (node (node (lf 2483134469) (lf 1008913530592428078) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 7379508364282998194206) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 91268592222216) (lf 12819226783) (lf 12819226783)) (lf 130307430383788)) (node (node (lf 7379454317793297612932) (lf 6346391609265000529936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7527172396562072010796) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 107762072190996) (lf 1663051) (lf 1663051)) (lf 3293443)) (node (node (lf 1187857) (lf 6420169582758764707864) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 963880277192114248) (lf 3691421747) (lf 3691421747)) (node (lf 5839167513) (lf 9002758795676143108132) (lf 5839167513) (lf 5839167513)) (lf 3293511)) (node (node (lf 7896026205551489900690) (lf 6198817663272125448220) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 1098963531296833558) (lf 3825639449) (lf 3825639449)) (lf 1990819) (lf 878288799225069596))) (node (node (node (lf 1105927) (lf 1008911876090257472) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 1008893184392724510) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 9002758780282980319240) (lf 680003) (lf 680003)) (lf 2007157)) (node (node (lf 80999653353768227677749252) (lf 8264898028930557345808) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8264961095818015064110) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906611405) (lf 107763145932836) (lf 15906611405) (lf 15906611405)) (lf 3244303)) (node (node (lf 14161436819) (lf 7895918115857467949080) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 1044920334828765192) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 1153052357631524902) (lf 761931) (lf 761931)) (lf 3252619)) (node (node (lf 101715094446217) (lf 7527046286976412385308) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 891802896575283236) (lf 864792845495992472) (lf 864792845495992472)) (lf 15906676901) (lf 963859940924637212))) (node (node (node (lf 13355835527) (lf 117653516222531) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 7896026211044618059816) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (lf 16577781975)) (node (node (lf 112711552835717) (lf 7895990169053459496976) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 7379562419573154644020) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679505) (lf 129754720993336) (lf 1679505) (lf 1679505)) (lf 3309861)) (node (node (lf 99516071190661) (lf 7895981166252251250712) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 1062934733606715404) (lf 65424767508519) (lf 65424767508519)) (node (lf 761941) (lf 1153052359644790852) (lf 761941) (lf 761941)) (lf 878288798419763216)) (node (node (lf 103914386137229) (lf 7379517370382741323804) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 1044936279022436408) (lf 1400987) (lf 1400987)) (lf 15638257831) (lf 783718705078321192)))) (node (node (node (node (lf 1204363) (lf 963864884028997667) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8264898036627138740254) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 1099008059235991579) (lf 4362592303) (lf 4362592303)) (lf 1941613)) (node (node (lf 84122371432581) (lf 5829873768000938803216) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160357) (lf 810742496564248620) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028745) (lf 130851414065166) (lf 7047028745) (lf 7047028745)) (lf 17181884654)) (node (node (lf 9731956871) (lf 900799095949033488) (lf 9731956871) (lf 9731956871)) (node (lf 385041) (lf 900825484228100160) (lf 385041) (lf 385041)) (node (lf 7986667543) (lf 17181769832) (lf 7986667543) (lf 7986667543)) (lf 3408193)) (node (node (lf 100615985504407) (lf 7527136356769936703512) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 828747553519894548) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 774708756306296856))) (node (node (node (lf 4630814725) (lf 98966985932852) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 819741999237611550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 127552476479496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911023)) (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 918828887621337132) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 135249863294996) (lf 1663115) (lf 1663115)) (lf 3547567)) (node (node (lf 1140957193) (lf 7379400274593406222360) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1008918473160163404) (lf 12282388627) (lf 12282388627)) (node (lf 712729) (lf 1153022670682914852) (lf 712729) (lf 712729)) (lf 3424597)) (node (node (lf 13745439023113) (lf 7895918118056491204636) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 13154607172) (lf 3825541145) (lf 3825541145)) (lf 7047258149) (lf 878296495806578716))) (node (node (node (lf 4764803079) (lf 963880284506996808) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 7379472340983537303592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 1153029265873731592) (lf 1728707) (lf 1728707)) (lf 7852433461)) (node (node (lf 112709673787531) (lf 7084324422609508073488) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 8265006131814288850990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629901) (lf 134151425392676) (lf 130306960629901) (lf 130306960629901)) (lf 3391773)) (node (node (lf 29138736029715) (lf 6715371531134182948888) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025317) (lf 1107970729612066824) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 8707908139066776682552) (lf 1810643) (lf 1810643)) (lf 3219847)) (node (node (lf 101165338640520) (lf 6641611578635998052380) (lf 101165338640520) (lf 101165338640520)) (node (lf 516147) (lf 1098968479434702884) (lf 516147) (lf 516147)) (lf 9003074085041038983332) (lf 774708756708950046))) (node (node (node (lf 7305658333200028598407) (lf 123158389325908) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541157) (lf 8265006128515753967656) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 127552744914956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974965)) (node (node (lf 7527046280383705464964) (lf 7379508356586416799760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 900818887158333492) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101173961) (lf 17181376568) (lf 15101173961) (lf 15101173961)) (lf 3227943)) (node (node (lf 810733705035423890) (lf 7084333434206809341976) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93696104703966975552176150) (lf 698139315632504846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761885) (lf 1153052359779008582) (lf 761885) (lf 761885)) (lf 878296495001272336)) (node (node (lf 990895282651873420) (lf 7379562406379015110684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 1044942876092203076) (lf 4362575901) (lf 4362575901)) (lf 15503777959) (lf 900827139132686376))))))
set_option maxRecDepth 524288 in
private def p24643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bae0eb8eea9ddf116c03d852909113bb625c856a8da71d743694eeb808602da239c459009a11ca38ac76f0e2a0f8a774c14b0382144401e816a9d77085c13a8eba9dcf1b2c38d873908f3114c23c4ee586ea3af2771c42f1b453ace0348eb31d793b8610f8e089dbf074405b4ed180d23b42759ceb30e053b762e68e569db711642394ead8bde01a422983af0a7e3af4756847c9db311ec76bc1130dae1cd276ac5f30c193b4e2fb829b096239ea765c5650a550d6e22c804d1d950d5e1ad835707f13b462f58ead01213ad675a808c8123085c0484ecf86c205fa766c5ab0b5a00a2756cead0e6d3b2e26e84709d93148c2b54ec78bce11ea1c7c05f08f50e2e1c5838f07f1099610f82649cf7173c30840918bda39ea047c6170c610006047800101213b161c382649c53074c7144ec38bde398a753cea70c59399636f86ea8e5339943944ec183ee060a75fc0331d493af610b85ef04a138c62fb8e309d770bb41274eb988a6085c2f7825108fa3ade1b985190cf93ad63658eb38e361ce473b45eb88a617ac28d847c9d6310ec2674eaf9c161cca756c7490e013aae177824e9d5318bc753c5af0cc13a9622885c50a1e11a272ec45b094a3972751c64b0bb216e2750c51108d136c622c8db08a4317ac290847c9d3f0234364c7490d910e6e2fd807109110e661cc83ed07353a7602081411d153a6e2e686109d3310bc6ee47578dfe1b5e3ab86d686e3004400681b286db0dc41f3836c9c2312042954e0980fa382265ac4391c2119ae25685cf0c1506ee0e781cb196906de0dd8019036d19966978ce3069a330231bc21d009608f2319c66b0b4219922cfc6370b3e18ca382c7550e093a5e06080fa9d2b04a40144e9392a225341d0894e9d2310c41c94e8f8b6e00a2115c215006e0b44115421183d210b46d182111d1b05340c04e8b818203fa744c64b0ccd05560f481550ad5099e10f85fd04cd3a1e2158e148e330f8c39287188e271d6c3894e8585c20ba415a80fc842710dc10941ff83ce07fa741c0c101f93a060f681e701f939fe11082b50051398e02f8e629cfb368c1e9817a9cf70ddc128473188561112357c6c30d5e1cc423d4e79803616e273bc5ef08f7114c23d446d88b211b26b5c6870d1635aa73ac45300d211f2739c33907f139c61f583f705bd39be10f85f90b7139b637d86c29cd701ac71e4e698cb619644814e6781161bce3798e658ebe1b12383c7570e0d398e229847b01163986398875d0d85397e15983008e7f1d9c3ad873e9cbb011c239464f8b72193c2b54e5b8b1e1aaa72cc22505bd395e2f8860c9cab2f3c3428bbc9ca70ffc21f4e518ae61a3a233c45108cd393e3788e4d8eba1cc2725ce4b19ce09ac66c4e4b850609dc6694e49865e29b2723c2150455391620386909c8717c43054e41979e1a0c5e14e3f8d9e1bd271ec2b3018a04d2082c43b0d490406080800f020936ce2198db29c7719ec3514e3983ca10940c482088aaf102c3138694899f07a410844c98992155c267444f8d52061621786a482ff05fc0088184889b087402285db06be0a7412140bb889e0f9422640b98176003405c46b380a211ba358c00b0d661ac271bc5270ad538d621c86a69c67173c2364e31843e0e1414c82649c5f16fc11546db89ce327a350c4350d411ae635c86da85ef031417b81349c5b0ce41ca4e2b80a20602714c14d0371389e22c821d00a600a2712c4e30a4a15aa70bcb930ad51d462ee805308e11cb63a4872c8df31d7c37946ef829e0fe235dc6bb0df1031e0f680c68d7f1bbc2c886bf0ea11ba670b86e89c47099c2fc85fd0d4d38862fe82649c3f087c1334e1d82a606ca70dc14d03651b962c186e49c33190c09983069c2f1dbc3a54e1585660c1a702ce050b21384e1e98de0842707a409982129c07079c7014e118c861a92707c21f0bfe099a700c41308951cae39586cf8eae1b3a3a9c1e71c011b663a986d89c1b192c3304e0b8ebe1ca2704c5ff04c9381e36f874c9c0b1d8c3a64e038b0a380620981fe9bff1cb43a486f69bfb10446eb47418e521d7c3a04d9d8b0a3672370c70d0eb61b826fdc2b31b9137e6198831d11e137de32d84070d2537d630b862e9be71c343ad87669be30acc1814def8be6182a6f6c2b30c5608d417046158d0e1a2467a46138c26167430a4deb99f61a2c68d4de985be0fe41128335069d379e35e876a9bcb032430f8dd69b8f10246e34de38ec637426f0c411088937462028dd09bbf0f4c2224ddd879e3682185c3f30615376e07a81fe9bb3088411183f89baf0acc1724dd5834e076a6e9c1db06ae077a360c6c10e1e0df26e8c57f0cb61a4a6e7c41d1b7137366de843e9b971c7c36fc7650dbd3726118841505bd05560aa82108e171d94385478d88ba117c2b5478b8f1a1e2c0144dc78afe188c34a4dc58672370e159841507f137060f1857f03e536fe193833111c136f63b1871e9b77105c0ba81fc9b730cdc1be4db78796077a6dac57f0d2536ce0f4819f042136c62ec84729b5f1bc437dc75d0df51c8e35f87229b5b05340144dab83d2084a3b1c7650ec536a638e8da78ede1ba26d2c0c905c9368e1e68da1881e11126cfc41505c136760f380f90dcb10640ff46bd8d7a1b926cdc5af0b4e07a410881a1033e19f20fec1e703f936660f2858b084208226cbc0af03c1) (q (ReplayFast.packedGroup 6 0x6942984feb8cb2196c57f4fe99b6a19644d34fe78aee37da7f2c3610c653f2e21b8fca9fc7032472c4fe182c207ca7efc337080e196c6fb81611be60d427eec7631bed3f6e1f982e09fb310bc354844a9faf15dc32c86929fab19646da4fd38856112a7e8c42b060d3f3e2c18ef49f9b0cdc38a4fcb824236aa7e4c3d301753f1e3548fc5885e380238dc71b0ed53f0e3b4873b09953f0607681fe9f7f17547dec2df1f770adc3164fb98ba6198c2d7862c9f6f10a41e08da0847b013c11e4fb584a60c0211fc5d1047d1d4e2c187529f67160c0ff4e6180ba12542f7808d1cc211f27d8c5c91ec11d9625587649ae717342e78d729f5f016409e80869f5b07247af86f3000136b60398dac9f5717bc1274fa99ec204fc7334fa7829e0d0a7d2c031027e399c7c44fa3827e00027d0c5f10ba2183a7cfc033039e3bc67788ea49f3b174430645c58a2a1712794c0751e513b060248ec10306376406d46678b5e199a7cdc6c30df61d527a3c02f09363d1a1a3c34704513e6614085c7069a021c7cbc6f304593dce0278f729e0717247814f958b9a0a6472b4f938916182a760c0491d813e462ee80531e793e3e03c838504c93e3602785db06ca090a7c5c04d08dd0bf609e8e6285f30bf417c4f898b7e3d827c3c5dd00a611d27c2c02d1cc5186e30d82bc9dfb00b402c8efc9f070a447044f818bba014c76d4f31809a3cc27bfc4a108e53df62e784ad08e53dee0298f3e9b6301446d84f798066398a7bbc4c11c653dd62518eda9e7f0a5479f44ed89da15aa755c5e91d553dce14f85d106ba090a7b8c5e90e9d18761a4861c9edf17343054f6d8b92119a30ec5c7045912ee25d861c9ed70ce41cb4f418a223d027b4c5e9049d3d9e2ff82629ecb01647638e6101113d8e0318f5a9ec300dc1658e469ebf00f41a3822c9ebb019c1ba82509eb702fc09d87569eb3176c1214f57867210c41cb4f55882a375a7a9c19b02b13d4603681d5016d3d3e150804500de3cfa7a6c5d1048139762e78e5c9e9700fc2e48f47068e1aee39786bb04593d2603485ef1d553d1e28884689e8b3c343784f43850612647a0c5c91c8e37fc2344f3f8bee174479ec26504c6090c6e282409e7717741214921924222540c588bc9e7310442228f3787de0b9279ac04708dd3ba6022823c94ef00f4228814b00163ba21ccc39f07320dd453b4f3382ea105c2c281fc9e6313542374f03807e3c0c1164f2f8bca09f41274f2d8d5611043534f2b85fe17e470f4f2985fe373a793c3c90889186616c86191e393c96260862c9e47019476382f11dad3c8619c836685f30be41fc42bb857616e278fc5a70c593c7606182bc9e3710bc225472b8b8202fc01c82cf01b21cac2334f19885a36aa78bc5f11e253c562c28ef49e27172c3064f11886a0fe2787c5d508e90e0e1c181b89e1b393473b47498c2e1d222e2c5c508d13c2e4b18a8303162862784c2ed049d3c1602385cf08e11d5e17687568c2317cc3084ef5882607f2759c3751d653b964858195124134ee19d81589a670a6c03780b49a6334cc69d82771a613abe757847c8ecb01c43b24ebb808e3ae62e78eda9d5b10cc1064ea397ae15aa717c06305da17941274e2380ca1c0a6f5c5d508e1036e06d80288e0739dc2f782ed0e05376e2c181fa8eaf044c3ab824e8e071ce4381824e9a670a341398d329b9f17e413146d9887636aa005c6d900151dbe2ff84888ecb17d4244475f80d23ae23aec5511d591d6e10f8e228c2b18546f5475580b23bd23a7c05d1d751d2622c8ea28a43114c290474780d23b923a2c2151c5d07ce0f181f2840b0794102420b83ca082a3a1c5851bb508be10a822e84530854114422d842a08b20fac1e303e907c60f181f08e7b0e846e7420983ca0822103c1e5040d092e10b824a88fb114c23e424f842e093a126c217049911fe229847e8e4b126478246e78e4a1b9a38bc74f0e2d1c6e3a7873c8d971c6c36546b78e921ada39bc7490e6d1b463a486d08e771d5439d470d8eb61c3235ac7650d690f8e3b283e28abb1dbc2ae470f8ede1c3a366c75f0d991ab63ae86ac8abb1d0c2ae47178e8e157235ac7450ab90f8e38b83e280171ad400546ad8d5a002a35bc6b700153aa62e98ea89e0f16bc3174ec780ca3b1a75ec0691d790e6e22d839a8457170c1154e7780d239da359c4590d653bbe2158de09c67116471942f780ea0bda372c1e70dc905660f58158857b088415e4263843e098a130c21f04c107e60f381f883f7079c0fd420183ce0802122c21d0489090e10e8242847f087411f4241843a090212fc21f04bd11be22c846e88eb116423a448988b612221a1c2230685143622f850c847b087411e420f83d2083a106c1e9041936d62068db488e31164238439180f20e4271dc5fb1ddd38c603c8e309c1f10d471d475180fa383a174c4590ea10b8e17183e905d13a8624c8ea09e0b00f4750435b8baa0d6a6e2c4311b893c0e1a281809c4301bc14b8ec48e071c6c3814391843e0e447104f01843e0e1c2fe82609d8b087c7624ea188a216f47504eff842e0bd4127446988a211a2128c21704a13bf609c808a9c1b174c7064efb8bc611ea704c21f1c113be601781cb01193bde09580289d57085c7554e09870a382277ac5e51d753b162fe8ec49de7185c3164e358c8638d2778c7290119) (ReplayFast.packedGroup 6 0x130c3358bd498170a2c01581cf1f5d2f4e605829505322f4a605c82f0be23e74605472b89861caa605cbd31d8a2f847ca867f17bd2fae5bd836f0a2a0d3454f4bdb808a2ee25a6cbdb00a6011c5a64bdb96a601145ea4b91870a0dc25bbc13f005615a42b18567039e3ebc0438b8500be13a47514b5983da07a4610482f8c8a2f22381c5f704c5034e1f583f705ca07ac0f6870301a60874713908100522d6441782cf20f120be2b1856909c20fdc0f383f116ee30745c8830317d60bbc41780d50f852e4614a864718292d665e383eb07ee0b942b1856903da07ac0698e2709c2087401482250e060fc48398303210e4212069c70307d60fdc17281eb07e207b48418f9118162e441838303043e00a4069907908b2130c5df40d39f22079c3df8b7717b6033c069877f20f630540a2907705022d625c8cf9103d607b40f4880b210a421c60e8bdb05de0bc401b8beb1722087c09a8029026e16ac83d8263182a09a483b50879016302c26190870ad207ac0f68f4d043e00a4844c45b09e1421e0f581ed03d204d427d9089005216942389086a1131164843c645180542165bb90798c8a2de27c8d0791f222dda841c70307d60fdc172856903d60fc42b181ed09c21164014821f06061cdc7a6880b20f242145bb507985960b3c5ed4f4d9e9a0bc41768bec9e9b15a42b18567170e0bbc70b473783da07a427b81348e070fac1fb82e50ad207ac1f8856303da41e439b84eb06023d34841821d1c4e420401484e108b6421c5b68b6316e22dcc0318703091e12445ba82a11689421e16790871015420e1f883eb07ee0b9483c84eb06021cdc2b481eb0ac607b484282cf2106202c014845909c2421e60584c317ca0bb45c5508596da2d8c5b582ed059a202a841c3f107d60fdc172907909d60c0439b82cf1016420c84284f7063e1df2842c1e7059e1ef42d28c0b0986033c3be84fb08e241d2841c2cf101616b42d2831f0efa13ec3054f4da0f23d341678319101542060f581ed21013d361348b6d04d609dc5b58f4d16e94206120821d0b4600a283ec421087d302e0f581ed102a205c0144c01980209ac1408b4e98032f4413a8b4c974f2e9c141827717a12e9e5ec826b17d11cde1f583f705ca41e40f581ed17d61cdc014821d17b609ac5d38c0109ce302c2f78b77043a2f6c16587f303ce1ef401b85a520fa205423880cf09161df473180ad16b141f65bb821d17b60b2c27b84eb0efa04ec5c84ba797d608745ed826b16ee3ec437886fb174e139c6054ba78bde01a45d3473787d60fdc172907917d62ddc22c845b1802302c01c85ef00d21cdc5ed82cb0b9209ac72386f10df62e9e78484eb17211cde5f5845b181617bc22c8c010072168c120824504d21cdc60a82a116b204fc2488e628e6f09a45f5845b181601a42f784591802123c5d3907d0e6e11ea83ec0690bde07b40f487011c5e093c5c882eb1843051409a4ba788b2300422d8c0b091e18041348beb00d200e45ac82ab027e0d741af808b174e30843628e0b0b8941e62b481eb0ac607b410f802908b2116c2d184e120f22ddc6008c0b007241f45ed824104d20a4c14a8b59182a04fc24e907f8bc6398a83ec459180200e42d185f903ce0b2c40b87bf019e41ec60a907704d20a0430784b316b141de22c8c010b920b2c01c845b18161fd414d8b59092241da83dc77f08b6302c22c8c01091e0a0c3a288130fea1bdc05686c916b2017c04550798ac615a422c84e120e6158c2b4845909c20b343108816a0ef017c7d450738b46116483982cf102e130c5ea8241052a41d63248bfea0e72dac12082950c922dd2405c1eb03da202c40480289f230b345b545ff8bfe01f47c8507181aa07d2390c7130e4141be110821f060141b62ba8fe0a0d706ac0d78028a0d30ae41835067886606c4267419f8866067c10650658342133a831c57520c1381e2ba90611c0e1642830c409019a07d282fc17506d9417624384f08613190c182c30907de0c12821c4172085411e33d9046a0b7174412246a588721a9282cc5831b75415e3b087670e2a1c341f05055885e1aa482442618bfa0982829c5731bed41462858158a09f10ac6ef504d8abe14ba825c6a90b29412620783cf0891411e0d38396a08b12fc063504382ea07e27f8c15b1fe141062158ddc8ccf174c3338630a07f15ec34a503d8a86269a81dc38500f2386a81cc07904bd40de6f9834ea06b094c181503387d20f941f3825306061a641ca5031866e0e941a7502f8cb63912816c0ef1c05155e2bd855687c30f84160834ea05709540144119897e0462814c25d1d213c9e2148f26a04f049418050258eda3f527efc57f1fbd408e32d9008a0430f1c222501f883203b40fc816d02e6024c0548e7f1ff9405e0749016a03b0acc092864308720c1a80dc23106cd40662fb860aa02f037401441198232031a80ac2310549404e2ea8edaa0231c5c3b5473d8ce21cf272cc2af1cb1403e19b900d8cbe3fda262c71b0989402e2c186e503fa0124070816d0051402619b8ff6a00f091c1bd4ff7880e3fda802c5f904c1400e2c181fca00310642c18fc09ffb03b47fe4fff8ec237da7fec1f905ca0b7c0b98ff89ff70b7c7fcc5d704853fde1a8870d0ece1a4a7fac40d0afe187c34a4ff382ea0daa7e9c4111fa53fc632b836a9fdf03b40fc4fed890e))) (q (ReplayFast.packedGroup 6 0x1c2e58bf316b9302e5b68bed17ce2e5c5c34bf3843a07ac0f6845b094e00a4119860e871f0fac1fb873705be001c2e5838f0916184c11980d30c150e3e27481ed03d60fac1fb873705be389c00385cb011e2efc5e08b690066017c09f838f0e721b2c045827505162eec5de8be18bee2f821c7cbc909d22f042f3838e8e6f023c0038bf309e6172c1fb83f10e6e40641814c0787d60fc42224737811e001c5f984f30b961cdc5ae85f50c15236646c831d0626237a46cc8d9064e23ba5fdca91064e2b625f9c59f000d2fae2f38e6297c30a643064b9983da07a427d813496bb15a427847838b4e182a223ce3f01b1023e0038447011e1e0a5a8c49509362ff23c4c031005a2daa047c5cb011e17c4279860a8f070d845e1444786c22f0c00383eb07ee0b7c22385f10bae183414f8e54888f17c45a8800707d60fdc16f85d703da07ac10e83f10c1a182c14f8295046600a427584fb17320c043c18699063a111c3c44b5186c2001c1f583f705be175c5ae8b5709ce17c42eb8b51169e2d8614a860c96a32d542f885d70c1a09a414f8b511da22d7c34c8b6096bb07b40f58e270916139c5ae8e4316ad2d762458b5d0922390c6044b5d8916390c5ff4361800e0fdc0f583eb03da0d845f08b771c4e0b7c5ae4b7789ce2fac24e849716ed2fae5aa848f16a52f861b0848b000e2f8424e8647180620be2ea882e97c3191c5ad4bdf8c8e300a5e9c64718192ede5b88b5d8baa2d725ccc13d027e2d8a5cbc0bf02763c8a5bec0651db111861418f8886c3001c1fb81eb07d607b41b0846116a6175471382df0c8e37d45ad4b7789ce2ff25aec4d3011d1186147800703d607b434586870d0611847138b5d1c1a2dec5fd8bdf1f4a191c02e805918462fbc5ca83871e552d761478b7d17c23e94323805f00b2309460884ef172d11866028e0d180d0d8600386870d061184147836088c32d747068b5e86c3001c341868b00662e641b087271c9a191c5bb8461176e017c5b3853f01192dde0038b990c8e1a0c34385e316ed2ede6068c110d32304a5bbc00708c22dda5ccc0330d0616f43628e0b08d2191c29a8bb70bc62e625dbc6c31c9a2d9c32386c51c162e662de8bd296cf017c23e446189ce13a45bc8efd17250d86147803308c21c947528bbd06c204fc7d1808b037a2d9c02e81e717de3b3c5ce4b6786c204fc045805f1f4607140de81eb03da087c5cc829116ce2e8c02a8bea96cf079c0f48bb686c3079c5b28b7b06c205fc0de81d3011a016c5b34b9983ce07a409f8fa3011606f40e2805f17322ede81d817f06c22eda5cccba31c122e625f5c45b00512f4e0198ebf08ce13045bb8bd309ce308a5e9c5d31c1a3bcc6124bab8c2e39ba5bbcc111c1a303a5a6c45908b612d252ec1eb03ce05f2417c4d308d91cae0f581ed0b6a3a3a238c4d308e11c1e2458eda82bb017c142815c866709e40aec1cf0119034e0f581ed1d990286199822a800f2f1c06983eb07ee0b942b48563105e001c0ae8707008e138439580a1014e2974259907494bb0b3c26188e3065e2982395c563008e010c2b484e102ba0b3c39584c3157e14445bb84e717451cae0238bbe8e0f0fac1fb82e501a620bc003815d0e0e130c5a9866b14b91c1e003882f01a60fac1fb82e502ba1cac2738b55059e00ac5bb8b4d16a601445a487070dea1b3c5cf84eb168d2e7e05f813b01b12dde2b4856308c212342708ab68e57034c417800707d60fdc172815d0ad2158c5bb8461098613843954b7796a612b452ec64916ad1cae069882f000e0fac1fb82e502ba0b3c2758b470276052447147078b860894167822b045e09a46008283069a17e45ab8e9b16b90e565e0848f178505765a28047008a010c7c8864916ea05742f884b31edd05765b28b6b16e20fac1fa8bea800f2da441780d3000e0e540ae864909d62e3a0aec05f08a604fc167802b017e19243838bff00a601445ec8ba5042a0a0411586f10dea1bdc35686cf0d92035c0ae80868e0f04fc248872a872b139c3248c0886671bdc3648fa2800f0ccc14085c31ec21bdc364882f01a600ac27380071f523bf402f84eb1719001e003849507d60b3c1fb82e5181e08941f583f509362ff4028836f17460d342898a9e800f0a042e18f610dea1b3c2f8813f059e00ac2e6839501b2001c7c98fa8872b00ac1ca84ad1eed19ae2f8866a872b130c2e685c30be2182c140848b094e3ea402f8bfc866720bc09f82cf01a600ac1f583f705ca15a40f5856303da0ccc383826914ba389c02785d1046e0a7c2708b77072a130c5f98be51742072402e80870d861bec0488e89180d0e560f389d7153a0e540b38abe872b2a741f883f5173e198c1d2864b072a2a9a5bbc5630ad213840f38621153a275c55f865f02ce2eaa52ec2cf00560fac1fb82e517a201745bb8bdf14ba17c42b4856317a619ac2704bd38cb22afa5bbc269027e173452e85f10cd6182c5ea848b0b82119c394808a94bb17c460a4707866604fc1678081105e0fac1fb82e50e0e300446385f10ad2158c3108a6109c2140473d47078e0e20ba199c82f01a60fac1fb82e517a6302c19987078ba2395a199c5f104c60bac145839f027e0b3c1f583f516ee1b1c76e870706d20ccc1d98a5c98172f4c41785f1027e0b3c069802b052a13ac5c280bf18161b1436680d9182b) (q (ReplayFast.packedGroup 6 0xba205bcbc704d202dc40283950ffe034c003807d04d202dc40287ff01a6001c1ca8075100a15a42788617016e09a41fa8567072a17e40b58f8f051e0a046048b8f176a2f64229805f027a175c069800716ea0074006802d017e39bc121824106ba0d7c15f8ba50caa06fc0a58f0105d6044c36a86d70d9a1ac439a86c7173e166c23d808909822ffc24582e882d70a3c1b040b7816e09a42e58ed4816f20ec2fb85f104d2172c05b8b4b02d6169c3ae86131e5a13fc316475d816e2d2c41d85f70eb905ae13a816a907709a478940d38096034a416c67b0739201605b8b4a8fff2ee41448bc28c23069c0ee41b583a202c2069c5d705ba090205bc0d3177601bc05b8269000e214460940d3816e09cc5de40b784d206d405b8ec501a639021c4c4db1d01034e2e58b46816f02dc0ea82690ace034c23385cb095618443b240d388ce06d406987fd04d212cc1c447fd8282001a1c4c7ff0169034e13480d2836b09a4035806f00e2034e2338569105902de13485690ffa02dc035806f00e201b45d88277107502de3fe826903d607a40038041016e034c4288a5d175a06d40d98389100929761348ba71f1e2ebc1418bb490a30b7460a483b976a20b678b84f0900b159c255852a8ffb1ff4400c00d0fff010400347fd8ffa051c003809700de09a430984668ffb11c40c382690ace02e405884b3095201bc2968a5d0ffe09dc5ff8ba50ffa30223ffc567030e14b45f38be5173a1ff628e8511038226c2394c7291df11fd61fb83eb03ce07b407e810100960b8223dc49108f51e9e0a3804101691e2e0f581ed043e01f4014477f8b9200fc7338e468ef701440c147798afe103434a475d84ea2fc2396cda9087d1cae24f8bc28deb01f47b34467978609dc5dd439584ea0a3c5f4416b85162f8a005c00b02d503362e5860e811f071428e8e608073001c5b4813b027e2e0c0358b4a800f023c01c84b3000e2da45e1813b0c8e2e0c2758bc8800f001c0478471019a00e405680a707ee07ac1f581ed072a00a410e82df17e61df21cac08f007212a40038471019a02bc056848b04d20fdc1f581e70ee21dd45b48bc1072a0b7c23380d50efd0e561348293053a2eec3ae8bbc8073001c0478471019a0fdc1f583f10e5a00e416f8235046608c4314821d05420a74069872b0b72116c1ca8445100607ac0f6878b107621445de80a907621e9a1cac007011e11c406683eb07ee00e416f823301a608d410e872b0e5a18a42dc845b053a0a841f8844510060cc44284039800e023c23880cd03d60fc40f68039043a175c022829305420914014845b072a368c4018851064a204a1cac45b08e207ac0f6839510061e2a1cac3f707e205145c183011b46200c5dd82ed17f500e6003808f08e22efc047800708e20334134872d16d21de426083f707e200e45dc82cb1f621bd43678b9f07291de6260846797722efc01f85c908ce3ec21cacb8316b213ac274830305360e52396c00707d60fdc047872d008a2d12396c1eb03da1cb42d185a500511cb6003808f08e203341fb81eb07d607b439680290b621de41508b5a8ef307b40f5872d005216c4003863116d207b40f5872d0052116c003808f08e20334134856907ee0fac1f882df05260a743bd877917fa2f942f18069183a11c45f284eb1eb62e2a3bdc45b17d230242f780690ef613ac7ad8b8e8ef7116c2b483f707e230723bcc45b07ee0fc43bc830316b23d34416848f17a51de622d83f707e213ac1808779091e2f9c5c685e51ec51d5e03187568ef30fac1f8882d063a1114428472d800e0fdc1f5821d0b662d6a238c5d5008e12bc23840cd9842023c1fb83eb07e21cb410e821f05be2e9c3f980cd05961de45ac84eb06051de610f8b6d07e241bc5b182ed0fed03360f387b9043a2dac06a80cd100213dc3bc472d811e1dec021802b18462f6c5b48bbf1736118437b872d1d411e763238bc88ef7308c04781eb03da00a43bd828d050609dc3fa80b10b461e723facc2303da07ac014877b051a168c047800707ee0fac3fa8c2505be2ef4226868717991fd613b8283051a02dc3cec0d317722eec5de8243078a09923bdc5a308b6308404787f504861ff43bd879d0ffe200e1ca8bbe8f3b141405588070f3a151440247fd811e0fc409b80b106621ff23fac1e70f76116c61183f707d60b7c3fa8b5f1822123c3ff880316d130962d885a30a0218c2401c0d5019a200c280877a98472f0c610c08f000e15a41fb83f10b9612cc30785f10bee17d460ec30316b213c2233cdff08cd3056022908096e32dd41658bd896bf2d7c5b84c13977209fc5de4bf397e62da2608c5690ac6159c5b982cb1d452fde5e882ed17092fce1658bb896bf0b2c5ea4b5d87ee0fc40f681e9026a13bc18147fd9bba1ff23fac1eb03da1fcc3fa802896b70b7c3184b5584ea3b0a5a9c3d105492d262e58e42968f17dc3064b4585be167a308c6110a5d1cde0458e6d1d550e3e0a488c886c30a2c5fb408f86c22f0c047800707ee07ac1f583f103da172c39b82df043a0e3c5a28b5b16922fcc5aa860d04660a540148b4f06060bbc7c98b97105a2e645a34b4996b607b40f58e2707ee0fc42fb85f50be6034c5a78303009e0bbc5a48b5f16aa2d4c2b3852b0a22146c575438f871e023c2b48b5d0bea13c25aec38f07ee023c1f5873705be) (ReplayFast.packedGroup 6 0x79c1fa802d005e040c3c48b651ee62dbc0c183650d122dea081cbc7000200ac1fa80310066172c081821517a9040e5e3802b07ea00cc0f381ed05ba096c08143f580be00ac00080b7178e079c0f683f50b2e0bf426d83890286040c09b82bf05ba022c3618e4d0b361dfc5c58ec71805175614a80d28b2f0fd45e380010b96185c26d862c8a43007473c43f5978e000429083f50b96185c250c4f30c590fd602f80b70072022c3618e4d0df62f1c00085cb07ea12842fb8e630b2e179c5bc8fa916c2166a290cbc700022d2402f80b70072022c36186fb0b960fd480c84a188ee302c7a68faa87eb017c01c808b0d861bec003807517923aac5dd42fd895a404a015c00d000e012c024804d0056000405b83f707e2064425085f70a4217542f2830704c60a64318805f05fa0fd40e486af011a1ab43618e4d0b351abe6018b8b027a3d921fac00d000e01240158ba907ea2faa17ecbf91712179c17e46ad88a6072474f86f68c632ff45d18bd7171a2fd42e4813d1f5917960f3800d000e01340248191178e17540a184db02020afc025802b016e2e6c5dc8f41177d17560068007009a2d42290cbc70baa0002250c5e5032200340038bc7000202dc250800d000e01345f28be7092200ac5f685210bce0bf45c345e583220034003804d000202dc5e3824700ba2d442ea85211e9a179436186fb1d56093c2f78c0c8bcb003400380490056022c04681cb07e9175600684a1000d14861fb83f10606001c0f681e9028604d2250c5cb0c2e18b407b862e832300042fa8191178d11ee2e48fac88a717247af438f8bea06462e5810f894e182a000c081178e043c000848b06b62f0c24e8b7717bd044610e804b005100060008bc280af175402682148003043c0408bc70222116c000802b006600c4017878b08f60642000c11109ce043c088800108b6015c3c5804d17bd015e08781110002015c05b8bc708f62f94229805d171604f41c7808a88f717547bf438f9e9a11ea02bcbc709b602dc006805700fa01dc74081370942022c5f28f9b17150006088810f016e2f1c0f381ed00020e3c006805700ee136c2738389020604dc15f82dd01161dfc5fb847a871f044427380010222043c05b84531e9a0e3c02c847b09bb04f4045447b8d861bec797873488a7050c5ae400182220004273813d071d0fd609e8b7e8003043c088845b0f160124000864709ce2ea2000c0b700021b1470587248003072c000438f8c8e15a42b1856709d2385a0c8cbd51742175c06982dd048a0d741554111821e2f1c3ce8111005600cc018819104b713745df419183ce07b408182dd1e1e2f52088cbc70322044409b83888223064408880b7178e079c0f684db0712050c0818b8d057e0b7402c8bd701161bcc3a2421589ba11d20c8cbc70c2e085426d8190842b012c00680b7057e03a410a86f90e8a2ee210ac2150e663bec5e0421583da07a402f805d00b22f9c5c682ff026906460258049009a02dc0f381e9020204dc0c886c50116000402f805d00b606f45fe8ba317ae2f9c5d985bd1f5a2e445fa4191816e2f1c37c819117422f542df822d0c620d342e98c048323382c5e381111746171460785d30c61044605b907e821f001c087807502221cd405b8007021e01d4088847b0e56064410a802d0c8e2de210ac00700ae00e405b808b0d861bec79782ef016e179401c8e6318190646003805700722dd45f48c17005a1cda088c4eb021f11ec0038057003a00e405b8bc7021e175c10a8c09171a2dcc05f802d04b63bf436286c30d9a1bec3698e2f17ce01e45d9811102260bc460686171cde0e3c12c861700ae159c0c8862d0a6613dc2798ee4871f2f1c2eb80070c2e003401c8241057e3c9406c425b891612740b58bfc842b001c02b8039016e085424b85e31f0a178c24b80b716c61abc1fa4215800e015c01c80b716ea2e3c016849501161b0c37d8215176a01e45f485ef0e9d08565e38b8f16ea001c24a8b97182e185c01c8057016e00b404586c30da6393405f810f0bae11ec00e8081030e148403f8c1b1cde064630b862d09e619d433984f71dca0442087c47b000e015c01c80b707ee0fc40f48e710f121cac04586c50d861be4726838f08a6096c175830104ba0c1c03c8255021e2f645ba8b8f176a08547d482cb017e1ac42cb8a17032211f2087c4530072001c02b80b70f12022c36186d31c9a39c42f1847d0e922e145b58baf017e043c0c881950ff61ab23a4c039000e015c05b85e3178e3e947bc8bb6871f3024608874517ad096e1c78039016e1e24395907f000e0204154825b00f200e402b80b70f122f1c395808b0d86393436286f900362f645ba8b8f176a3ec47d48b970a422ffc2e38c1718361d2460c459b970a3b1c5ee438f810200e405b838f1ce200e404081490b351d5633d85328b370c4c463447b8102001c03e859b05520fc403b83f70602015c00680b7178e139c250847b17d22f445b6875517c91286250901288f7001c02b847b182e2f745bc8c030eab12747d2447b8f1239c4003805700723aac38086c9011611ec17a8a5b16be12745b8459b800e01dc03e84e7016e166c3aa8b930c8e2e3a3aac3f50d861bec39a87551ee2305a39acbe90c8e2fb22cdcbc7091605ac24f849b17fd11ee5c7849d17150fd677e8b6886c3381434a416b89a6)))) (q (q (ReplayFast.packedGroup 6 0x303e3c68c0e90df21bc43980289e0b079c3c6858510e53c0e1b385db06d53bf62058fd69def0a9c156806f1c3d3b9618f86a506522a6276ec07303653b6e6de8db49c1b0ce47064ed982c639c276ac42f08893b4619c8b6897f72fec5c14ecf885a3772744c6e71d113b361de87b29d2317c47484dcb9b9610fa762c331065e29fa761c19d041d3abe240852c99cb15e41ff816303e52fae1388ce48c83190413283009793068c81443bf97d629fc1df89a4975f2ebc5e44ea781c2031a2cdc40d0b351a96352842f175539262068dc08d4b39243218e491d4e1aac3524ea79c923a9c1e083cd1d5e0acc75fc6431c6a17f45ea4eaf9caa3922756c4ef0a613a9e7778e489d4b0ce41c94e499c922eaa744c76d0d2d392674483cd063e3922751c4cf00e636aa750c41502f203cc0fc4e9f8ac213c274ace570c1a3a462f986a69d130cc47444e8f808202ca744c415088a2ea273dc5cb0b9a2dea73cd00504c21a9a738c40d1b821b9c8124e6f80d602d400781349ccf12cc3094e178492385a611c4cf184636aa730c3af134939563218df09c8310bc2244e3f87f238f60398e3c8d7708ec35d4e2f802206e2713c06f04c9385e1d68ce48f07172c3c1862c9b8710dc6e14e1581e60b7a706c1b1072d38260c4837c9bff09843a8825f00f214c26fac41d075210fa6b9c4010d2535ae33d86a6984b08c41714c23832e04ba610c0c903e930761ff859a9837069424185309833118c2644c1784462f6260acde70d5d2f6e3218bda98270adc1fc4c1180d602d2607c12f1b5519e607c8678981b083c097c12f1d29302e11882a6981315fc34a4c05884e082a601c1311ded2ffe0f5833b1b8504b62bf840d17f607ca093c12d024d2ff6112836697f7379c6da4bf187762fc25fcc9fd0b362c5a131c07904c52fde330836a97eb05c40bc802897e70ef41d5899c97e30eac53c4bed88420ef4396874896cf2d9c0ba83670bb619825f5c3bb077a259a5f4c41f084228d25f3d06b099d0aee1f983e907ee0aea5f2c9b5032a25625f1c3f307d20da2093c12700512c6e22e90888cab267458d818b14850cf619e86549043208441185b897bf188c5614bdd8af615fc5074bdb887204cc70a4bd9867600a233cc585040119d633c867497ab0c0c5ea830697a707f45e981fe8577376415d83f89783107c5e0437f848e0dfa5ebc0751d892f5603a826497a7012407f4bd183fe07f40248e8a979329fc18b8ade9783107456b4bbd887238525ddc33d07f12ede0ca8204976b16842ce867c96f72dec1b74bb387f2376415b85b89763007c0dc4baf86560c6c5364bab86621aac65a8ba9863e2b7a5d3c6211a4d2e9606282bc974708e41714ba186aa0fe25cec43b0d4d2e4e1ae82e28c7f18fc2dc46758cea16e25c8c2b709752e3e20e8dcc971b1c8c21f4b8b86362b3a5c4c18904092e1e0ca858d04112e16310903e970715fc8304b819b8e15fc6f3906096ff188c6934b7b87e60b9a5bcc41703f92dde11882ac96eb0acc1704b7385023ea25b8c7fb203d2dbe01d8f988703123c1c0433380ba0cca0aec49502b90f8620183e096db0a0c7d24b6b807e3d0a5b4c435208d2d9e20b8ff296cb10147f0434780760d1a1c1c15307052d8e0318f0890a3102442846af881a1aba254c07109512d7e01f8f6c96bb01a47d54b5b8b9635ca5acc49b1d7d171601e85c4969310647e04b4584ee38ba52ec6831ad51d0e0f38742848b175c122478b88b61e2a50bc4b11e091dbe03e876e924310b483248f1887218fc12b8df090a315f4838483b881a15fc36f876303e63fc46da480584a63a422cdc57d0b351ffe21b8133041917ee2fd852309111ff620c900a8ff703b4821479d8d5632d23c4c1e71b891d760d88eac8e9f0fbc1f282e0801702fc01a800a8e9316340c582088e6f048c6d5473588623ed2395c43b0d451b4e1f983e704620b8235dc4151fb60da2358c4011fad1abe2bf81f48c63196c1a745e580ea099a2f1c58503fd16f635f820a8b37033c0fa45978ae21642122c04b05ba0912234c5d317550e0601985bd0bc60e0404686c50d86382c72684690a6a2d9a1c0c5e3006616f42a5853f1d5e11a21bfc38107be0dfa29ec05d1e5d12a625487a687eb1be478143f1807e172423443898b9e3dd20c8c06d029a07440dc41118aa2153c29f8b3a821f07ac0f681108057174c7534001800200ac5a5409787a60a92015c02b012e027603587fc812f2f1c04b809d00e211c405b409d9002027205bcbbf091a2f0204bc02b100202dc5e3809d07ee0fc42b381e900e2025c037806d012a024c180852d14ce3c2c2cb402b90022f1c015809d8322001a015c02b100202dc5e3856700e201bc04e809b00d601b4296810f07e20fdc18081e91192222445a88d50316165a015c0b70712001c01c83f100de0fdc035830107ea00ac038856700da14b45e381e90a7a165c46780991241165e5d882ed170114f6238880287eb01c42b3806d0a5a23c446488f7013214f4446402b8712001c5e38b4900e200aa1c4c801071108562e4803f04290e260c88bc686cb03c4316425b83122eb210ac5c5069a1aea0c8c1470711040e01f85c91c8d00ae2b4806b09e100065e3802b0206064400082fd16a1043e09b83890071040e5e380010b96040c2fa810e82072f04015800103d6) (q (ReplayFast.packedGroup 6 0x7941794fdf88661cda7ccc1230db10f8e2178ff107c632d47cc8fdf07c632d418c8f989fbf0c8c54c4f9994ca0c4c5364f1b85ca013c7fc4dc180f214b2604c3c901750f8e2178e0107c60e7c05d43e39f920f8c4ca854b16151c4620686df0ec61abc60480c91b810f8e8058fc51f9210bc3518cb51f32401c3368f891e3610441f18ad713da3f7c4c443e3884e409c4a289fd13ba2f7c19b83e30e21409e1898fe112f1402e65a82ff11f210bc7f8831311d1401e4e089591fbe290a7e2c42d0e6d0bce6d3870f0e2a081417983789ecf094c8134b8b8afe3d9c6e346558c6e08f40fc42ff85fe32d47e28b8a831b063432a46ed884a1bb27f9c6331a5e3f8e32d907e8d5b00cc35642f785ee0e2a720c4131c811b761e383cd0685148636e85210b712f967e68edc831b06345f24e1584663852762c0f3170705cc0fc4153871a054a17fc2ff04d23b1425d8b829f9b007c00c81348c9f1e3432745218a42008c09a4fad89ce06127d5c2a7054a02bc305415382a63ea211bc3d1046e028c1524fa98ca20d0a7d2c13106093e260f181e513810bee0cc82fa9f0b069403581de8cf3106433c4ef783123eb2761c42d099d39560b09028981f188c6074e4587fa0d42704cfe7158937a620086948e2704bc76180288ddb1bb43898bde87c70ac420183e2981f196c3484bdf866e0e8c7044697880e1a5a2edc5db1ded1b863108bde82ab079c6ec85850e8612e40aa8c0e85ff0bfc35586e09bc7190c8384721866e10747bb872106f52fe611990788dc332d43704ba9880a378a5c5c33117512e1e0b38cbc8dc30bfc37089ed0636281a370c6e10d4a2e2c370831b20751b8617f86a5205518c611286308dbb008400d8134897710bc7f842ff97061b842178f8905fe39545c186e11f120bfc4e7857f0d4a29cc2178f8485ff10bc20886a51f4a0bfc4fa89fd1382196c19b83a5084a37a420387090ec20d3c81f8e4485ff3e9421784110d4a12ec4238843147a2bd436e907b1b4e2c1c5c38ded161a38d432186731d0e0bfc6f844bb9f4a10bc20882b309762fe26f4c70f1c6a190c33690071be12fe6202865b1ba21dac35e8bf90d5e032401c83a51bd112ee6f688f105661a946e8876b0d7a1abc06480391bae0b7c6ec83f90c5208cc83784bb0b713e962178ff29f132e0c5ed86e18dc23e944e746e19706420c370831f13d937a62038de905ca1c3430f87671c891b86840840d0dc2078c2088f89146a2b5c32d8dd1066e10941d287610ece1dac38a870d0d7a0abc7f14f898af210340f1842f08223e3c35780c90072196c6e887610ece1c3458c8423066e0e9438a82af1bd137ce1128dc18c3e0b8a38cc4231f991b862088ddf0d4a1b8480589948dc310446ef90870afe1c644c48fa90dc22d9238cc411085e07a47d58df3055e10140f18f8f1b82108c19b87191f1137ce202865b1ba237cc6f45087819242167c786ae9f533eac20289891f522b5a841c42f1fe62e0a840c6a5063e2b3a83fc659161541ee206859aa0f303dc16f50778ca6142c1a14fe38d5e3f8c1a7507587423dda7dad0751f6a2bf283ac3b3074a2c42839c337069d41c612984311be118fe2bf901e89770d0431f42ff8566095c17f85b90c5212ea1a0c34107f141be2da80270685418600f801101f9411e32f857702ca3fda81fc61f044a2dd26e0c4051b822672810c429204140ee2bc8aeca0572bf42bc8b2ca05305945095025880e2e122bcc5791bce3f9a80fc3b11b962d92809c21d043e0a9a806c4eb04193e1680683c91f0a259a806cde11705402e76c8b0a9bbf10b46ef4ff3882240826e0c1611b813fc6208844a9fc315fc7c24fdb8cf638d26b5c4351ad53f060b3865d06a13ed61d58af497072e0c19489dc97072e0c3528aa31ba21dac35e857915893eb6212870f1b4e0de41028247020e0c026f1cde30e3e20161d9843e85f70cfc40240c585f603127ccc3c701752e0e5c186e70eda37447cc4fab876e0e944ce46c18d821d827d4c3370cb605841a84fa58d4a29cc6e8876b0d7a15e45454f9d85be175c7ce425d84ba0c027d1c5d104853e7602282429f371b9c3b68df69f331a944fa8b8115453e562e6860d0b52198a7c9c5d105c53e3e3738f898eda37427c2cf671ba115e6202857902ce07ca7bfc57f02ce40327bcc71f1eef107421f4de5881a15fc36f87631bc939561598e548b37166c7b8cde717092e1e2128b8697f7196c5fd4e559d7e395236ec40d0afe1b743b08de58d5e379434a4f3b80a63cea7b7c5cd0cc53db615787149ecf1dac35e8b649d1315fc2068e890d5d3d9617282e100963d625f5cbeb19e93d7e025804906cd386621b8e189c5f398471780fe9e4713c424085069cc3005c00680fe97e72fcc7af4241848201141b346a58d4a3982772cee50aa2152c59c4ee59366151c4d446a59dca0f343528f229dcb3d94730c6ab196a3b925f9cbf31cc13d967728da1887236827b0c5cd0cc216a43064f5f97e62c42164c2c90d21296626d859e831b06340c48a589eb716bc2d3867c9e9b17f433e424186ce3c0c120463f98060c04822902a8c7718ec31f4f438b9618347a0c5a70c5d3cbe0d681a900513cae08090449e4b190403c83009e470cbc1948a648c831904183461b987e30dc1388c34818b031430d4f0b8a962d0a784c50b0ad5) (ReplayFast.packedGroup 6 0x2e1431087690e761322627c491187d220e69b8275189d21e61e780ba90cb056c3bb886510f23acc3cb8883015e0cbc40348838b56168c22d8459096a220c0f04eb38b56168c22d84590156406c25a888387a6183243cc85911061fc4759887f03de1004358876d0e4641f41cf83b310f13ace3ed815b10fe059c759488390fe116c22f907f11053ace3bb88651d66433c80dc0ab03c13ace423877710ca16ac2d1845b08b20f4486780ab0c1a12d2441c53511053a2632c887e86d70ce41e0836a9ca710046fa4de78c4e208a5e6c23106d92efe43f81630f6521e605b88470fb60d1405b877710ca433c055909e8f97033c3e5480388ba117c401486f885e412240bcd9d0c5d1f3e06787ce900707a42b547a98c42188c40b477790de116c22c877710061ea42a6854710fd21be22d84591a2e123468645c38b8642d2436c2cb1d1121ae166810290bb0b346d748518c4221ca3eac58b084a1ba2287ceb319f9081e10385a30b6a1982103c5b10b461f542c2862d0ada02dc22d845f0a1e21fc86485391c2214b428a8699030e081c0838e9e8a1f116442886211a0a143c6914851804e007400a80230a8621ba3f3c62121991f5605b84f30b0d1e3e21b8daa816f13e405b80cf0f1e1f3c2c1878c8f1f079c2d185b50faa19845e640b788b6116405b878f0f53117422f87918b2615aa3c7cbbf08b6123468b40cf819e116c22c87770f1e34042498d028f1f033c24680cf0eee116c24c8d0e8eef122c2d585a30c151dc642e8e488dc70ce420a901a8b13394c4284513884e42ba250c57f098a1de2067c4a121a2144c28280cf2182144c27f886b20f61e4228ac45b08be1fb443c907f1bcd128628a84a109e6144a28ac0cf0a2a1d3436f87630d5e130c3bc45158a2615fc2c8858b0b1213ec22d845f0a2a1b8c83f907b0eed1b8e83d854f0ee1145683d8792894315fc3d480cf0e9a145443540cf8a26128427d80ce89432efc86885130afe1abc37186df0e761d342c8855b098e13cc3d440cf977e434428980cf09e61e3c206857f21622e14310855b0989033e06484a1019e1f9a250c5130b62168c25047e78a2613cc5df90d1217e07bc2c347a988b6117c2c885390a9e162c43687a920fe1f9a85fc45d08b213842a1886a977f42fc22c8593177e1e32868c51309f64342869c40f08954346867857910fd433e3cb86a5108d433632c886aa197150c864c53910f1379e2a787ae90bb379c3bc47e58b163e643f245158dbe1d8c72485151b69144e2d185b508b2217433085131ce1431e32b815b025943163b18b84a187187c0648c15982a1de2860c50f0a2204b285fc4591a19331e0378eea8d2b04e404341c380b600c40e182850119147620586230ae61a5228dc51b198e147c68a451b8a3a146c66650bd8a2632dc2878cbc8a27144c2888d08a173170c85c50bb8c0a180c54250b9859a09fc723478b80a61e2c2ff4dcd881a37343bc41b580da06d20c8c3730a32064285bc05f005e0724046460f8be2183a773cee7011936be2f7826b16c636bc08150b5859a391a859c06f008a0a4c05a504982fa41240c150b18c420d82144c41303f109f630d828904fa334a857c10d215542b6205862306c142ae2c585730b792e862188ba09dbf0eac7bb4e758076171c11746ff80da010c76f46cf96c62e7c36786fe98b3017413a808a98ab17bc73a4c4da156313462c826d18a942ae855828504f234d2855cd3d04de352a854c0f105c52f9e2168be6a14f160c1004b7b882a08c45bd4e659c923994104474996ca39943a450a588223c9a402c3fd10090e0602f838082bb00c40ae4bb7884a2eda17dc3cb05f52f762b98bdc97c317345f0506d880a41b2851c3f70002187c1f582e49ffb10647fe4399830e0e621b0c57306c1372e1ff8dca868307ac1a046bb8b9a1aea845c2392115372e6e581f4867705bc19d47d58cb21f52729cde70aad36962108748907720ec35783f31b4930162108e5289130434602407b80f6122263ac017001a03ea374c6e90b2130a63a68590984f309c614813f18e942861c8852aa13f05d40f04ecb9d9613c284ec01f002203fa84bc21d212d426e5fa81fca1330ffc0fa509784420b8284ac5710ade2b92849ce8b03f10cee285833aa11f15344f245d985d211b435985d906d9295629c854314a93fe62b8856f10d519f621d867d099d3d4e10e908e840f162c35f82068cfb10ec5ce90651b6619f47fc40eb81d600a21c9c339086a0e4a19dc33b1ea504d6007800d026919f62db85ad0cf92ece20a8bb2a123153429c8543166d423e10f82a4a11b1b7c428508b82ee0152844c58b1c09309e09e813b184d421e3fa80069363153c4d8508380e2011405a46e98dd208225d0c6750d4d26c629c89b086b30d645d04f1186723c42840c1db06ba077a4b1c54f0a9a258a83fc1a10a593a9603980751d4941e62b98d7297b337645ec83f898170f44605506f85e20bb4675503f884240fa2d4c5a90b3a19825a9c54f12ab150c4aa45e384622d4a077c0ef0bc540fe200843ea0771ac42008dcc9777105c0f385af174a2eea814c54f205140ae2a188e4a053150c4d050278aca13c2805c36b0c962fda4d8c54313613c0e1d5889097ef3c0c5fb5007875e24225d8c01717613fe60d08c230b6a16ac33e4ff1803200340c142f3884e))) (q (q (ReplayFast.packedGroup 6 0x1f86052809b00511f6e13a8eaa81b30b3c06c47cb8182012400a47c39b560f940ff47bf80c63aaa26ec05909b91a565a28e6d1f5d00b602c802d0d290d8685583dd06c1002e724800b0d5d1eee2008fd70f5f36f472944d189a215aa00ac0151b591ea600a8ba08f2700545f3478d802a426a3bfc01517651dde00a8c168eeb00545ec4729802a2fd2389c0151e5d1b7600a87128da70054606463b802a18ea356c015184519f600a8c02825f00540974127802a049a15dc015057519d600a867488d300542344635802a1ff22dcc01520d516d600a8ec08b63005480b45ab802a2dc22d1c0151cfd148600a85b8805300540144515828a304226fc04f1e7d117e3948f4688b7116c61e848d1875116e24d84951a010fd60a681d100860fd222cc6230c422a721d8c5cb0c5d09761e68632848704f4166877e840f051c74740b3808601b40e880b2821f0ec442640b7816e0b82075c01508620acc19c8dc517fe07b48518f5f00523a9412e40e787e60fa41b340df802a037c07540db802a039c06d40b7802a043c003400396fa000c7314023804630fc13a8ce680470a3c13b8c36802b02dc22c8023002a150c3f64015816e116486580b708b2162c00a845b08be14b40c38d991b4e1d2c05b8459033f15cc2c8418587fe3b7a011c67d004502c6090819e802b02c405b80150fb61aac3f040238f5e008a058c0150f95009e1fe83b1087d008e05b8458803b0a143564015804e10bc011801d082216c42d585a3002a11143bb8ddd07a618341218e4b0f7603b4816862d05c5009e21780b1004600742d885a301da40b43748635051218b45c9401d816e145436e801d020a1f9c401401d803a008c6ce8774803b02dc01184df003a367428a8507030a081c401401d89be148428a802306ae0acc743842b03ce10442d58027003a16d471a83f90f1a0bdc1a187930da6099226fc5150dba10bc0f48b9d1006137c18f88368f2716c42d184d70c59137e01184110a2a16ac013801d002a16d474382b306ae0fe41c5834304ca372436984df1d051b7601185150a423a1c1ab8eef1c6a2f5c21580230822111428a83570566009c2da86dd05321e4c1fc479b885e1a9a3bbc023082214542d5877708560acc827883317a91dde01185ab003a429470f45218b6216ac2d185b50a42145458d4357885637c217acced1a560bd4651421181da0b7a067c1890fa9008e01180cf016302dc22c854f0f35008e05880231dea116c28a902d0512216474f4023816210bc37481e7019e14542d885ab004e007400a802303023edc6d1835704ca21cc15e40b1819e02dc00a877710061b642c288590a0e0a2410880b08eef02dc3bb84590ae61efc3a687630f86204c40e86590f5239423e1c0b708b215cc3aa87bf8b22150c2c587ec8eab1d343b1851c816316ac2d1801d002a02c43aa427f9a6209fc5f547b7879e417a067c7e5016e116433e80cf03ce1edc72087db0fce1e323dbc0b708b21f9433e80cf0b56168c3df860d002a008c3ed80ff0a0e0a240eb8b4c819f1edc2c580cf108d1efe3f285b10b56168c2da887f0f7e104c33e85210fb6145422d80231d3e2f4a33ec515002a19f23dfc87f0fca1dd406787c306221efa3bac0cf0ee921fe1e9842b0dd2033c3f2877506521efa439c12506091f9627d80b708b21ddc40987e5215921960ea853090bf104c79347a989e61ea242cc0150046050c07f4817902e18b2419c3c91ddd20a61e986e88fcf081c28347e18b62168c31685b50cc2349c3f38d2e8f9f192468f47bb819e1eea3c9c79300011e8e2088fd88f2719245e147558c1a2d32374c413088914563bb85150dd213cc28a46e98fb61f3a28ac4eb016e116437485390a861452374c643016e11647fc86d90eaa1ddc2c584270dd216443a58da70416043429c87928dd3190c36c8755084e02dc22c858b08b6117c29681870dd11d5605b845908b6117c3f085390a9e20cc3d187550a5a20a40c387d48f27217c27d879290a310045c2484d9b4a36a483e479b819e1e6a423d0ad0f7d20de06787c2904742343a6475588b6117c0d387548f5f153c2a187ae8f6f033c3db48219fba1d32403cd4904d635623edc1e70b0a1e323a4c4270e911ece32d8d6c8f2f0ecc32d84011bee3fdc3b683df171918d60138015083203b422ec18103f1116631a85b10b56168c2da80cf0fb6116420084070816216442390cf104240b4076862d10a232ec5c98f3888b3033c3ed85b10b461ecc22c902d0c5a21442d185b50cc23a24691445990b2033c3ed85b508b2211c20b845d0eda1c8c76f8797109a0e7c766833916cd11767eb887e88b321643d980cf0fb616c42d585a30b6a0ecc3cb871f0ec6201c41080ed08ba116432d8df7170a1a442b688730c3e1382403c85907661e5c38f8763181d1ece86787b310460d142d885a30b6a198c31786230fe3196c69147b3a19e0d1406787db0b62168c2da86630cb6367431688511a451e5e2d885ab0b4616d418e8edf087e41f441b884d08361fc4198832d064e1e5c40388210242094c72f463590ca2efc43287b302b6168c2da8b790b0a3c1443f8165108e433c20b86610cb218d26f3cdbd20f918d62d885a303f203b46f386351a452de60ad88650f6621fc0b28b78977f2efc3ed4b7996f2211a1b5c40f06d53ace21d90648993) (ReplayFast.packedGroup 6 0x25c84287c8812f004c064908504fd009604b801b0b4a187c07e831d004a1e0207ec21d044208441b2841500260c7410e8221042203f413f8835065a1de42d687f70ed6209c35e825b07960da22d2c01b0c5e187c2d985a50b6e18b2317c01b0442087416f801b08321f2420a88390af2214a2dbc0c901f230543e445ad87fe305a108c4190421112e2188f66812f087c110844a8037006c10f8221012e112e21c8bd686cb16cc2d28221043a0b7c1b29096888f00dc2238e46888741bc64f82ef19290ec62be8dca86d316b42d290131ea602b430542e787420cdc722417d8b161afc409417b88720fe2012c331063e20aa009c83901fa004c4218543107d004e0128013030603f413f817b0af221ea0bdcbbf0b4a16dc3348b8707660ffc3f1844b0fd210744248539088621d207ec0fd04fe05ec07e827f0b4a004c01285b7044608740be866106de1054193879f1db2206207ec27f087a0da417383b10842107431787790ed61af407e86ae8c5f188c3c38db30fbd0ec66e683270c4213d440a42e786d215fc1ff8221043a0ec42258dcb1b9a032430f862105ce105427a883c8763108431783b10b5a169410f821d065a1f741e58faa8c5f107c20e8db30db2209c09083310f090da61cf83bb07660c9c3b9862f0ff210541b447738fe618be2d685a5043e08747d5417b977e05ec09640fd8b66169410e862f01fa025c7e58bd30fbd0da6111821d06cf0da4863836684ff1dcc3eb827f08861e8213fc7a50f320ef413f87b48ee71e943cc84010ee62fb43da4773887607a42d685a50b6e088c3b9877f064e1ef23b9c7730f4a1e643e28c030d621f423b9c41f0f823f2c19887728f8f09ac1418d508f4b1e943d0c7c707561e823dcc76d0e463b7a3d2c7a507960cb43dc47a58f4a2f543eb47e38ae61eae20083b31bce37da13fc42104fd1e9629a87d08f43107413f47878c46203a166c2cf059a31e23becc0d07be411a331c337208d186e1658b6a88973b6c21f44438866087c11181b110590ec6210841d0fc509fe81d87d084b71e8483687c082f705ec3d287aa82f72ffc30d883e82830b1c38a40fd81fa0cc4193877c81fb1e1c194881081f7102c8584097812e2024193882a812f0c4c18e881080430bc41778ca6803710bc04b80fd0826103c00d83b1177e16942db866300260874010827f028e03ea07ec01b0762088411183f9043a0b345dc401b81fa088400d8025044605041e78fb7081e1e7c40783f903d21f7c0d9825a828303f404b85a5043e004c110801b0b6e088c0bd83f9000e315c33181410602202c5f58bef05da2e520bdc5a50b6e104c221866317d605ec22587f307a620920bdc013004a075c0bd444b843e087440340fd812e16b42d2844b01fa12cc30540fd843e087407e444b8c460ec213fc2cf059a322204bc3b104fe112c05d8413081e025c43385a5043e16dc10e8663101a1fcc1668d4890cf087c10e8beb17b20b3462882751a71025e2d28013004a16dc10e80971cfa198c4338beb059a338a433c21d1a92219c661444b84fe112a433c2cd17cd09fe1d88221044609fc1fc827f088a087410f8c0103ce169400980250b6e2ee416687f31b46025c73e8beb0cc620965f38cbc84ff110c207821f0b6e0874412827f1ede087410f8bbf101920962218f530c461fca406cc3f11050ec600083b11bb119966a182771a6d0ec61d882690b5a169410f821d0c1a392a1d8c413081e16942db821d19ea0ec43dc87f90fe6198c32d886c8763104c20785a5002600942db83b1088639f433286631ab10ec62d9821f002608842db821d0042404c66c8f6f076203ec0a08cf719b633a46918301193a0d2417688248ccb104c2078013004a110c73e866510ce2032436c86d19bd19962d285b70cc608743324cf58826103c10f8013004a087467a880d0fe61ef415280971cfa34c43cf4cf58826103c2d2821f002600942db821d19ea0a942218e7d0cc63564433c8671829356610e86650f8934c62d985a502c218bc65d4cf58826103c1fd87b90ff215fc67a86e70eda196c34b4cf58afe16cc2d2821d03ea18bc5e94097843e087404b4cd98b660ec42db821d190233dc66d8bd31ede20341a48d2298af004c00d802103ce03ec0034c3f850209ac62b47a58f4a059c3cc461b82c21f4213ec27d0c36339c1378cd8982f0e8460b4c239c4a3b2a60bc7111ef130462738530981b3f9c601cdbd004d2ffe0b181650f892fd6202901e977f196c5df4beb8cb620325f3c80d0f3e05843de4bd98cb61fe25ebc64306052f561118b6890cf219c10e8bd3859e0b2c66d48678b661694317483d907a197c4334bbf8cb220fa5dec0a304660a925d9c6850cfe35925d0c6230c42238a5c9cee106ad2e363528922854f1a9446b40fd854e09fc3f94017802e003407e4b7d832a0e9433884251b711cb6396820896f333f43418cf496e30fa4183c643060d2d9e091820e841b10dc090820c969b041c3f64b1b886e1f9a43fc6431d0d21662158da2903b104c2c18fb3103a07f2423c6770ce6148241bc0c91b91207676187cb1e31204e2c5848882ab10b40aa412b856603840959044900710841de903a8ffb1aa421786a28fdb190c5de463f87fa18fa3f3cdab002a133a3f2c3bd0802213231cc0a903c10b6e31e86390a410b5e16b82db07f1)) (q (ReplayFast.packedGroup 6 0x2f62fb80cd1a4a000c68584910066137436286c30df239344358ec719c23e84695406580ae00c46238cfd0bee000c6858bcf00ea3ca426f8d2b0516338427480cd1a2a3494248805f0bce21ac727847c80af015c2538d1480af00c4623805f091633f40018d0b08f21ccc39c8e0b0d962d640ae8d2d1f1a3382018c21f00de010c38182eb00621bfc0a681b5091612ac0148137022e345405e8ca300ca3b5c23c403180de1c0c2fb8e2708623d5c1cb84b30086087c03785f71c4e0cfc01483f30e0610c45e78d330b6a0462001c031188e015c68e80031da633b2001c0d90006015c68e8031188e12c40b586ff0a3614c4666803719c23dcc67e827306c905ae02b8d1d0062311c089c2a1017d036601883f5188d00c602b8d1d006233842568f808063000c02b8d1d0b9e01440188f751a2900c6140849500be11dc01880d9199a146c0e28ee681b300dc676800300ae34747188cfd01b234b42568db081b3171c018815d06920a147cb40bf806e3382047cccd0f96328a043c7cb190d015e001868b0d0e33f47f28d2c80a700dc676402d8efe113401640359cee33b2016c6871a59000e0018ca3005a00be68e86470321000e0178003095e311a001c02f0916000c670802d1a3a01645b6803500ae321a01ac02d0c923472017c00319c200b468e802f188e01643248d2506b6321c5b68647092e34ac2738d14805f011c01a802f190d00d614185bf027602fc16584470c9213046f58d24805f0d6c3248d24800732fc2ee8003006a00bc6438c47095e11ca001c5dd00a62f3c0018c47010e0a4c037878b1e7a34542fc8d2b011e122c5cb8c8701a6035e3228d24811f0ba427b90b2810f000c62385dd005a34746768b450dfa1b34257847105d211cc69284c1190e04ec05f80d880071774029802d1a3a32fc09e828f010e07240df8cfd199a000c6768b450e021b243838c5880070e141488f8300f2097c1328d1505d6178424b8002810f0a3c5e7869519da021c68a85ff05221dfa043cf8109160a3c7d786c31c9a016477d402d997e023c65180871a2a00b4676803708c23382016ce5d188e04f40178059071211840268ce1190e0a0416580bf005a044c17586f5053233f40e783470de63eba016c0bf005e1b5436b86cd0df21b1c06b822902c200b2043c08f194632fc7be84ad190e00d40b58ced0456285c1748c47010e3382115c16b19da3df464380bf027612b42e784c109a6349406c86d10dee1914695860f04d20a541158ce082d73df464384ad0b9e17bc01b8ce102d60ba469284c1059e1b3c134860f0c8a34aa047ccbf04a201cc035807700ea33346238d1519da00bc13a808e84a309446708461071e3452230c4a31f010e3e1288ce1071e311c5e78f7b19da09d465f81cb005e017424a8eb4871f12c47c04251997e00dc6768f7d09d212b46438d15010e311c14d80470a29021e165803b050204fc0e5805f16de021c69686c50df20d1c5f08cfc80af015c692403784a2311c01b8d15071e342c1face5d07e30b3468e438f871e1c9c651438f806e34541358063071e139c6958eab0dfa1be41948102871f00fc1288c47071e321c0208063006e345413584e7028e34ac2f48eab0dfa1be42e181031a4a0afc26d80ff017a1d5a1c7c063006e345413583f51f6109461288d0b006200dc68a838f0a1d0b3632382cc84a3017401b8d1504d6094468e83f11d562d1469584ef19450fc601886fd0df61be41f884610b86122c643835b1a491c9e01b853d89d23452287c4e919450e3e17680371a2a09ac28785c31a4a14f41c78d1c8a7b0174135849d0a7a1bec1f8438f806e0e3c68a450f80ba0fd637886fb1d560b32128c0371a2a13a4651826b1efa321c12882cd89ce34aa128c5e91ec500de01b8251092a311a128c03704a212346854251806e122c75d8250832313ac695403784a217bc034826b044a0fd462380370966064468584711efa34941718c87059a08ac47086f10df60c7c127419184a20fd462384b3006e11dc135850f032233f415181d501710fd601883f5190e04fc5aa43f5806209441358f7d1a16172478686f10e4e170c7238b5f1a4a0afc260859e84a334741fa82511e8a11821fac4931a39094668e8c8704a2122c2478f311a150946034826b04a2311c78683f1806216fc36186f101160ca472342518b7e09ac78686f10e4e192469284711a1600fc08183f1045a0afc32e81459d5234b201bc5ef04d6051c0a28c8719460b2c01b8b630d9e36bc37e84c11a161be450b87451a3906460c88f4b197d06462f7806907ea1bf4399825103223152287cd1504d6143c15187878a62146c541450f999a09ac287478589d20c123c0ce6d0b651dfe3458cfc86bf0d7c7ac47738066126c778472189363e7a0dcc011001a06e235fc1eb0b62428a35dc3b3076119a63108c1488f70ff423d462f8ff63ff2087c3fd021d16de0f48dc28b6701743ed41b5808606d22d6c297198d0d361a68e7485770fbc15d45a58c522e4223dc3a10e410e665d88e2e86d310e475f4365848e0e6213fc4170f19096e2018c0e844700dc5b94221850a11ea07ec5cb0d75025e2128bde8037211c35140138036025c0094021804232bc1768d56812f104484b861f000208841118025885e0fe2009c01b04420874012909705c6367c20c80c90026) (ReplayFast.packedGroup 6 0xd6e0f29010869b05d419d904301b6069404981da8693150c3d6434788323fba199c65706d50c2e1e58b6885eb09441cf83ab07660ef442588451da21ec216dc3b7043d0b3e750805c854310ec33d8e0c841f1aac35141718a1606ac0b88d3a8347100476f41998332068c06d411b841e045608d811500510a3e216806e84a3094414784f9109e151c42a42519f8e114427c82a1098209443548d0d1c6611bc68f8047093e3122128c2a109f209443e642a189ea13e4167885a851f13d414782a1059f151c43442cd8e3e3b7a165cf330f590a8627c828f09ea216a14ac6b31f16429a089c4190dca03840fe80f302250a3e2288455051d03be2c184190dca03840fe80f3087603ba128c45108aa0942149c76310a10a3e200857b0c4213145c2428d86720f145b4428b875640ea142c55f0a590a0e1de903e84ff10040f2845708aa157438e876120fa1a246b942799bd21964310886884e71a64708426f8cf614c212fc6210ef1094631084a084970b541ac424387661df2115c45508ae1ad2114c3ab075e0e944c6422388022e3c6b9409184da0242110c04709623ae2045c08b099d087e1a2865b0c6633ea10ec41302a908565c68b02840f10640ff41c387da0c2a0dac4391be105860da8161127e059c4d3416182c2059450441b593de263c0b18afe8323051c020806b1d06012c103416b85da018c125401380261afa00dc0130035057600987ca828b004c3f0412f80260b6a093c013108d044e0098b1a81df004c3f340eb8026207206fc01301d5036e00980da81b3004c06f40158026005206bc0130f5102fe0098792817b004c13f40a18026193a047c0130e51022e00987128113004c36e408780261b4a03ec0130c7501be00986ac80cb004c33e405d802604ba02dc013024d0166009867480af004c2dc4053802616c2025c0130c69011600985208053004c014403d882e03ba01bc65b1ac900d620a8f10805b09547d2401d9dc24282001c01d1a3a000c6858499005900c63cd86aa805f03240a4402d803a34743238d2b003a000c016802f09ce12d2016c01d1a3a00c46768037005a3382018c01d1a3a2f3c32386491a56349430b86871a5a174c234864d0c5a135c268402f803a347401782cd1a2900be00e8d1d0006342c0178c47051e0e02017c01d1a3a00bc6768031052e1dfa018c035007a007468e80310f0e3d443bf403d803a347401e828319c100f61348031005e33b400e8d1d000601141468cfd089a3d442d6851b217a14c459b4035803a34740018d0b0082010c0228c87197e3384288861a805f007468e8277006234540178e23194500be00e802e80630fc400ec031188e399c0188c47003a044c67640318006342c24d801d19da09d40188cfd0006342c00e8ced009632fc0298ce1053e00d402e845f0b8200f2029c05d0b9209bc22f404b806233f400e8ced1ee602fa01ecf171a4900d600e8ced04ea34ac0188cfd003a33b402e803d19c23dcc65f87811df100c600e8ced0006342c019803500621c043648332806b000c24d8d0a80630074676805d04f200d40188d1509ce012a01ac0311a2a007467684ef0b6634aa018c03d19c2087400e8ced04f201740018d0b00661d1c5ae8ebd199a0bac1b980350e721b2c018808d011632fc0de8137009e0534029812f17c9014e09e8ca2806b007401a404b99da34ac17a8f68807b014c00ec0031a16007414d8c47093600f465f80031a16007414a8ce10b920a6c623829919fa09a410f804b1a2a017c1118c8700b21b1437c805680b3000c685803309ba070c04740578006342c00e829519c2172414d8c470096345402f8223190e00cc14c8cfd04d242e40818d25057e2962025c0031a16007414d8c4700660a6467e829519c209a402586c50df242e4081861d1a4a0afc0a2404b8006342c00e829b188e00cc13484dd0a1d00f60018d0b003a0a6c6238033053233f414a8ce104d2072402b86f70d923ebc651853d0063124485b401d8096338401e805b188e000c6858031197e04f41408ca309d23454248805f003a085467e8be11a59012e01e805b188e2f3c09f813d190e328c02580751e7d015e1428452807b019402d8c470006342c0188cbf007a01bc651805900ae1cbc365849b0111015e037806500b6311c0188cbf0bee000c685807d1a4a033402b848b19fa0784110828b111233842ea814880fb016c6238031197e000c68585c11e8d01be032805b188e000c6858031197e00f42748d150922017c04486c51c16171469685cd168d019602d8c47006232fc0e481bf19fa38c4666405b806232fc2fb8bcf1e9e338402d8c8700ca328c25980cd1a4a0b440018d0b098600f45cf86d10dee3a6c1a68d2c80cb17dc7948d2b0966033406b405b80de12cc3d34031806217dc0018d0b00b6311c03284a71a2a146c02f8e3119fa0a2c3908d2d0b9a1832032c05b188e000c68580310a321dbc68a84910bee0334692821f179e146c718807919fa137c03e828b039e338465180a1010d016e018851909661d9437f851a806300c47b98ce100b6311c25985ac80b7000c685803f1c62333402d80570e5e1b2c24d81c50502023202bc0031a162f845ac8d2c8063019465180570062311c03ec5f719fa000c6858bcf051602f468a807d09be338424d80cd1a4a016400182431a15))))) (q (q (q (ReplayFast.packedGroup 6 0x6412a843900ca0c021adc331065e29f20c9c4730455063e19b83a51efd0306067822b091603040c9842b031e2b1c1908a8d07a61ba41b08a14831f122c11580cf0182064c215833307a61ba40c74333865e0ca45314193863e0ca454b40c18916033c11580c1063e2bbc208832f209e2a32060c1930916033c0608213208210441ad40c18326122c067822b06d610cc060833286d7117c199c31f065e29aa0c9c0cf091608ac0c9833310be0a3e208836a8327033c2458113051e217c208819306d7413c1b3c2b308ad064e067822b1b3a0dac1b3858b0b221d2c3a68da70ec612240c98aeb0c420cbc7f3868f14d62b3432b83d308f90e2e1c586511e99067e2c5819e891708ac3ce847288fb05d45e6405b886e0b2c02d447986622aca239c31f06622b72238c5a11e0d11a602381e088c33ee47b2445f8822377a228c4f5164d0dae2bb857b167901be21d806f05971064762419394a2204c57340e381c6380a0c7c0cf037a08ac109818f0b1628ac5c089be831f15cc165859108a21d342068e070dbe1d8c34985431bee207c72486571542056c1b58aa9084a1f540c78193000a42aa1adc57306b637943a685910b1629521adc573137e42241ad44578c860da41ab4451a15a276a226c6df107503062b98a550b16144c2c8874d0ec61c4411880c0889305d40ee443393d6144c4df411382e603cc14440598b06044a005c0590e550016002800a87e3001435b40cf8866033a045c4190115033e067844913460cf422483f10455112622684510891115607b806488a3033c27a845088a71884265445188a2114c76c8b3c88a741ec1154451819e08ac354831f196a27aa226c4491f8e033a224c0cf09f22c842a48b2a888f3e2c3598dda88670cc411543f5897e3a9a067c0cf072f3c2c4da40cf872e084c067439784560e5c1f8c31f130d0e5e2a28aeb071f0c7c1154349880e42c2067c22b019e0d24597831b0f3a2bba1a4c0cf0f3a08ac2a789a30636261a067c22b019e26d43528b0d069210ac1db838f1fc210441598a1503ce0fe419a904716850e3e1948ac686c31a945fd8b0c869308ac199c31f15dd033e199834b0b16033c1a48d9d0a9e26b43108361020e21fa1a4c58b0a9e0d22067c58b071e10442b985910e9a1d8c6f28df713e6250c7db80cf13f50e3e2c583490ae6162c85689db0b221d2c3a68da70dbe38e45b28aa91f6e2a821adcdf713e50d2e2a78956866708ac2b983670b160d2c199838f06b616446ce874b15ce369c8588e39080e2b547db8acc871f144c11543338696162c2b9851313d610342c8874b0e9a369c36f87631c7207cc5b28db515aa056c1998acc86cf0c7c519435b8b16144c8568a968697144c4c34349a15a25da165d0ad145503066fb8acc80b71e3c267819700b5022e2c18fb303fa0124219808b018236aa13fc429078e1ba2124c6ed1c7108be20a823106720d9a115c22f1236092411588c2845f0d2411787a3125d09261ad834b0b1624bc12482cb116109261a5858b125e0d6c124891b04fe0c7438f88f7065a190c46a9071030a2442124c34b0b1624bc3548cb5049223da13fc40d04fd0d2e1ad822f125e0d2c165c2cb0f46246a1a5c35b11620e3c48d8421063a23dc1a58b4d04150d2e20686eb1b4e1b7c3b1871d1c921abc6da8779087e0d2c064861f1eaa24121c7c35b0d520e3c7e988f6871f0924458427f8ec62e1413f424984920e3c44d42498d520d6c2088fc904910e3e76c892a849310bc35188d505d611247808cef049224441e483c111363f8448243858e3a1d8421f868920f10d6e4738349064e246a1a4c8e7062623dc117892f067b1aa465a42f59046165a165c2cb120a416444d8421077a40ec49542cb88020ecc83e871f0ec637dc2bd827f89ea249a117c543125508ae109831d11ed05a606d8b82800b00141c2822e800b08bc002843b02d10016002835b045d083e21a867b041d0016117858b000a15d40f1822b185105a68328168832b0ffc0ca858d0e590946284833c845f094411787950d4a2114002857910f908be7cc8251045e215c3f7842104fe163444082f5207621f213fc0050afe0944117827f10ad08be128887d04a208bc2a587b0845f19640028251025a15e40ad8845079e1a943ca85472036218a002c251000a08bc002825110fa14d4440854b0f623acc3f782f504f3108481d422f90ae0014128842f10fa152c3d8822f1bba2112117c27901920944002887d0aee1f6422884551bee0e3c3b4815b0e763bd42c2822f10e109e6128800510fa15dc2a587b10fb2410c144884502b60e3a117c621099903d620c80ed0401001600285430fa5038e07180f50051088e243852c800b00140b4c54f0691002632d8222800b0b2c2a18397208603241f88543072e05d41fa9043059613040de857303ce00147c387b710aa09e46b94005868a114400480050b3232dc68481690d721bdc33f86891a1a155c0018cf1103608bc34d824b19ad0fd62a1839720860324165865707e241e474c885487e315cc22884550ed21cec26343978c6615cc22b845510820e146fb865b1d661dac5e587eb0b161c5a1c7c45108ae197c7f3873f0a2d0b2e1c28eb30596162c1adc5430fd50b2e75981bd0ae6115c22a854310d20b2c42087eb06b637da1c2c5390a8621da1b2c3a10445) (q (ReplayFast.packedGroup 6 0x1e4060447f85661cd2167ceef056610ac8518411059d11f6210872c81bf105406f43db8a862c92148c4150e220a4411883da889b03ec2ab86270ab63f0a02bc057099d0f76198831f06522a3a1b5cdab07de11f43e141cd88560acc111852d09de190203cc4dd00f2073441984dd00f20a3c0e643598b8a15aa09ac001026a428a14ecda107820f341b342918ec60a4212bc5f50a5501e603c8257053a150c18c88f4862f1034858429d8a86234a148cff5089909ce7d4836a84af186c26e83d3039b01e4259417d87e23aba0acc5d306dd054e2f7847e80f301e425d84dc81430acc6f68bf904ae0734032407980f2054c26e88330141054e26e8079051e0282039c0731c3904d630f87f48143137403c842b056610447ed887f1c6a38643218367026219cc33b83571dde21641488b750c3e12ac00083f90b8a3874757850e80f3054c26e8411053a3c9c6ff892101423f3409a84eb020e01e4240842f0f3637747d4815904e63abc2b385c51cd6128c2b98633101a150c18b817d09da109456943178a86196c51c4273834a38f45cc83f882b324840ac40a180f20a7426e841104e613142798921085e11146ee81d303fa028431990bd09a90b3e1ac82de853b0f742758d6b09ba104476a815307b2137422083dd09ca13ac03c84f30b1e127414e84cf062e153c24b429d97ca0b3c14e449d87ba01e427981530a8a0b3c2a784de87bb1374208815300f213cc26c8f19093a3edc33d8e11040e05fc31980a107b9127627984c5030e0c5c24e8b528a8b054c0ac44df926641ec4b244d99e32056226bc6f504de37fa139c4810abe09cc74f4317862e425226ac5730a8a05f44de907b149d12a60d38532892f150c5a9817d130905662a184de81ef172c7c940e587e605642d140a19f0e17fc7878e8480f3028427584e909ba054c326858f1ad61e6c30985071bfe19cc33b8497004612ac2b980e500f218ec171848f04763cea072c92112c5028626e841102a6039405c858f0a0e12e405084f10d32219476a40a18a0e12e425484852106139c01c82e30b4a18ac26b80a10f3503960a98c2700f31374208858f0c26141c25c80f701ca136426a85490052121c247864f004637fc03c84290a620e1c222464f863e299a326ce6f124202e231dca6702fa286231ac6330c29186e26e861788223b520a9c4dd0822054c76a460f8cb604b22f2c0e71b9117566b5867b1d59170635789368a6735ac33d8c108a2b37dc4ef44c5890214c42e08eae893b05f43ea854f12f9068615581a105490b66650813d188907c634c853282a7137422083cd078e0f4c208851503e2054c2748be505b204d4298855f0aca159c2e284f30bca0adc73584c50142182411ac2350551054e0f8851502a6137422084cf0b1e13cc27584e5053b07a45ce85871c6d07c626e8f190a2a0f4c1e6815302fe1044279857303e2029c257829d1d0a00ac1eec57316a642f40be854483e3309c5a980c90b1605f42c8874b0e9a369c36f849d03ea07c41ee8405041207044bd405d899e06ac02e451589ba0f4c2ea42d997ca3aba0a9c4dd07a60f1c1e684410a2a079c2088633040e183c7578e1102a6304c1fc81270c1208d415480a7095e3a342ef82d903f1183e3ad87511b8117562a785d48a5f0fe42e28fa90a5d170e2b385c286830acc2088ffb1bf907361a08044837706ec61781cd187117fe026846b0bc117e62ce8f1e8be7159c2e244ef89de2e4a2f3c1eb0ddd17867de82e28bbb08c45f18dc88bab0c7c2ea45d78ea2099c29845d5930a15044c045c785ca175c16f45c5a0ee0fe2063c029019e031a2e1c50920ee304c02245bfa06e1a5a26ec5b1020b16fc08285431231041672d85730b7e40a408284dc8b831a6481345bf9cb632d42dc45bd883a107c47645b98662150c2dac31d11e916ce093869e892f1a6424b45b18b1e1e722d6c5f50a6116662a189aa893b150c4de881313d1125e2d2812683431744305410583420412247c497093a123c627449d9a1e127461e44979a02340c24b8c3a8b2f0f9479b455d866213322a4c1eb1e110416082843b201909be0d3826e8a8b2b9483d89e882f70acc0bd453d88422012100c419019e168c0b982008a433c0c449451b877a401a28bc0731c3514562c78d9d0a0d143e2c7850689db162c2de44df94d2144c50d42298452134226ec4330b1616443a58da71026134e2a18ada845308a426944db8462367a269c3bd0766262a268c229132e0edc57844cd8cb6196457d44cb8cb22682263ce530742223a262c59d0be611d425a44b38a86153c44c44b186720e72255c62b0c520112251cfa31e7612d2250c2b305bd12260708488891738ac02184b4891303cc02b447d8ac2031a239c2b308e511e6276853288e7106470a445787fa41d21f8c1a507e1033e07080ce840f10642af850b040e07f4079818088a32c947f38af88867150c5234261a00a09843cd43f59d223c4a1f8c19b00510e5e0cd816d03b90dae2d183f886c30b7c17185cb1f7505c61d18662810f05c4750808700ba06bc02b85a307e90b3e0b882ce86670064006818084ab26c41cb419387e21c02067c0f30051030611580cf0182064c12a833306b70f4c180c6a9017509561948478832703043d181930182033c115833106b60954502907b08a1095615982cb0096) (ReplayFast.packedGroup 6 0xf740aac0791361048e21686e881b7055400e40899f3216e2008c1230e6e2d9c1f28197033a036c008836b011104561a38b49059605b42b08114857b10ec7518eb103721ddc36c841717760af45fb42a18a72150c50841b188761d746b582a10cf606c425883c31e510e0e2a18aca860f056c33c42c98092010c0a442bd83d20e0c15e83f885770d440ad81e084e30cdc201871f04e21c2c839428785760c0a13dc4130ca909c638e871f0e2a1d8c164426d84e209ec143826d1a9d09ee6a0827b1a6909c66af8d3d04e2352a162ccb3038a30ba161c40514590b067f18d6c84bf03a45d1425584be0c1a120c1bd04a907660ec80a90481091616182c5058231ec67b824519a910de539833714f1095629f8254880b089c50f421b8766086a0bbcf991479046e15981770c5d02c615980b0822b045408d819d018d05de20c82cb01da07e40bb816d09bd0e9e08f802886f7014c0a4433f880a3f02183ca7f06322b7a106c535165904861e88d968163083405884370242065c0ce846b00a605da15ac25305f611fc1e582b4859f024c014412f825e1a9a15ac11d022e2ef4014429182ce0a42131c4351c5a3dac13186a682ef02a40a4416f82de05dc01442918cba0b9a128c12704a1097e196831d14d9046615a8118832b0eac0ca421b877629ca10cc21904361c520d7c407081a24e20acc2390051053e86184da81cf08c46e485dd218e039a0a5c2af011710ac0928306805b00b404589af0296167c4bc86210b1225142ab87670e1a1d842178bc50826102c222832906260c8c1cf889d1312259c13f8fcb10b226744ac8995066e109432d83e10e29052e04589af029e22743528995080e052c01684110af610bc32d832f12ce111413f839f133a40240ad8289019226cc28884c8829f052c016841101da07e40ad808b029e26244d989af0af610bc374839f0cb20c644b3827f1b46267480489948297022c4d7802d128a41ec44e814b1f8a25620a5c40d0c423054064825f0ece1c34000814b131210bc3b081e3084e056418c896682b31044222839f1b460f1c4ca899d0cb60cdc1a78e590e29052e2178411088a0e7c159817b059e0b7c19a86311329022e01687a30b3e022c3548b7f12e5022e01687a30b3e1aa45d340598bc20fcc0ac402d805a016418e879d131101660168059067e0a440458fdf12a5022e0d79001128215fc3d5899106f6022a002c14b00090dee20a8de501be1c7c1cf903e85230a447cc8952852306bc80089410afe26642008edf0f561c7c1488990867f00b402c833f06f60e9c22b8fcb064e25221d3d01d063a3f7c4a5437b80b20dec1d38457864e0c744b443a7864e0cb42e2895a86f7400480e84210af610045c2876b0eda0c7419686bd0e4624dc4ae81f3087e1eac0ad839f0dc625ea19fc02d00b215ec2008b850ed61db435e8723063a0cfc1bd8edf12f90dee7e5894f1eee0c9c1d38e931292251c20a8231200212846108930867f1db4391831d0ed61af42008327065a40fc1cf833f12fa25a42ad895d08ae24dc2e0897b03e60324118815b0bc90cfe3b687230a1e10043b68723207e1dac35e900105660eac114893b09b2257a045c31d1305016602c8331112d01662008b850ed61af418e833f00b211cc1bd894b111a3074045893688e70cc4193888a86f70cfc1988bdb110d016618e837b064e11cc02c8331111911ce198888a80b310045c2876d0e461884159805908020cc41968891110a22247bb84c7106e30521bdc331110d0cfe2008b850eda1c8c18e8327207e0cc4445839f111a1ee444880df0766223a016c9a5005a24f44cf907b09fa224a016c4fd133e224c265896f005a0dec20c81e702f60cfc197896108fe11cc03244cb8652224a016c02d01de2542016c893005a0dee18f897e805b265c212841903ce10e40bd833509961c3c3218e350cda00b41978960805b04ac159841903ce11cc01683030eea091c268837a899718842bd876109961a3a2adc989200225a215ec55b05790f761ee88d88ba7407432188b520e222ea2adc0c50ab5171609282530611166600e89b08ab73d6c5ce45458a86280a295c3b711f910c62c7825485730ae4218425981da0f0c1188dc901ce0ad4047809504b2405226cc83703e9135671484ce88d70484792820c835f0c9c4b940d185721cd200ec4d50a9e03442c781af00f225cc856858b003a254a0d7c4d50a9e13644b980d11f96254c053c58b215900763ff8fdb1c6a190c0998f23035606bc29485270a0e12f425f8029024e029c00e8308814f11ac053860909691356068821316a6153c26a85710b16188407d858b0b221d343b180791ca219644ba44d58a9e162c26c80fb09a9143e0d1896c886310c473944ef883203b46eb862d08320acc07685c689db0acc10844df822e0474014444b8566112a0a7c41303ce0acc07684dd02f608442268289029e08cc0c044dd81da0b3a26cd01d01a113562a189748967061c732444d882603b41088f1b05110346068854f0b31034626a84b301a215c422644b3897612ca26ac4d5097601e42a7896889ab12ec18f84b2898b153c22944bb89f612aa03fc07f00a5098e31e82628957153c2a6903c88a7150c4c240c78b46031a0cac425032905a62bd8452802300440b4419183223a72224c3cf089112762e58dee892f))) (q (q (ReplayFast.packedGroup 6 0x4480e80b10a9a04142178ddd02ae150c1c741578b1609842ba8e051ba104160ab82cd15ee14e40824005800a1c7a0abc5430fc62c7a058c54d002202c42178e1302ae28bc18c8a1882af3acc218853906322a0a058c0110a9a100c0588a370a72055a201c54d08063acc8484403948a100c5174433863a28c2218c53915c1100e20f83a7900a36f48294383878a037a130c3830022104413085ab01da07e4089828f829205b4147439d9f9238041f7862e851f03741d34261851e00441c190a504c2278418c89c7085e384a130c3830022098418c842f1c26153427d89c884c30e741d28337080615c42608345051e00441c190a508221454203865b0a7218843b089eb0b7e24842a68225085e26e44f28e1303ca109405589c304c21c5440682af08c1100e0088383214a100c27b89f88807100c1ce80110706104419b8423085e384c203865b20a614e43b087670e1a40c41128319139610c407881e51eda0b7a218c9b712422732201c28f13ce1404847439d851e00441c18061085e384c6ee831913890a3e0088383214a0a3a0bec50b02f90e0e1c18011071703b420c81f902da0b2c2d580dd0052047c0a443838a8a0e2c3f183831f320c744dc438b859a0e0e80e801086970f141a543178aee403a17ac01d062d036e20980da84a3168412842bd89563b92091c7fb02450aee0308ace83330d142184157868a066208cc1570579037606e81188543122c0c0427b87e60e2a058c0b1011103ee5d98d24802303ec00885431452162c1048a9f03b315cc4108590833b0aec39840fb865207642a180fb033a104c19188d3209e0c4c47a419d841200440ec8543014e23040ce8a39137a3e6c831426d8336069c1a1415d82ba07820ecc20901f607641e983c9073e00442a1826d08060c8c1c1846b03ca414c32d8425066e415a136c32314dd076607d81d90156077c15084130e6240b4104859f0c66150c217882904f609b429c82f5034e188c191865b08d60e946b242f586462a22136c59f08b214e45378b0909ae31320ecc0fb0a8607641e9832305e9076610480fb054240b40ec86250b3e150c29c839d08261cc4217882904f6184c26b826d05e90e3e2a68afe8543029c15042f58a9a2a0215dc3e908650a8615082f5080603ec0088543071e1d9c386854d0646196c525838301560f4c0ef82bb034e28fa150c2f501f614e42a182a1073a0c8c32d8a89025a0f4c0ad8d9685eb004410485430a9a27c451c8aff0b160bd42798b0485770e9419b82ba8433059c10c4433824a3f421edc42f1051067e1898a3081f712cc23f84b3002210cc07d84b3033e0f6a259c4b3064e1f8c1048543153d12ce193819f002208242c78a27144215c425985390cb603041b2820f144512ce193819f0022289c2b88209144214e4515854d0cb61e5c512836502b602ac6ea8a228963069c6db4473866a0c2a1cec5430a9a2cda0cfc39d08fe00441ce875509e6067c523854114890e76198832709ee40aa192c1a70ba90c3e7ed80c084a710d41ce423784262292008ceb302aa00447cc8543042602241298237061e24845018ab11f1e418a187cf9902a9094e10985431f32094c472830f11e9094e192831b152908de48c892102a908661d2900e841704940a44209868a11cc29c8198822f1d843b58da70d7a045a002c6df0009045e10480059b4e07941058219000903461e8833904a60bec5e482370052045c068447388e60a72091c3c5024511fe2a18ab088e741042d8446b8a8629d21c1c54314350996770847304c90d2e19c8bc902de0ae60f682b8853b0d142188cb51cb60d2c1a2829d08610d2e1c1846b0a72153c00e834b135a25dc07dc58b01f511ce2fe853086df3e1c028836e88d70d14109843088af023c0fc4431833214644d8438f8a3a28a21c2c5af1e390666082838503323a641c7831709ee125a0ccc10503323a641c7c4c10b3106660448061020a0e141c7843103320c4c56041998182115c1e784270b160c4c4ed81990a9a2aea218c3850861115e81680c0871f0e3c74c8598871f0e3c8168313145603c44df834d063228721c2c1051d3200741c1c4f309550b3e04f82ce86d7098470b415d82ba077a1a6c3cd01cd0b4e3b087690e2a1c1419a8bfd05a50c5e2a789ac83b3150c2a68b30833b15d42b789bc820b01840ec8105033a0c742c5854509ee150c18b8b24859b0c7403041d98112018418e8432833b06740ec87fb0a9e0c744d1419d833a0c741898ab283e71c8c81f419d869a06720ecc7fb033b00f400e4105820a0302030c0610705066680d80ab02b612cc0ef41238672105c0ba904303320762030c4c51d32022426280610b1615cc269842108020e142a18da71b32082c29c8123080206f44f4883115d6001414686df059a2b4a091c5390a862bac1a6849711ea0c9454a40618a8628c2002c061000a07ca044cf990112048c0ce836b1592248429c8acc86d73b3c1b584058a72125a1b5ca8f065223ba0cec4c502473e640918079063e14e41154123824606721a3cbb517390af63298342833b0c7c18988da824710ec39b8122818b1b6421d8ba5018a366c5ce412382463acc0aac5390181048e7cc8155033a0c7c09183131115048e0918313068d048e36c812908763a8c20780db011e048c1e082bc868f228c76c88e4833b) (ReplayFast.packedGroup 6 0x18cc0e681f71b7d07362cf81cd0c06360c2a3821e83ef342424c8d1a839b2ab43118d228233076427a8223003603040ec81f70412160c1928633003e079c5e8844707ca13ac27284e90d4e15ac2938119039a116c7f5422383b218cc00f8e6909ea167c5d08d228023196400841f783b213d40ec85830b2a007c0fb82090c26088c14c830907b9088e00d80c10c2612c40f381df03c20694712817307e212fc278869d1c86190c2e8875b054907de0ec82090036030422386330b06007c0f384a90c2a0f54134822303ee0464712848f1fd631146898d1b0702342208cc01b0182007c0ed8173023107de7d98b7107b904660f381f70231088e21c83dc8437086c52e8d610d0a361a10fcab10c4a2c9210dc6570cfe29743448d62835f06bc68d420989f20762100c2a307a9076600586ab1fe50736622813f1909070e005827d150906be341800282fb002c31982c08233427407f80c30a5d0436005821b15fa0ed453f41058016241c1d9891c803f012c089801b0182106400f82b30856413c42f85f3068203841f881cc803f012c7e3801e816f196432d8a6e80df05b40cd81da803f002c082806f018e18cc7f1801b018219ec025842f1cf2044c6ce841903ce1ba41cf80b704e6007c0be40b78016069405b809b03b620340ad8a8714f229cc2bd9008818f002c3198fe3018d04161ed804a80df002c025801b018210bc3198fe31052217c0638c1b00de3842063c00b2176184c68d40b78906026c251406f8832157c28582010be501860058119120d016e0b9816d018d012e02d82b3016e012c20c801b0182069400c81e7087201bc297405b816e006c060804b00c201bc2c18595083218cc372804b034a367427c8fed04460a54336869b0cee1a642b285f30b86417430c82d51f0a177c1cf86010662016c18f8ac880b713346ce868d0eb21d8c02d406f834a14ca030c0b7003603042c18595083218cc0fe815b009606946ce86e509f23fb411184a9052a19b434d86770d3215942f985c320ba186416a8f850bbe0e7c300810500de39a434687590e161d8c1738060820b23f448c8317121102de3ce81170016043448e400980160aec5748ad70af60022037c6e50192240448188510c421da439d84f9183223fa02dd02508a1006e00d8fc700b5006e00d8331016d006e05b805b00de006c1948535156102de05b8105064e066629a88e4816f016c037801b8a32079c20c804b059605ec00c801a80b702dc0378413209e016c0ac80b10642065a02dc06f016e146402d80a6832f002c29a8a8a82b3002c29a8ac4816f1e7403740798d5601e2037c0b71f8e01bc05b815920b22b2419888ea82b30c7c05b905900de14d448140b7801601bc05b82bb02ae23e205bc00b00de14d405b842f125a20a41978a8a816f002c05b415780161a9205bc0b70d4a0556005892c81b7002c59640b7801602dc57e40c580162c2a05bc00b0636241a037c0b7018a03ac03783dc818b002c06280da82333f9c49640c5801602dc1a281e71b663ac421d81970162045c10e8413023201bc06286e10b3e0fe47d486711a490466005831100de2aaa08bc00b175502de08b80b70a6a10ca08bc117016e1eac29a831b0af62b941938d9d1529045e05b85350b690436005843d0d560bfc18e88f8816f02dc7e3810d0a6a2b6a086c31f016e3f1c082c535123102de00580b701b714d457640b7801602c405b853514ad02de00582ff021a1aac217810508260d1428c81e710be02dc2c28e031dda3bd408c816d07f20e1428640b7801602dc3b08da7176e036a082cd9d016e1d846d38bb710be002c06dc535163102de0058df71fce15ec59f40b1801614d4496408980160f8a03cc00b05fe2472030c8511219007620a83c505720d2c19c8f211792056200dc0650035002e005801d0b61006e71a86430385002e00582cd0016007400d80b10332153c4c6401b8a9e002c030840501b50046198832711c9002e2a78011001601e46ce8104801701e404480b70a72004408280f1080e15cc00e858f0cb6414c3d583a707660d943b3841b07be1c341a7822505c61aac31586290036255c005899a816f007449e8579134102260588079880a00460ab8011003a163c1a285390182083c1eb8229043d00760ab801d01122f6c00e808900f2029e2088e350c8602841ab813504f605ea00ec0b7003a153c008820912d6029c4a640d78cfe000a00ec01d016f084c044401d8a9e101405b8011003902de05b8d9d03b2162c14e40b7816e035c00ec01d02a9035e2028010816f022405080b701ae24c44438b811291035e05b84f3014e15344b840b781120044050c2b3082210bc43f8e350c8604c41ab85a501420da406b82f70c5602da06dc209002225ac188888e8113153c06d80890a7212ec24b40db81621014044c1170022022406d89b08113045c0088089126e25a45c08fc51119022608b82f50111045e0088117053a06bc0538968853b00445a941af80220a7428985431131045e00881af022e114a0d7c01112a9045e00885730412162c21381af05ea24e44b58dc70a86045a17ac011062624d42bc8974853b40b408241c384f6070a130c31f06520cbc52d41fb8c6e08f40fd415789ee0416058854f003a04142c5853905ea0a741a48992820b02c47cc854f003a14e44ab40b189f6)) (q (ReplayFast.packedGroup 6 0x6ac490821d1e320174043804f0a0e13a41b082a0817f0c7c02b8921043a00b478c906701d6038c09480bf0082041409982d50ab603e4313859f02da0cbc1e683e2820b015c075821d1e3204a40718921005a10b47519067011e084c07cc54102e20aea071c0eb0426136a020c04300820a2202bcfc50182006c0718ec31762015c0ca8413043a0e6407c81f880af10b42098445082610b407181051f8a030400d8d9d005a03ac02b853702a906560718fc50182006c21681b9099d0416751810481c710b407184ce82db33dc62081c9197505a6310854c81c706b47e280c1003606a4071802d01d60902082c4d503f103e62168f19002a133a02bc0f901c210b40798057026e030400d82410059039e0b4871b204901e600e816d005a12c41d9847d007a05b425883b308fa007401683bf073e116403c83270ae101e607880e6803b05b400e81d30961007603c8195020a055c1dd82a704720bec00e832708a1041608b810484730c742b041958b3206542cc83ab02ae15ba0e9c2f50766055c23e41c3803605d430880c0832b055c2a7416d837a16441de86ab1c1e14fc26640fd874e0c9c1ef40e98a3a40c4148407f82ae0554738834880b70c74166401380fe016c1c5820901d2004c27d816d16ee178c07e901882db407403f825481d301fc05580a901cb1aac02a409f875a145202dc1950026077c06e801307e2027c07481a700fe13dc02d80c78d5616640be407f8c2e004e03f8013018e02a41e98209059603b420c828f03f1031e03f901d018e3c0412a90a50112401479640c780fe039405580c681cb039400984fb004605b417b419b8c420b520b6c53b07f1039627d8612819b049412a407f879e0f4480e825480a7105473d40198c4210846e6401389ee037400981a5034e07541f8819b00a613ec0a4816d024a006417482331bfe184c247802305ed00660ea819b034a074c00c405b882a097c11c8fbf2115015630985b91a3d004e07284f703b6004c24384e309d205b402d85870a91004e07281db002613ec27b852d0a62142c3598055019a0b8c0a1807e819b17e413380cd091e070a133c49d05510156296850b0a620e1c02a80530416099a02ac531070e14b42af8b490ace15940ed811f1fe2417420a83d11ba60be4802401980a600a4171882f00a9004e167801900250b3e072816d03b64204296804f0306157c5a4416d890e13a41bd401381ca03740098029009e076a009c01309ee142c167816d0b0e14b4271856a859f076c072c0dd0156024c05482cf1dd60cec072419589ee16ac2c380dd059e142c04f83f10a5a138c2a440e5828e142c04f809320a203941f3819505c9177613e831905ed175681d83408a8b126439287410a89170e15d82b90aa6043c2ab400b80162fa22e0c00b1ca910de005843684ab002c12a42c380160b0a016c00b005908560058214854f002c15345b9801642ea0c6c00b03190bfe00582fe8b6b002c7f145b180163e222d2c00b0dc116660058fb48b23002c5f9458f80162eba1dfc00b077d162e0058bf08aeb002c5e04573801625622b8c00b12f115be00589128ac3002c47c455b80162a622abc00b1469154e00589888a9f002c48e454d801624a22a2c00b0aa5150e0058b428a83002c56b4539801627f2297c00b15e9149e0058b168a3b002c58a451580162c42289c00b1671143e0058b3e8a1b002c52b44f1801626ca272c00b1631136e0058aec89b3002c56344d780162cea269c00b142913460058b40899b002c59744cb80162932264c00b1381131e0058a52898b002c52144bf801628f225dc00b149112ce00588c48963002c4d244ab80162ca224bc00b1645122e0058aa28907002c583447f8016241a23ec00b132911ae0058b0c88bb002c57e445b801626d222cc00b1289114e00589a888a3002c474444780162aaa218c00b1459109e0058ac28837002c55a440580162b12201c00b12cd0fe60058a8c87cb002c53943e3801629b21efc00b14c90f6e0058a1e876b002c53c43a7801629fa1cbc00b13b90e3e0058a06870b002c50643818016283a1b4c00b13e90d2e0058a128693002c459434180162a2a192c00b139d0c860058a868623002c46b42f780162a1217ac00b11390b560058ae8859b002c4f642c180162bba15cc00b15bd0ad60058860853b002c59a42958016248a148c00b160509f60058ae2835f002c55e40d781ae06ba13dc00d00321172139c0170f4d08a62c18dbb0021088e2e58ef2843f232419688ee841b17445b041a18342184a104c00b000a2cbc0fbc00b0419065605481471f39001619381f7000a3e641d982091ba21db43918c05145606541d9876d0e46301418e8a330ece1c341488a41065a0ad450e420993b60c7480e89ea840302ac30941f7800a13f47cc800b076607646e8876d0e460c746028a2d203a28d20ecc00b0a6a284a0cac3b31ba21db43918c05063a28a480e8a3082ef40ec5044005800a2a840bb8f99147505de2108b0920760c7419683ab159a29c415a8af2800b002c27e89f502ee002c55181bd084216340ca831d15ea0aec15a810d207610842bf83ff180a11f4002871c8233002c7048aa28023076427a81d9003603041048119003e111c25480110c2608040518099072e00a41ee81cd8872190c03290688023073400884cc839b) (ReplayFast.packedGroup 6 0xee436f876302b61abc6da87790662032432b861f11c223fc5bd88ce82170cc444a40f9864e15fc07c802d12e203c4851831d130237143d5898e81f31084193863f01f21bac38f8da5207e0cb455d8b01073e08bc54140f988021d8c42883bd109a13d459940a781f2042c0538b0e8217042c589851d1f8e1e8c4fb8589154903e607c8b0f0a3a044c7e389f682271034485810b0b362c4a085c4f50a3903e6198890a814f0c9c18e8aa5203a2b4204bc1ef02c23922004c3450162025c05385c30582083c00440a7812e0d1405380f8801302c415c85750a82025c2a98fe1059a0ecc32d8407068a37d41b280090e3e1564385827105ce0c1c2ad40a7a0ce025c2a982c10a6e136a04bc0971d66029a04bc34501620ae41d9865b012e35cc3b0870f0216155c08982c116fa15041e586ab02f9044e05882b9012e002c2ab81e50cb635cc3b3870d0ec2042c1d984070226156c1f08715066a0cdc18585408227004c05881170ac1042e05881950266156c05882b9068a06042ab80970f550426194855a8163042405885528213152c26d40b1800e02c4099855a812f15dc26d403b83120cdc21283b70ec21d9c6d3870f0e1a081404b837920e60d4408581090cde093c01d815f032502c61e9842f0dd20b34003855b1b8e1d9c3868da3057602c42a0821d066e0cfc26d40b1885e0f4c22283e716d2029e160853509b501ae03580a70822408408980b1065e0c92089c32f07c902c67f0832f0805029e03b807589163f842b8406b800e01dc03a848a80bb01740304007800e02c4009832f00c1001e070801301621044217806b02260acc43f80a1014e38d40038fdb0ce605ec1a1826d20c2171c2c381bf06b1044e058801300c201fc08985790162004c030831f09b5044e05880e10026018418f82ba80ff0c7c166406b80fe10bc07080130406248422f8db30db23ac403580c107ca0ed40a181870ce20e9400181450d32108c1ab83e281c302c4009815700c102c60098113003e006c82180c101c20fc4224407f85fe02c41ce807e81630bfc009806080ff018443c801e80c30b2c25980610a9e0074210903b02a90186030856f00fe15840588fdb045501fe1a4807f08fe15e40aa407f80c215bc19c83c1081e0bac03f815b2016098c189816d08a101861a481ab06920184373876d058901861a4806105d60dcc35780c902aa152c17a83cf058e0dac18842c7869a0c4c228406180c20c44163832308a10b1e2b0837306cd01861a482cb09661584030834905ea21647f0847e80c310342b0842503c60184167847f066e0e9432d8dd10ec21d9c3b587150e1a1af41a786af044a032416384a108a10b3e820856080c31044207845108fe018419b83a50cb6415a165c04d1d6602c411542c59faa0552157cda10ac10aa60de8c971932326c0eb81ad191d08762a083a50575018e03186fb04390a9e25f805706d10a1e21281e50e2a0abc77b407d887201f414342a185fe0a3e21e86aa81cf12dc07341a982ae06a20e1c3c50385099e1e9863884bf0cf40cec19d1c6a3f4c2158e010cf60a3c7db8c0904be0904133419d9c6a1a640ce838710e5067671a869903390a3e1e39021206602ea06bc63301ad09de0bf86330b8232f2133c3230ae1097e1ef8403064a2e2c1f2423982ce036a10ec5e91dfd07ae83d89fe83d30c7c1988ada83a7196c14841bf8aca12f409384788373419c0dc81bf1d66084c18f80f98aa603e426d41cf85760c6c22e41c986360b520e0c163018906fe0ab81b99f323acc026c04d05e906b62888544835711fc0c78154835311741c78515031e036a0cac58f0a9e158418a831080b31054171805905bd060608a8eb3041105b61e186e2828b0ed41f284370d8237420a1c3911e521a9a099c32307c504a630f90a8824b33e40e78c42823b0b140e581c1186104163b78392806b168c01a40eba0b200f401640e38a16060206cc6a91c1d02fe2078fd8813b027420d831d0ab5027618983270571021e18c831307bd01de1cb8077010e228c354833113a5021e1cb80870a0a2752043c54713b101de1cb80771146140c4eb859f174d01de18f8cb513a101d62bc840480d70c9402b83da809b152c0aa404982ce136a01ccc41190204e464e400d8b3a3d02003c42b03d601dc01c807500ca000430f83f703d607a40068801010e001c2758049009a1fd4274903509ea3b740358b4b16a2114a03ac03900ee07ac1f581e909be047404e80072042012406c8edd00d600b201cc039023a050c003406b97362d2c0df8bac807307ac01c813508aa428a01cc0010c3e07ac0f680390052001c04387f509ea03aa01cc3f703ce10ac03a806b18ea0c0c5a580390002187c2b485631742138433583950c46231a03bc0e3017e0f4c03b80eb8c2616e45e140e387d63f6205fc42b07d6111203bc3eb0856111409283d3079e000430f81eb03da05141fb83eb03ce021c014807500ee02fc07182e11d2e00e47c888c681c70f4c1e781eb03da051425140bf98023e8c1ca8b5704ee2d3a043c0010c3e003400384f30fe9017602e82f50826007c228847f080e15bc19b8057096610940f2832304b60c443b0904f0e2a0ac42b0405d88fe15bc0b8815480af10b439b805d01d6015c10e81551242152c016405d80ae03ac05f8413085a133c24481f9026e)))) (q (q (ReplayFast.packedGroup 6 0x302072c04101560074012832b0126065c0604093890209ba020c0250792083c0494025808200740558025012704c408f8542804b010400e80e5079e001c7748093015600940ea82650c2618cc2da87c70cc90396020801d01560392020c041000e0192061c007023101060ab83d4804b00941cf83a7076a10742ea4025879e0f940a08025064a00740038bfb07bd00961e7800703aa075c0f384130512010400d8ef501821614826909d01fe3ea40618024828302ac0988340800b126c002413989320012098c547000904ae2a88004824b1194002411f8a760012089c4950009043e24980048207124400240f9891a0012075c49f000903a6301800481cf106413d40a197b60282029c5d100a5003e00781cc81c304dc1144011826e0042046c5af04a1017e20385be8067310c019849b1a0e3df464184951a2213a464f8139029200741c484f500a2025a019cc4304d2001425384ad0c0e04946888d0700be1dcc0198d29011a1b143618e0b0df21bec72685eb0006192c3af8ceb041a337443585c916be040c690822d09820afc1a2866681bf3674016400980120aea05fc2ff003902f600385730a96143205cc50109fe0072042c0850009029e1de852a812f07840dd802c8107004c00e406586520cbc1ef40618b6a09da02ec05d0dce1db46da81570b6901760ab81ef037a042c72440558a361482026c48f000900f60ab801c8077118c002401d803a00ec02681c300c100760aa803d0a9e15bc20e801d207500f6026856f00c2015c259842503ca00ec20b80e1079e05d4799815508a200f4821816908163bf415880c905a500f6157803b88fe00ec030854f00220bd41218154807701840aa805d0a96217c17a4005800a00f401d891509fa125a01dc03d000a00ec24b81eb09ea2c72025c4f50059001602a8065009600ec04b800480ab02fc02a406580aa1aa421780650106434c57f40838a961b9c3b6804b00763fa4002406580aa1aa41a2804b007605fc02a810f1981015601d80050096114c76c85128097015482a804b0c663fac697405580963f2402a404b80961aa401d80651f320ca4030404b8096029c01d8005081a1aa42658065084a188c6e38c150ec21d9c386842f01060f3c8208da304fa0dac17b4083814e00ec00281e30522074c07483370281019600381ae80971aa401d8005000e06bc5c0829504be0c4c13e403b80963f1c025803b205a0854041845300ca029c0b8851280cb019401d804b205a085404182db08a50196041804b078e0192041c04b0106217c0534083809600ec2c28ef502b640b410a8513074a0c5a032c03b009640b414a82f708a6020c05c8157042a16146ce81fb186a089c0d7404b807a125c27a803b809600f424b806504fa00ec1a28215082602f407680dd08ae047c0a480950bb902f618981ae80cb012c01e849700760d1410a84dd10b206bc19182f68077012c148803d092e0a74310902f0ec21d9c38681d3080e00ec14a80bd033a03a411284ed00c902f601e8497082609f42178445073e177401e849700ae132c13f8829014e114c19b818905e500ee025803b063e09f201dc04b053a1884817803d092e015c265832f05ee101c20982b505d602f4053803b209e114a05ecde3065206ba032c59f0c663fac691404b9f8e00f40258ad9063e00f40258ad9122a40041898aac809700f402584fd1229012e0f3803d163a012c09584190b061b940fe80c901e6037c0988065017a054457b80e70ad5037e3f6804b807a0ca4556403d809637e4025803d057e36fa025c4fd022500f61988213022603e401e88bd2002289201ec11301f207bc21e8421007a40040258895080203ac83e80271bea0e7c47f80df014d03ae08990010e3e1d8c358891e807b044c075871f0ec600f207cc005042615fc07c88e1117a0acc19688cf0f5623fc0a78dc881f3084c07c901d144903e600281130426407407c4143878608ba089c143052a055c21e81450022044c28982150aee1e5a0a2c145083e108413e8213099505160028143175208520a1c14300260c9c0d7414388a610047cc84cb028605141478e0e828b114c05383a908023ddc38f876309ee214414e414397da135a099c1331b121a0c6ca41338d0e19fc6c541138522144c0b28452821f056c7e781608217042c22c847d02ce13c2085c5c103820da2002c38509fa00144ff838511560cf418f89e4800b001419888aa800b043c0538385022636cc099810b000904ce08780a70952044e08780a7127e0ef40899067137610840bb4113927e282c3f28f991375043e20e828b141100f642883271b7e275455b803d15363f9c55c40eb863a40fc19683271522297c4ea8dbf01d6171405340eb8742394c0758a9a81f303e4193871f0ec6214427a8ab681f30c9c18e8a9103de40fc1d580a71fb603e46df8005887a0014193831d065a2a440688a5e8217029c07c843d0096042c00283c50706043c18e89e4821f029c117831d065a299a085c0a7066237e41968de3119d012e8009059009503e607c810b066222f2085c327144a0c741968a2f0896286207cc0f90216043c141871d1b4e36945059001064e2aea087c93f20020c9c4b8410b8182042c200884d021e0e7c1988dbf1bf2037c47f40f98842100419380f901821634085863f1b4a062c42686eb1cca) (q (ReplayFast.packedGroup 6 0x191463184eb18562d8c2f68c650d32319a092c06902a502262ae8e6880c713f43048089079a172c1a2812505320a8c2e885cf0b7609a435586211a8a04a46aa822d09d2139c3788cad00c63632044c14d02a213f4274829909ce0c1404486ab088602c2044c0890139054630484fd00260af20a6c6210546172c304800501f2318208fc11f155d043e0268deb029a043c0758c60829b31a40898d7a827f040c68b412998e235f40818d7481a3034463080f918b9034600281131add02860a6877a80bb040c62d401180ba0044009809f8f3a0272008c01100b901fe02e801100fe0174107820880ff017403f901d01a2106c19183a680ff017415c80130626106a02ec79d00fe016c2bf805d013e02842b987ab08f9028602e805b00fe027c005857f041e2fd425f87e508d5027e2bf84bb041e027a02ecfdf00b6007402e813e813f12c415c845d0e92133203fc05b013a050c12a405b813e01dc050807f071e407402d40a180fe00741c781510252028429c415186360b32094c129059a10e403f838f003a055c1b4809f00ee38d4321866d08f6091c6f8412980fe0e3c18d801c8023004400e40a19fb60764269409f80fe0c9c1c7407f82c214e4094807700fe0b3410984c9013e0da4820845903120ebc0af84251b4e1c3c10281071c6a0284184409f82c214e419b807f059a084c264842b0252027c03b83a502a21164143816282a3058429c8129013e01fc166821309920e9419b8345084a16c403b832304b60c943b083d3048a1c5203fc1610a7205441b4812900ee0ac404f807f0b621c640b1c76104b501fe03f8fc500390546217815082bf1d840af4151881e11140948077079a0c34192412980fe00747e2807f003a04a480e82cc82530584003845902a2132429c83af00fe00740b18369066e101c32d82f30e121d848398df70d2208940948bdc82c7058c1e6861682c70c6419240a18cda0dfa03fc15706d204dc03f816302ca001c0b08539066e11641d182b3099210ac77b87611bee02845ee4165842601fa0b1c32900ed05860b0854b0695058622c800700ee058412f831305990586024801c82bf3bf41a5412f8aaa3ffa078cf9902a203c476c80e4825b03240ad823100b103c67cc8151031203c40b184e481e306247cc8151037a063408587710c46111c30f86210a4e03c42cb90a9025a195c20a823b05ca0adc0468127025d055681680ed06c1054629c81890991053e02e83688217042c2da817f0c6632f20a3c5af1f4e304a09fc02d027e012a0a2cf99003904fe27a81b88097012c278853508b5009e01384aa827331b409c8c5e821330f407c8c3a80d701241ad806b00921e8c13040db80061a145bc406b80920c0402487a307a60094035842b1bba18cc06d8049026e311409f8c8509ea040206dc3d31bba036a035c0490856377409b84131f9e1d4c0b986e9003e18cc827802500d6036e19780b680d704dc16c84f51d150126008800702120ca4032842b07a63774374806b000e0f4c3748ddd0916001c2238077031e1012008c137007a036c00881cf028a012411c838e8093051409b803d0022036c0e7831b00920b320a2c0db026e00f40e78145063600220a2c137007a0044307838e81b704dc01e8011054206a406d8535061d006e00d80c081ff16d407f414187a2009209dc43b1d2213e427583470c1504ce18f89e282130c7c084411b80ce014423440f589ee0072013c0270a4e0eac20e903b0a1d009e08f8141004e0e0407a8ba9090503d608f80270702046c07a82d4823704cc08ad01d003903d618a81430641009e099801d004e1e2412c82d5062a0c82013c133003a04542638141083203b424183b30cb6009c016811b169207e416a856d0a1e056c18a85351fee0c8423984d0804f196c1d980ed0802009c3d5871f0ada1c2c3b180f5205e056c09d4115822a419c016850f0a6e13420a0c421083e131c10982d4827737cc1a941338392378c1958320823f047c19888e2823f04cc08f802c826704cc18e8a928267084c5138421026640ec55f413387560ecc1dd8aa7153a0344530411f877a3e64513811f03e61db208fc4011fae2afa088c05d054d03fe3198c4481cb03fc52380e514521e8c28640e581ca0ca446040ff81ca0cc446040e581ca28a40cf80e51452143465a86a9064e291a072c50d0f46291c80e8432819701e467f40418b1601041d340ab8222047c22d409f881a102c03b40418b16027a012c02509f2075401280410156113c82584e7050902ae01284f5008200943548041079e3cd430980670c66184c1cd8132808302ac020802509ea3cd2020c0410156184a020c041015600940ea84fd00ce0e6c00180c101ca147c09c8cc480cf03fc68780f91a0501060558041004a13d4033813704e6019c01280ab09ea3cd4309813b1a0603e40658d0e8277019c01280ab09ea3cd430980ff019706f40eb851901960e7c274813b0551032e63b8c7f035a31f2033c02509fa075c0558613004a13d479a804103aa0504710867b07aa0d140748cb91992339c681821700ce144453b84f504e631fc45780cb124905062988e350a6613a42738ee10886087a08ccd0d0272347a07fc10f02723402072c51f199102ae27c8024812704c45014041804a08a40eb81471bb5009601283c9008202ac072809303ee) (ReplayFast.packedGroup 6 0x103c1f28f95006d019600d801d0c2e0f7c2178445081e0f941d28313076a097c1f14041803600743108623064242a41ef40118036007401382a500961aac0328cff00f2004402040658d560f940868f950f65018635580ca804f009c027c01b01e9009e0138061085e1114207823f009e025a030c09f004f0afc30b86ab174e009a02bc5f91e25012e13486130036015c61b826b186a174472b860d188619140258c4080af09a4309801b050209d466985d11cae1834675864519d2012e05c85f88093392c233824a807b006c0414039828a006e024801b00720d14085401b807a006c06f403d80360ca42b8403982ae006c024847c8037090409b803d003606e402580390989012e0dc801b022e04440b880e48037006c01ccfdb029a045a00dc157037a04dc05f8117085e012c00d86e907b203fc194831f052e02c43218038809706f40ab8061029d00e602b8f2d06ae19b4223848b080e0cdc1248287025d006e01c813700363f1c120804a80af0edc1d7852e809f0a94155804f20b500e601c8fc71f6e09fc03240398072015c01c84b90b0a079c2b540578126104c3a18f151f8e04dc01e80e280733f1c09b841300ae024c016808500e616942cf803917a2157c75783710a2e424a01cc02d010204dc04880391cc242740d94073826e3f1c049802d010a02fc2408081016601cc0538c2680e7015c28b8072816704dc7e3852d007a081a039c02d0826015c0f38097023a11040398e3e814f00b47e380910396029c09e8c8e814f055c0798e8c8123071404840939f8e0122048c13d19210196214832f00ca0f9432d8d9d064218846ce84130122348c18f8461056602c2048cfb907ea346c323831f1a52190c05840898b3e1694691400581d600146b8407b8c2600646f7407780ee1e8c00e407780d218840f7801d00c604042cf80d50d52322a034c089120201a448b801d20aa01ea034c0910112240403b88ad064e238c0a188d1077601a2048c90d075601a203bc0891202007482c802d077a01a603488bf084201da044c9250112245c1d9806904f222fa044c925003a0224486853501b208aa044c01d066e0e947e38f7f115901a6034807b805a152c4924077a0762492034c43b20ca030429a892480c700740cc822b00aa237c031888b045201dc20088e51fae15e43b688db0e460a340c288dc80c7015446f8199045610041de88e51fae1db439187bb048641f446e88db036222da02ac1990456239400e805501b2237202ec1a71d1901562bb801d1f8e01dc2a5888b20aa086446d403f884a2e2201dcd5d00ba356a00fd059003d00460918010806719641a0402186de11d200cc019004200ec05d402180aa182400c85d10b9e172c2e68269004235d46c78d45007e187437886fb006632b427484eb025235f46c6829b1e923552019cd7504d200cc0948d7d053635542f78b62806709a42738d8d0f7e355414d800518e10086031801900aa173430485cf0ba20084019813f189100ce03480630032015404984fd0b9a18242e785d100760084134829b19de338c435885d0de2360437d816b06ea333c059803280d300642e8806304d2191403486fd0df221ac65284eb1a8d01a6031801900aa024c27a86090b9a173c2e880210c8a01a4275807b1a8e064407b811f191901a600c85d10c1209a46558ca5020621ac61686f1053639346538069012202246584063803201542e685cf00c5024e05f807909ee004c2d240638d1235e2010c4e909ce008414d809309ce19140028c72804309a4010809300c619146ab4063814e03442f487bf00c6093471d8377196103466c88caf0d0205ac6c983751c763342053c6fd0df221ac3228d46812719146bb40898b3a168475e8eb7024901ee6bf810318e5018e2f487bf1eba324a02ac609003200ec2e885cf0b96356c6b380550536316c0818d5d09ce19146b440558c8a35a427384eb022500ce1b680888033054435485cd0b9618242e885cf0b2613d427e80330536006402a80630d12344a031c0f90d12342202ac4e909ce138c3b280710612421c1ee8ec90e9e1a9a00cc4fd09ea1aa4095802d0452042402a8131115e230448c80191249015627e822909ea024a019c6090076173c031815109fa13d42c986a90c1200ec2e785cb0b3a00cc5e380d109ce01ec0ef802d038e30cc0428055014e35ac082407b9c4a01ea084ceb31b6604ec36c40338c12173c01d810909ce19140194093812604c41988b24812741ec198809282a318240a8801d00920af20a8c03b0c121aac21784f71bc2054413382bc82a3169401d86e90b9617343048da30b6a05fc5ad80a9000a31ba0a6c31f0161047e26182d1023d044e6ae8d4d1a7e21746544109821200140898d0080c730e40028cf08077172c151815302be00ec09e8c408077057c0a9814d0532172c273803b05e20bb46a9403b829a13a414c84e7060a0544304816100c600ec47a416182c213d427e88f282c3007427b82d482bf05443048005029a054c0a88299054617441348c35186e21ac37886fb0f7e139c6214153829a054c27486450db5054e27485cb193905460a685cf0b96341432284e71a0d05360a885cf029a34020a8c5cf029a0a8c61d860902250536304800505320a8c2e885cb04d205446258c5318c2053443541518c1203e20a6c6f10df6))) (q (q (ReplayFast.packedGroup 6 0xe0018043015e026400d8019001e00a401885fb0a52077400e84e3052e004c1ee8135008d00c600780310282035a018c0af014607741f881ed0a4a138c023402987a602ec60381dd003f00c4712400f80961424291800f03ae12a4242801f00b2198482785da803f075c10d400f8096148c285801b0092028c04c81d109ce12a400e84e90052003c35385d7003d012e0eb8099009605bc31a404b815e138c0f680478096046200fc3ef1e56007c60581828033000c02180af00cd000e02180af0032182c2fa807b0546000c3428cf28087010c02380710136184c0334043804a016c02181dd014a017429480db0bea004202ec0a50c260094052811a80b7006c00a80b480b30d8c319404780b2006c023802519e50166110801b008e1a2c6874047808e01c425280b480af004403d8256809f004403d85ac809b14a410d400781de001a00fc01f000d012e3c88006809308a400340458b2a001a020c0e1000d00fe19e8006807b0644003403b8ffa001a01cc7a3000d00de7e7800680671aa400340318b26001a017c581000d009e0988b24803b13d4003401b89fa001a00ac4f9000d004e2738784801b001c800801f001a0ccc00384190566160c21c81ff0bce033a006c0070832400a005c4b5009900267e380078012003400381bd02150026004800d0016001c0de801b003a03b400a825f04fe0a2422680e707e6004c33d8d6b1b9e094c02e84eb059100560048007041e0902004c00d000e06f400483d7018d0026005842f1bc2001c0de800d0216003400381bd07b210bc009800b082200e400d801d03ce03b481682891c02039c1038e1b028e13bc3ad800b000e06f4004801b003a00543cd8127046a02b415e401589ce07c2009c241000d00360068015000e06f4030400d809e004c006800b082a002400d801d004e03b401782310786309402c85e10c3e05e40478095046a1d4427d8009021d00be00a800d04a9009e00a86ab002a016c027800d001600243e78255182a04b43b84015809e00340058009003600742178ee3004e3edc30b9039002a0324076805b009219a41904015804e001c0de8039003600747db8371009e004c005802f00b2005470d806d029100be00590a3007210bc77180271f6e185c00381bd036e0dc4869841504760d7c1aa808d18260114093863d1e59009e00d801d0016001c01780ed00b603247db80f1004e192460a402f9dc610bc01c800b017a003420a8fb70c2e00bc0fc8fe506ba39e400380091c960ed40198189199500be771801b003a3edc00380f1004e13ec2dc402780123322009c00b0036037400e400d8016006c08a400b8036007400584f70b49002e00d801d09ee13ec2cf800901d23462003c00d0036007427b80070012002c01e85a50b3e1aac6c686471b09002e00d801d0026001c321809c800f002c00d801d205a00b474c801b00160074816802d000e18cc2da80888017002c006c04f0059002e0058e9900b600e42d8800b00360074003800d04be00bc2188447091610340618425066e009c3b0402f80160034017803106460f92018c01b00620072017c00b001a006c00e825f005e0c8c1da8031a09e0fa4045402f801a016c00580090036007419b83a50afe188c32d805f044a00bc05483d3055900be19b83a500b615fc32d862300be371c3b084090036007400380390b620b0c212802782961c52006c00b0036007400480b1001a009c05483d3055a0894217844507f60c4c00384470916030c19b865b074a40da013c0b1000e021a006c00b095200340584009801217dc00d801d09f6004630980190c150036003831302b21362005c79d007a0272004c00900360074005800d003202b4305807b0b4e17c405580310b65003673380088017006c00e80a90401002600d801d00960034008800b0012009c209802f053e055400d801d205a00dc2bd8313084d00de00d801d205a0f4c016854b00360074816859f0b4a0f341e3839f0b6a1a3c3b087670e1a0974062840509ca307c20383e10e3100be00d801d205a0c8402b8621005e0f3c016854b068100be1f28f950fe1009e005804b001a0044013800700b600e400d801d081a00dc1ed861308063f841f28fb7076a00ec3b0876b1b4e1af401f86af020e00ba01dc01b003a2e142808320806f002c025800d0022009c00383cd0215009e02d8009010e0c4c1e683d300e900261f183cd0011002e008809d001a1aac008839f0072006c00e80270c3e00dc02d87790ec2369c00582b9097601fc28a8cef00260bb401f84b0801700e40058dcc806f172c00d801d083203b401b8f7303f1009e355801b003a13dc0138d27063a066a013cba70955004600d801d0c8621ca006c0110b9600ec013800d0081009e01d801b003a009c00885cb11e206d40d085011de50106238807c8077010400d801d004e0a94008861f0002172c03282dd202a08cc0a482fd09d21aac004803b0a02088c03980790b32077c3508435071a0b5a039cd6905de353201dc6ab0c1601ec01d85f10d421662032c09d0083006c00e80110c2e167c00685010341009e008801b003a01040698149004e006c066801c808300442e5804b004e03f400d861f003a00dc02d8c150192082c12a40378036007440b82b70421009e30b8f430023012c01382a5008200442178065088a) (ReplayFast.packedGroup 5 0x5e00d80171b66007c10985bc803f006c00b801f1d6608ac00d80171b6614d4487401f8036005c759822b0ce23ac40c383ab003a01a442883270a6a1d84031831d0e1e0df439e8335003e16dc47a401f8036240a00bc01b002e10f402480230042006c21e80490046007403488a7003e0ff4862871e8047006c00e8069064e018c2be801710a21db4391832d03460c7401180250ba61eac47d8de31195009600d831d11721eac47540238036008c1c181431191008e00d88cd1bf623b2010c31d064e229419680631bf6228200bc01b003a10f402480c900d2005c0128027003610f4024889f1b66008a00bc01b003a10f4024810100421054830801700560ce41e28f5f1d0200d2015c01b0056108421e8049004722a41d580228057006c00e80c900d2009e1ff857d1ee24262010c01b003a10f40248101019201a40108027084200ac1d8831d07560ecc47d8de311d500ae00d8027084210f402488a70766008a013c01b019210f40248025003610f4024801d00d2008c1d98669114d008e00d8401003a01a421f82930e3d008600d843d009203240118021004b006c00e80c900d2107c3108c15046e227a011c01b087a01242108021865a006c00e806911421aec465401f8036227c29e88a68033006c00180488027006c0094011803601a40208a010afe10345928fd50ed61af40fa80c917022abc2bc8af91ce2056c32c8027024229ec30280111a3643040158d031f0e0b8a008c4151ec2014c74a90bd07da0082005c01b03d223d418e8918800b01ec00c869e8007000c00f80308007001400183c91f6e217c0f080a103bd000e01d801d000a000c5da801508d9001601980051f5a002a002c03b002a01ea001c003002a184c1e980570ace157c027807b003200746118005007a0572002c003002a184c1e9801d0f0600442d4807b00363ce40358ba101f5000e00a80050046000c23b8066804700742578f34803f0f4c0124005803e00140378043006d0016035801b000a0f3c1e9801f1e76007401180771141008e30286331cd2350c1408c6a803f01ac011801f03b6001400583c9003a0f4c1e78fe500363b841cf80690af600e40ad823d101a232c81188cc804700141e983cf016e00141e483d300163b84011401f801614a401d4005809600140178047008900160f081df034a012c0b781ed002a176400f80048097077c0f0801d0c660054359804d0015011e00e81e103be06940b781ed002a007e2ec801f0015010e0288033001221ba018c033017500a600e802c803317c40084005800a04e2009c8b911de200c47a400f825600b2001c003008602bc051801d08dd)) (q (ReplayFast.packedGroup 3 0x540988009140500060008007126d00060018000800b005400e800b006603a40028d1e80170024007800b0021000600481330001002e83d800080130cc40004007863e000600d8001001200cc00e8003005a001c02a8ba10b3e006c00e810100d2322c06a854b115d001e01c8001802a006c00081311231000600d801f003a005c01683bd00d2100442883270ed61db403186bd0e4600044878ce51152001c83e88ba8003006c00e806910a21dac35e832700c61884000831d065a005c016843d0016339400688a5000e004a006c01b1bc6371400688a08017006c0058de311a5007e00d801d002e00b403487af10a1) (ReplayFast.packedGroup 0 0xa8001003204ac0144001802a04ac0028001007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24643 : (runProg 6 (evenMask 217) (s24643,get4 s24643 0) p24643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s24643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4278,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,Z5139,Z722,Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6550,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2628⟩,⟨⟨Z141,Z4675,Z141,Z141⟩,⟨(R u24 Z1001 24),(R Z5375 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z1796 103),(R (R Z6941 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u60 Z3056 60)⟩,⟨⟨Z297,Z4829,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5611,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z2069 104),(R (R Z7444 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3505⟩,⟨⟨(R Z509 u106 106),Z4969,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1385,Z6106,Z1385,Z1385⟩,⟨(R u109 Z2357 109),(R Z7795 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5209,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z6678,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z180,Z4752,Z180,Z180⟩,⟨Z1031,Z5437,Z1031,Z1031⟩,⟨(R u104 Z1845 104),(R (R Z7079 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z334,Z4862,Z334,Z334⟩,⟨(R u24 Z1213 24),Z5711,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2209,(R (R Z7479 u16 16) u80 80),Z2209,Z2209⟩,Z3616⟩,⟨⟨Z545,(R Z5005 u106 106),Z545,Z545⟩,⟨Z1414,Z6194,Z1414,Z1414⟩,(R u113 Z2508 113),Z4066⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4443 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z5252,Z932,Z932⟩,⟨Z1639,(R (R Z6788 u16 16) u80 80),Z1639,Z1639⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z221 65),(R Z4777 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1096 24),Z5475,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1924,Z1924⟩,Z3341⟩,⟨⟨Z380,Z4912,Z380,Z380⟩,⟨(R u93 Z1299 93),Z5802,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2253 44),Z7552,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3726⟩,⟨⟨(R u44 Z569 44),Z5068,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1440,(R (R Z6314 u16 16) u80 80),Z1440,Z1440⟩,(R u49 Z2528 49),Z4134⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z984,Z5318,Z984,Z984⟩,⟨Z1712,Z6851,Z1712,Z1712⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z281,Z4803,Z281,Z281⟩,⟨(R Z1143 u88 88),Z5545,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R (R Z7409 u16 16) u80 80),Z1975,Z1975⟩,Z3454⟩,⟨⟨Z471,Z4941,Z471,Z471⟩,⟨Z1349,(R Z6026 u64 64),Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z7720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3873⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5103,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z6394,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2575,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4314,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z747 u16 16),(R Z5150 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z6578,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2670⟩,⟨⟨Z163,Z4735,Z163,Z163⟩,⟨Z1005,(R Z5397 u106 106),Z1005,Z1005⟩,⟨Z1815,Z6956,Z1815,Z1815⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z302,Z4838,Z302,Z302⟩,⟨(R Z1199 u88 88),(R Z5632 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3563⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨Z1396,Z6126,Z1396,Z1396⟩,⟨(R u45 Z2383 45),(R Z7841 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R Z5215 u106 106),Z904,Z904⟩,⟨(R u93 Z1580 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2770⟩,⟨⟨Z184,Z4756,Z184,Z184⟩,⟨(R Z1038 u88 88),Z5448,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1851 104),(R Z7127 u64 64),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u103 Z341 103),Z4871,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5720,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2235,(R (R Z7483 u16 16) u80 80),Z2235,Z2235⟩,Z3633⟩,⟨⟨Z550,Z5016,Z550,Z550⟩,⟨Z1419,Z6218,Z1419,Z1419⟩,(R u113 Z2512 113),Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4486 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5263,Z941,Z941⟩,⟨(R Z1655 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z247,Z4785,Z247,Z247⟩,⟨Z1102,Z5510,Z1102,Z1102⟩,⟨(R Z1947 u40 40),(R (R Z7301 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3357⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4922,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨(R u44 Z2257 44),(R Z7565 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3756⟩,⟨⟨Z579,Z5078,Z579,Z579⟩,⟨Z1445,(R (R Z6334 u16 16) u80 80),Z1445,Z1445⟩,(R u49 Z2532 49),Z4146⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4595 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,(R Z5333 u106 106),Z989,Z989⟩,⟨Z1736,Z6869,Z1736,Z1736⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z285,Z4808,Z285,Z285⟩,⟨(R Z1147 u88 88),Z5554,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7418 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3460⟩,⟨⟨Z481,Z4952,Z481,Z481⟩,⟨Z1355,(R (R Z6042 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z7729 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3877⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5108 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z6426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2588 49),(R Z4226 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z5172 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1528 93),Z6594,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2678 u124 124)⟩,⟨⟨Z167,Z4739,Z167,Z167⟩,⟨Z1017,Z5421,Z1017,Z1017⟩,⟨Z1822,(R (R Z7053 u16 16) u80 80),Z1822,Z1822⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z322 u39 39),Z4843,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1204 24),Z5658,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u44 Z2151 44),(R (R Z7457 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3574⟩,⟨⟨Z525,Z4982,Z525,Z525⟩,⟨Z1406,Z6150,Z1406,Z1406⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7850 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4393 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z5228 u106 106),Z920,Z920⟩,⟨(R u93 Z1590 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2783 u120 120)⟩,⟨⟨Z188,Z4762,Z188,Z188⟩,⟨(R u29 Z1044 29),(R Z5457 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z7172 u64 64),Z1860,Z1860⟩,Z3319⟩,⟨⟨(R u103 Z345 103),Z4904,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5754 u106 106),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7490,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3642⟩,⟨⟨Z557,(R Z5036 u106 106),Z557,Z557⟩,⟨Z1425,Z6242,Z1425,Z1425⟩,(R u113 Z2516 113),Z4103⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4516,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z5279,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2934 113)⟩,⟨⟨Z263,Z4790,Z263,Z263⟩,⟨Z1114,Z5522,Z1114,Z1114⟩,⟨(R u104 Z1953 104),(R Z7394 u64 64),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3378⟩,⟨⟨(R u65 Z441 65),Z4926,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5986,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7620,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3764⟩,⟨⟨Z593,Z5088,Z593,Z593⟩,⟨Z1453,Z6350,Z1453,Z1453⟩,(R u113 Z2552 113),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4603,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5346,Z993,Z993⟩,⟨Z1761,(R Z6877 u64 64),Z1761,Z1761⟩,(R u60 Z3009 60)⟩,⟨⟨Z289,Z4816,Z289,Z289⟩,⟨(R u24 Z1158 24),Z5587,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7434 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3488⟩,⟨⟨Z491,Z4956,Z491,Z491⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R u45 Z2331 45),(R Z7758 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3976⟩,⟨⟨(R Z693 u16 16),(R Z5120 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R Z6446 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2602 113),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4342 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5198,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),Z6662,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2714 113)⟩,⟨⟨Z175,(R Z4744 u106 106),Z175,Z175⟩,⟨Z1024,Z5426,Z1024,Z1024⟩,⟨(R u44 Z1832 44),(R (R Z7072 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u103 Z330 103),(R Z4852 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5688 u106 106),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2189,(R (R Z7474 u16 16) u80 80),Z2189,Z2189⟩,Z3596⟩,⟨⟨Z541,Z4993,Z541,Z541⟩,⟨Z1410,Z6170,Z1410,Z1410⟩,(R u49 Z2493 49),Z4050⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5240 u106 106),Z926,Z926⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6782 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z192,Z4770,Z192,Z192⟩,⟨(R u93 Z1082 93),(R Z5466 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3326⟩,⟨⟨Z354,Z4908,Z354,Z354⟩,⟨(R u93 Z1281 93),(R Z5769 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7500 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3651⟩,⟨⟨Z562,Z5059,Z562,Z562⟩,⟨Z1430,(R (R Z6294 u16 16) u80 80),Z1430,Z1430⟩,(R u113 Z2521 113),Z4126⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z5298,Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6834,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z270,Z4799,Z270,Z270⟩,⟨Z1131,Z5532,Z1131,Z1131⟩,⟨(R u104 Z1965 104),(R (R Z7405 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3417⟩,⟨⟨Z455,Z4932,Z455,Z455⟩,⟨Z1344,Z6010,Z1344,Z1344⟩,⟨(R u45 Z2301 45),(R Z7631 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3859⟩,⟨⟨(R Z612 u80 80),(R Z5095 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1463 u124 124),Z6378,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2556 113),Z4171⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4652 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,Z5358,Z997,Z997⟩,⟨(R Z1787 u39 39),(R (R Z6932 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u127 Z3043 127)⟩,⟨⟨Z293,Z4821,Z293,Z293⟩,⟨Z1187,Z5599,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z7440 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3496⟩,⟨⟨Z502,Z4961,Z502,Z502⟩,⟨Z1381,Z6086,Z1381,Z1381⟩,⟨(R u45 Z2336 45),(R Z7767 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3986⟩,⟨⟨(R Z718 u80 80),Z5129,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6518,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2614 113),Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4280,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z724,(R Z5141 u106 106),Z724,Z724⟩,⟨(R u29 Z1505 29),Z6554,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z158,Z4676,Z158,Z158⟩,⟨(R u24 Z1002 24),Z5376,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1800,(R (R Z6942 u16 16) u80 80),Z1800,Z1800⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z298,(R Z4831 u106 106),Z298,Z298⟩,⟨(R Z1196 u88 88),Z5612,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2071 104),(R (R Z7447 u16 16) u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3506⟩,⟨⟨(R Z510 u106 106),Z4970,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1389,(R (R Z6110 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u109 Z2359 109),Z7834,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5210,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z6690,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z181,Z4753,Z181,Z181⟩,⟨Z1035,Z5438,Z1035,Z1035⟩,⟨Z1847,(R (R Z7080 u16 16) u80 80),Z1847,Z1847⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z335 103),Z4863,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5712,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2229,(R (R Z7480 u16 16) u80 80),Z2229,Z2229⟩,Z3619⟩,⟨⟨Z546,Z5006,Z546,Z546⟩,⟨Z1416,Z6198,Z1416,Z1416⟩,(R u113 Z2509 113),Z4068⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z5253,Z933,Z933⟩,⟨Z1645,(R (R Z6789 u16 16) u80 80),Z1645,Z1645⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u65 Z226 65),Z4778,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1098 24),Z5476,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1943,(R Z7291 u64 64),Z1943,Z1943⟩,Z3351⟩,⟨⟨(R u104 Z383 104),Z4915,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1304,(R Z5838 u106 106),Z1304,Z1304⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7554,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3733⟩,⟨⟨Z573,Z5074,Z573,Z573⟩,⟨Z1441,(R (R Z6326 u16 16) u80 80),Z1441,Z1441⟩,(R u49 Z2529 49),Z4136⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4571,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,Z5321,Z985,Z985⟩,⟨Z1723,Z6852,Z1723,Z1723⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z282,Z4804,Z282,Z282⟩,⟨(R Z1144 u88 88),Z5546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3455⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨Z1352,Z6030,Z1352,Z1352⟩,⟨(R u109 Z2317 109),Z7721,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3874⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5104,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6406,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2578 49),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z5151,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6582,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z164,Z4736,Z164,Z164⟩,⟨(R u24 Z1006 24),(R Z5398 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,(R Z7030 u64 64),Z1818,Z1818⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z305,Z4839,Z305,Z305⟩,⟨Z1200,(R Z5633 u106 106),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3564⟩,⟨⟨Z519,Z4979,Z519,Z519⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨(R u45 Z2386 45),(R Z7842 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z4010⟩⟩,⟨⟨⟨Z35,Z4378,Z35,Z35⟩,⟨Z906,Z5216,Z906,Z906⟩,⟨(R u93 Z1581 93),Z6739,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2779⟩,⟨⟨Z185,Z4758,Z185,Z185⟩,⟨(R Z1040 u88 88),Z5449,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,(R Z7144 u64 64),Z1854,Z1854⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u103 Z342 103),(R Z4883 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1218 24),(R Z5732 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7484 u16 16) u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3635⟩,⟨⟨Z551,(R Z5022 u106 106),Z551,Z551⟩,⟨(R u60 Z1420 60),Z6222,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2513 113),(R Z4094 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,(R Z5270 u106 106),Z957,Z957⟩,⟨(R (R Z1656 u80 80) u88 88),Z6797,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2921 113)⟩,⟨⟨Z256,Z4786,Z256,Z256⟩,⟨(R u24 Z1107 24),(R Z5514 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1948 u40 40),(R (R Z7304 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3359⟩,⟨⟨(R u1 Z408 1),Z4923,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z5970 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7583,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3758⟩,⟨⟨(R u44 Z580 44),Z5079,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1447,(R (R Z6337 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2549 113),Z4148⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4596 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z990 24),Z5334,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1754,Z6871,Z1754,Z1754⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z286,Z4813,Z286,Z286⟩,⟨Z1148,(R Z5566 u106 106),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7419 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3462⟩,⟨⟨Z483,Z4953,Z483,Z483⟩,⟨Z1356,Z6046,Z1356,Z1356⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7730,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3878⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5109,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z6430,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2589 49),(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z5173 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1529 93),(R Z6598 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z172,Z4740,Z172,Z172⟩,⟨Z1018,Z5422,Z1018,Z1018⟩,⟨(R u44 Z1826 44),(R Z7067 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R Z323 u39 39),Z4844,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5663,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2152 44),(R (R Z7458 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3575⟩,⟨⟨Z529,Z4985,Z529,Z529⟩,⟨Z1407,Z6154,Z1407,Z1407⟩,⟨(R u104 Z2475 104),(R Z7851 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4400,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z5229,Z921,Z921⟩,⟨(R u93 Z1591 93),Z6774,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z189,Z4763,Z189,Z189⟩,⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1863 104),(R (R Z7173 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3320⟩,⟨⟨(R u103 Z346 103),Z4905,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1222 24),Z5755,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z2241 u111 111),Z7495,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3644⟩,⟨⟨Z559,(R Z5037 u106 106),Z559,Z559⟩,⟨(R u60 Z1426 60),Z6258,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2517 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4526 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z5280,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6809,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2939 113)⟩,⟨⟨Z265,(R Z4792 u106 106),Z265,Z265⟩,⟨Z1120,(R Z5525 u106 106),Z1120,Z1120⟩,⟨(R u104 Z1962 104),(R (R Z7398 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3382⟩,⟨⟨(R u65 Z446 65),Z4928,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z5990,Z1333,Z1333⟩,⟨(R u44 Z2264 44),Z7623,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3823⟩,⟨⟨Z594,Z5091,Z594,Z594⟩,⟨Z1456,Z6358,Z1456,Z1456⟩,(R u113 Z2553 113),(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4604,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z994 24),Z5347,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1762 u106 106),(R Z6880 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u127 Z3037 127)⟩,⟨⟨Z290,Z4817,Z290,Z290⟩,⟨Z1160,Z5592,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z7435 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3489⟩,⟨⟨Z496,Z4957,Z496,Z496⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7760,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3978⟩,⟨⟨(R Z694 u16 16),Z5121,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z6494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2603 113),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4343 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z6666,Z1553,Z1553⟩,(R u113 Z2720 113)⟩,⟨⟨Z176,Z4745,Z176,Z176⟩,⟨Z1025,Z5433,Z1025,Z1025⟩,⟨(R u44 Z1833 44),(R (R Z7076 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u127 Z3244 127)⟩,⟨⟨Z331,Z4853,Z331,Z331⟩,⟨(R u24 Z1209 24),Z5693,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u44 Z2197 44),(R (R Z7476 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3613⟩,⟨⟨Z542,Z4996,Z542,Z542⟩,⟨Z1411,(R (R Z6174 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2498 49),Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z5241,Z927,Z927⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6783 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u103 Z2829 103)⟩,⟨⟨Z193,Z4772,Z193,Z193⟩,⟨(R u93 Z1083 93),Z5467,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z7197 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3328⟩,⟨⟨(R u24 Z356 24),Z4909,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1286 93),Z5774,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7516,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3675⟩,⟨⟨Z563,Z5063,Z563,Z563⟩,⟨(R u60 Z1431 60),(R (R Z6298 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2522,Z4128⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4555,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z972,Z5313,Z972,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z275,Z4800,Z275,Z275⟩,⟨Z1139,(R Z5535 u106 106),Z1139,Z1139⟩,⟨(R u104 Z1966 104),(R (R Z7406 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3418⟩,⟨⟨Z459,Z4937,Z459,Z459⟩,⟨Z1345,Z6014,Z1345,Z1345⟩,⟨(R u45 Z2303 45),(R Z7696 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3861⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5096,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1464 u124 124),Z6382,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2557 113),Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4654 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,Z5364,Z998,Z998⟩,⟨(R Z1788 u39 39),(R (R Z6935 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u127 Z3044 127)⟩,⟨⟨Z294,Z4826,Z294,Z294⟩,⟨Z1190,(R Z5601 u106 106),Z1190,Z1190⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z7441 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3498⟩,⟨⟨Z506,Z4966,Z506,Z506⟩,⟨Z1382,Z6090,Z1382,Z1382⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7782,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3988⟩,⟨⟨(R Z719 u80 80),Z5132,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z6522,Z1500,Z1500⟩,(R u113 Z2615 113),Z4265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4288 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z745 u16 16),Z5142,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z6558,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z159,Z4733,Z159,Z159⟩,⟨Z1003,Z5377,Z1003,Z1003⟩,⟨(R u103 Z1808 103),(R (R Z6943 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z299,Z4832,Z299,Z299⟩,⟨(R Z1197 u88 88),(R Z5618 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z2074 104),(R (R Z7448 u16 16) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3531⟩,⟨⟨(R Z511 u106 106),(R Z4972 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨(R u109 Z2364 109),(R Z7836 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5212,Z883,Z883⟩,⟨(R u29 Z1565 29),Z6694,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u56 Z2750 56)⟩,⟨⟨Z182,Z4754,Z182,Z182⟩,⟨(R Z1036 u88 88),Z5444,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,(R Z7094 u64 64),Z1848,Z1848⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z336 103),(R Z4869 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1215 24),(R Z5718 u106 106),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2230,(R (R Z7481 u16 16) u80 80),Z2230,Z2230⟩,Z3620⟩,⟨⟨Z547,Z5007,Z547,Z547⟩,⟨(R u60 Z1417 60),Z6210,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2510 113),Z4070⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z5258,Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6790 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R u65 Z232 65),Z4779,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1099 24),(R Z5489 u106 106),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1945 u40 40),(R (R Z7297 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3352⟩,⟨⟨(R u104 Z386 104),Z4916,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u44 Z2255 44),(R Z7560 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3735⟩,⟨⟨(R u44 Z574 44),Z5075,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1442,(R (R Z6329 u16 16) u80 80),Z1442,Z1442⟩,(R u49 Z2530 49),Z4138⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z986,Z5322,Z986,Z986⟩,⟨Z1725,Z6854,Z1725,Z1725⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z283,(R Z4806 u106 106),Z283,Z283⟩,⟨(R Z1145 u88 88),(R Z5552 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7412 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3456⟩,⟨⟨Z475,Z4943,Z475,Z475⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z7724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3875⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5105,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z6410,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2579 49),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z5152,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6586,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z165,Z4737,Z165,Z165⟩,⟨(R u24 Z1007 24),Z5403,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1820 44),(R Z7033 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z308,Z4840,Z308,Z308⟩,⟨(R u24 Z1202 24),Z5638,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2133 u106 106),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3566⟩,⟨⟨Z522,Z4980,Z522,Z522⟩,⟨Z1402,Z6134,Z1402,Z1402⟩,⟨(R u45 Z2395 45),(R Z7845 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z5217,Z907,Z907⟩,⟨(R u93 Z1582 93),(R Z6747 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z186,Z4759,Z186,Z186⟩,⟨(R Z1041 u88 88),Z5454,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1856 104),(R Z7166 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3317⟩,⟨⟨Z343,(R Z4884 u106 106),Z343,Z343⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5733 u106 106),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7486 u16 16) u80 80),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3639⟩,⟨⟨Z555,Z5023,Z555,Z555⟩,⟨(R u60 Z1422 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2514 113),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5272,Z958,Z958⟩,⟨(R (R Z1657 u80 80) u88 88),Z6801,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2927 113)⟩,⟨⟨Z261,Z4787,Z261,Z261⟩,⟨(R u24 Z1108 24),Z5515,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,(R (R Z7305 u16 16) u80 80),Z1949,Z1949⟩,Z3373⟩,⟨⟨(R u65 Z434 65),Z4924,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5974,Z1327,Z1327⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7587 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3759⟩,⟨⟨(R u44 Z581 44),Z5082,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1450,(R (R Z6338 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2550 113),Z4151⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4600,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5335,Z991,Z991⟩,⟨(R Z1759 u106 106),(R Z6873 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2999⟩,⟨⟨Z287,Z4814,Z287,Z287⟩,⟨(R u24 Z1154 24),(R Z5567 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2016 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3463⟩,⟨⟨Z486,Z4954,Z486,Z486⟩,⟨Z1357,Z6050,Z1357,Z1357⟩,⟨Z2329,(R Z7731 u64 64),Z2329,Z2329⟩,Z3879⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5110,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z6434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2590 49),(R Z4228 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5178,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z6654,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z173,Z4741,Z173,Z173⟩,⟨Z1019,(R Z5424 u106 106),Z1019,Z1019⟩,⟨(R u44 Z1827 44),(R (R Z7069 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z328,Z4849,Z328,Z328⟩,⟨(R u24 Z1206 24),Z5667,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2156,(R (R Z7459 u16 16) u80 80),Z2156,Z2156⟩,Z3589⟩,⟨⟨Z531,Z4986,Z531,Z531⟩,⟨Z1408,Z6158,Z1408,Z1408⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z7852 u64 64),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4402,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z5230,Z922,Z922⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R Z2785 u126 126)⟩,⟨⟨Z190,Z4768,Z190,Z190⟩,⟨(R u93 Z1076 93),Z5459,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),(R (R Z7191 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3323⟩,⟨⟨Z347,Z4906,Z347,Z347⟩,⟨Z1254,Z5756,Z1254,Z1254⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7496,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3645⟩,⟨⟨Z560,Z5042,Z560,Z560⟩,⟨(R u60 Z1428 60),Z6270,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2518 113),Z4122⟩⟩,⟨⟨⟨Z87,(R Z4527 u106 106),Z87,Z87⟩,⟨Z968,(R Z5292 u106 106),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6813,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2942 u125 125)⟩,⟨⟨Z267,Z4793,Z267,Z267⟩,⟨Z1127,Z5526,Z1127,Z1127⟩,⟨(R u104 Z1963 104),(R (R Z7400 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3384⟩,⟨⟨(R u65 Z447 65),(R Z4930 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5994,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z7626 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3830⟩,⟨⟨Z599,Z5092,Z599,Z599⟩,⟨(R Z1461 u124 124),Z6362,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2554 113),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4650 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z995 24),(R Z5356 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u106 106),(R (R Z6886 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z3038 127)⟩,⟨⟨Z291,(R Z4819 u106 106),Z291,Z291⟩,⟨Z1167,Z5593,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z7438 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3491⟩,⟨⟨Z497,(R Z4959 u106 106),Z497,Z497⟩,⟨Z1368,Z6078,Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R Z7762 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3980⟩,⟨⟨(R Z695 u16 16),Z5122,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z6498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2604 113),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4344 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5202,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z6674,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2731 u125 125)⟩,⟨⟨Z177,Z4746,Z177,Z177⟩,⟨Z1029,Z5434,Z1029,Z1029⟩,⟨Z1834,(R (R Z7077 u16 16) u80 80),Z1834,Z1834⟩,(R u127 Z3246 127)⟩,⟨⟨Z332,Z4854,Z332,Z332⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5708,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2198 44),(R (R Z7477 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3614⟩,⟨⟨Z543,Z4997,Z543,Z543⟩,⟨Z1412,Z6182,Z1412,Z1412⟩,(R u113 Z2506 113),Z4060⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z5242,Z930,Z930⟩,⟨Z1606,(R (R Z6784 u16 16) u80 80),Z1606,Z1606⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z194,Z4774,Z194,Z194⟩,⟨Z1091,Z5468,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3337⟩,⟨⟨(R u24 Z359 24),Z4910,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1287 93),(R Z5796 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2251 44),Z7517,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3677⟩,⟨⟨Z565,(R Z5066 u106 106),Z565,Z565⟩,⟨(R u60 Z1432 60),(R (R Z6306 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2525 49),Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4564 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z5314,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6843,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z2962 60)⟩,⟨⟨Z276,Z4801,Z276,Z276⟩,⟨Z1140,Z5536,Z1140,Z1140⟩,⟨Z1969,(R (R Z7407 u16 16) u80 80),Z1969,Z1969⟩,Z3451⟩,⟨⟨Z460,Z4938,Z460,Z460⟩,⟨Z1347,Z6018,Z1347,Z1347⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7704 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3866⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5097,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z6386,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2558 113),Z4190⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4655 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5367,Z999,Z999⟩,⟨Z1789,(R (R Z6936 u16 16) u80 80),Z1789,Z1789⟩,(R Z3049 u124 124)⟩,⟨⟨Z295,Z4827,Z295,Z295⟩,⟨Z1192,Z5603,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z7442 u16 16) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,Z3500⟩,⟨⟨(R Z507 u106 106),Z4967,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,Z6094,Z1383,Z1383⟩,⟨(R u45 Z2338 45),(R Z7790 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3990⟩,⟨⟨(R Z720 u80 80),Z5133,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z6534,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2616 113),Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4296,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z5143,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6562,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2664⟩,⟨⟨Z162,Z4734,Z162,Z162⟩,⟨Z1004,Z5385,Z1004,Z1004⟩,⟨(R u103 Z1809 103),(R (R Z6944 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z300,Z4833,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5620,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z7449 u16 16) u80 80),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3547⟩,⟨⟨Z512,Z4973,Z512,Z512⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨(R (R Z2381 u106 106) u126 126),Z7840,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z5213,Z894,Z894⟩,⟨(R u29 Z1567 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u62 Z2754 62)⟩,⟨⟨Z183,Z4755,Z183,Z183⟩,⟨(R Z1037 u88 88),Z5445,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1850 104),(R Z7106 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z340,Z4870,Z340,Z340⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5719,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2231,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2231,Z2231⟩,Z3632⟩,⟨⟨Z548,(R Z5014 u106 106),Z548,Z548⟩,⟨Z1418,Z6214,Z1418,Z1418⟩,(R u113 Z2511 113),Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5261 u106 106),Z936,Z936⟩,⟨(R Z1654 u88 88),(R (R Z6791 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z244,Z4784,Z244,Z244⟩,⟨Z1101,Z5494,Z1101,Z1101⟩,⟨(R Z1946 u40 40),(R (R Z7298 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3353⟩,⟨⟨(R u104 Z392 104),Z4921,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1321,Z5958,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7563 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3739⟩,⟨⟨(R u44 Z575 44),Z5076,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1444,(R (R Z6330 u16 16) u80 80),Z1444,Z1444⟩,(R u49 Z2531 49),Z4142⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4594 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,Z5330,Z988,Z988⟩,⟨Z1735,(R Z6855 u64 64),Z1735,Z1735⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z284,Z4807,Z284,Z284⟩,⟨Z1146,Z5553,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7417 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3458⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨Z1354,Z6038,Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z7726 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3876⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5106,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z6414,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2587 49),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z5160,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z6590,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2677 u120 120)⟩,⟨⟨Z166,Z4738,Z166,Z166⟩,⟨(R u24 Z1008 24),Z5420,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,(R (R Z7038 u16 16) u80 80),Z1821,Z1821⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z321,(R Z4842 u106 106),Z321,Z321⟩,⟨(R u24 Z1203 24),Z5653,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2150 44),(R (R Z7455 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3572⟩,⟨⟨Z524,Z4981,Z524,Z524⟩,⟨Z1404,Z6146,Z1404,Z1404⟩,⟨Z2435,(R Z7847 u64 64),Z2435,Z2435⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5225,Z908,Z908⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6749 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z187,(R Z4761 u106 106),Z187,Z187⟩,⟨Z1042,Z5455,Z1042,Z1042⟩,⟨(R u104 Z1857 104),(R Z7169 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3318⟩,⟨⟨(R u103 Z344 103),Z4889,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5738,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3641⟩,⟨⟨Z556,Z5024,Z556,Z556⟩,⟨(R u60 Z1423 60),Z6238,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2515 113),(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4515,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,(R Z5278 u106 106),Z959,Z959⟩,⟨(R (R Z1658 u80 80) u88 88),Z6803,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2933 113)⟩,⟨⟨Z262,Z4789,Z262,Z262⟩,⟨(R u24 Z1111 24),Z5516,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1950 u40 40),(R Z7369 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3375⟩,⟨⟨(R u65 Z440 65),Z4925,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5978,Z1329,Z1329⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7618,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3763⟩,⟨⟨(R u44 Z585 44),Z5083,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1451,(R (R Z6342 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2551 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4602,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z5345 u106 106),Z992,Z992⟩,⟨(R Z1760 u106 106),Z6875,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u60 Z3008 60)⟩,⟨⟨Z288,Z4815,Z288,Z288⟩,⟨(R u24 Z1155 24),Z5572,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2022 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3467⟩,⟨⟨Z488,Z4955,Z488,Z488⟩,⟨Z1358,Z6058,Z1358,Z1358⟩,⟨(R u45 Z2330 45),Z7736,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3881⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u93 Z1490 93),Z6438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2591 49),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z6658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2708 113)⟩,⟨⟨Z174,Z4742,Z174,Z174⟩,⟨Z1023,Z5425,Z1023,Z1023⟩,⟨Z1828,(R (R Z7071 u16 16) u80 80),Z1828,Z1828⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z329,Z4850,Z329,Z329⟩,⟨(R u24 Z1207 24),Z5675,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2161,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2161,Z2161⟩,Z3591⟩,⟨⟨Z539,Z4991,Z539,Z539⟩,⟨Z1409,Z6162,Z1409,Z1409⟩,(R u49 Z2490 49),Z4032⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4404,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z5237,Z923,Z923⟩,⟨(R u93 Z1593 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z191,Z4769,Z191,Z191⟩,⟨(R u93 Z1077 93),Z5464,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R (R Z7192 u16 16) u80 80),Z1871,Z1871⟩,Z3325⟩,⟨⟨Z353,Z4907,Z353,Z353⟩,⟨(R u29 Z1255 29),(R Z5768 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2246 44),Z7498,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3649⟩,⟨⟨Z561,Z5057,Z561,Z561⟩,⟨(R u60 Z1429 60),Z6282,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2519 113),Z4124⟩⟩,⟨⟨⟨Z88,Z4535,Z88,Z88⟩,⟨Z969,(R Z5293 u106 106),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6815,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2946⟩,⟨⟨Z268,Z4794,Z268,Z268⟩,⟨Z1128,Z5527,Z1128,Z1128⟩,⟨(R u104 Z1964 104),(R (R Z7401 u16 16) u80 80),(R u104 Z1964 104),(R u104 Z1964 104)⟩,Z3385⟩,⟨⟨(R u65 Z452 65),Z4931,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,Z6006,Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R Z7629 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3854⟩,⟨⟨Z605,Z5093,Z605,Z605⟩,⟨(R Z1462 u124 124),Z6366,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2555 113),Z4166⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4651 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z996 24),Z5357,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,(R (R Z6902 u16 16) u80 80),Z1765,Z1765⟩,(R u127 Z3042 127)⟩,⟨⟨Z292,Z4820,Z292,Z292⟩,⟨Z1186,Z5598,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z7439 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3495⟩,⟨⟨Z499,Z4960,Z499,Z499⟩,⟨Z1369,Z6082,Z1369,Z1369⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7765 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3984⟩,⟨⟨Z714,Z5128,Z714,Z714⟩,⟨(R u93 Z1496 93),Z6510,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2605 113),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4345,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5203,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z6677,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734⟩,⟨⟨Z178,Z4751,Z178,Z178⟩,⟨Z1030,(R Z5436 u106 106),Z1030,Z1030⟩,⟨(R u44 Z1838 44),(R (R Z7078 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u103 Z333 103),(R Z4861 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5710 u106 106),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u44 Z2199 44),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3615⟩,⟨⟨Z544,Z5003,Z544,Z544⟩,⟨Z1413,Z6190,Z1413,Z1413⟩,(R u113 Z2507 113),Z4062⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4442 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,(R Z5251 u106 106),Z931,Z931⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u127 Z2831 127)⟩,⟨⟨(R u1 Z195 1),Z4775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R Z5474 u106 106),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3339⟩,⟨⟨(R u24 Z365 24),Z4911,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1292 93),(R Z5797 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7521 u64 64),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3710⟩,⟨⟨Z567,Z5067,Z567,Z567⟩,⟨(R u60 Z1433 60),(R (R Z6310 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2526 49),Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,Z5317,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u62 Z2965 62)⟩,⟨⟨Z277,Z4802,Z277,Z277⟩,⟨(R Z1142 u88 88),Z5537,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1970,(R (R Z7408 u16 16) u80 80),Z1970,Z1970⟩,Z3452⟩,⟨⟨Z462,Z4940,Z462,Z462⟩,⟨Z1348,Z6022,Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z7718,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3868⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5102,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z6390,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2574,Z4194⟩⟩,⟨⟨⟨Z139,(R Z4656 u106 106),Z139,Z139⟩,⟨(R u24 Z1000 24),Z5368,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1791 u39 39),(R (R Z6940 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z296,Z4828,Z296,Z296⟩,⟨Z1193,(R Z5610 u106 106),Z1193,Z1193⟩,⟨(R u104 Z2067 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3501⟩,⟨⟨(R Z508 u106 106),Z4968,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1384,Z6102,Z1384,Z1384⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7793 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3992⟩,⟨⟨(R Z721 u80 80),Z5138,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z6546,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2617 113),Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24643 ok24643)
