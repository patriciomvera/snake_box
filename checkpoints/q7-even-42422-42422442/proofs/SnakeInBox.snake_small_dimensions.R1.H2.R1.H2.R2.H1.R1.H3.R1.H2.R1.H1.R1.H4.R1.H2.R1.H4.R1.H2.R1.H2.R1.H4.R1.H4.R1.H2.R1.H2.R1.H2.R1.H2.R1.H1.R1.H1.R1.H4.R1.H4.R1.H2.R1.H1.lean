import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s21440 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963877534184423468) (lf 90119) (lf 90119)) (node (lf 88255274414894044026257412) (lf 7896017206044386557996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 57729259986953) (lf 1957999)) (node (node (lf 92919001391241) (lf 6346391609265000529936) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218149) (lf 107761266884616) (lf 15906218149) (lf 15906218149)) (lf 1071971074081079438) (lf 3260675)) (node (node (lf 44531361898509) (lf 6641602569237720039448) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1769560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973401625) (lf 3547567)) (node (node (lf 100615985488019) (lf 7896026204447548293148) (lf 100615985488019) (lf 100615985488019)) (lf 12685058205) (lf 1925315) (lf 89619861864464))) (node (node (node (lf 872488965) (lf 107214463828020) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 7896017207143898185774) (lf 127005875314855) (lf 127005875314855)) (lf 128106595131529) (lf 16443662547)) (node (node (lf 42334217707533) (lf 7895981161854204739600) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 114359142055956) (lf 131403384938639) (lf 131403384938639)) (lf 14027399313) (lf 3211543)) (node (node (lf 12013723795) (lf 810731502253277208) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 114362363281476) (lf 1515577) (lf 1515577)) (lf 761931) (lf 3391829)) (node (node (lf 10330573028832560988180) (lf 6420241643651337650206) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12819292335) (lf 15906676933) (lf 107212584779800))) (node (node (node (lf 13221666949) (lf 6442975267) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 819754094670823476) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 44535388921925) (lf 7986667575)) (node (node (lf 112711552868493) (lf 900799095143661584) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 135250937036836) (lf 16308936883) (lf 16308936883)) (lf 12544308438262308438036) (lf 3309861)) (node (node (lf 99516071190675) (lf 6715326497336932417564) (lf 99516071190675) (lf 99516071190675)) (lf 4362543145) (lf 761933) (lf 3490145)) (node (node (lf 1279072875734867988) (lf 810734800788160542) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 1728707) (lf 15638257831) (lf 918841536836894748))) (node (node (node (lf 11208417415) (lf 6420151563962208682000) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 963882476215304256) (lf 15772000427) (lf 15772000427)) (lf 130306155323533) (lf 1693418338057388088)) (node (node (lf 9961448981879765196806) (lf 7526974227183351070744) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025317) (lf 118760409858116) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415255) (lf 3391797)) (node (node (lf 47830836387863) (lf 774704904257503260) (lf 47830836387863) (lf 47830836387863)) (lf 417835) (lf 12986944728738600517712) (lf 3416479)) (node (node (lf 999903581552427150) (lf 810740298346299432) (lf 999903581552427150) (lf 999903581552427150)) (lf 12027736550504384708614) (lf 128108541542568) (lf 107212987695134)))) (node (node (node (node (lf 1204357) (lf 107213927219244) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7896026213243641315372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 48933166948361) (lf 16040943791)) (node (node (lf 7379454317793767399558) (lf 711647910256951312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 114358336749576) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 3482023)) (node (node (lf 9731956877) (lf 774702705234247704) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 135256305746036) (lf 135802102669491) (lf 135802102669491)) (lf 729161) (lf 3227975)) (node (node (lf 118209782210711) (lf 963856087936139292) (lf 118209782210711) (lf 118209782210711)) (lf 1548445) (lf 8929278100447367282850) (lf 918841536031588368))) (node (node (node (lf 1409392645) (lf 98962489499700) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 819750796135940142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128107668906121) (lf 958565)) (node (node (lf 42334217805837) (lf 7527055287578597376016) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745435793) (lf 101165002326036) (lf 11745435793) (lf 11745435793)) (lf 712787) (lf 3391773)) (node (node (lf 15944596496403) (lf 819738701508034584) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558569) (lf 118761215164496) (lf 35737953558569) (lf 35737953558569)) (lf 1558297154291384394) (lf 3359063)) (node (node (lf 119307280507017) (lf 7527046288075924013086) (lf 119307280507017) (lf 119307280507017)) (lf 1441187619047702584) (lf 15369543845) (lf 107212585041944))) (node (node (node (lf 1543577607) (lf 918844288233209928) (lf 1543577607) (lf 1543577607)) (node (lf 15637749927) (lf 98962489475124) (lf 15637749927) (lf 15637749927)) (lf 59928820162573) (lf 135805928259766)) (node (node (lf 6346382602072256233604) (lf 7527172381168909221904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 129753513033766) (lf 1482805) (lf 1482805)) (lf 48934106488855) (lf 3309863)) (node (node (lf 99516071190661) (lf 711654509474201628) (lf 99516071190661) (lf 99516071190661)) (lf 101717107974297) (lf 14832738461) (lf 3342691)) (node (node (lf 103364630315148) (lf 900806791725056030) (lf 103364630315148) (lf 103364630315148)) (lf 5167947781) (lf 16577781959) (lf 756694358199435294))) (node (node (node (lf 13745036271623) (lf 7526956208386795044880) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 963880277863219272) (lf 1417261) (lf 1417261)) (lf 8117504253868195217548) (lf 16376365244)) (node (node (lf 9731956871) (lf 6420178589958019465240) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 1605700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061571222) (lf 3424567)) (node (node (lf 84023517546408279848181778) (lf 7379481341585722294300) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 1548459) (lf 1585320401457315920) (lf 3441023)) (node (node (lf 417827) (lf 963862685005905960) (lf 417827) (lf 417827)) (lf 15503909063) (lf 15906726059) (lf 819747502097350696)))) (node (node (node (node (lf 1335431) (lf 107214061174830) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 94564442964012) (lf 1368103) (lf 1368103)) (lf 99135754527527676485877828) (lf 7449976913)) (node (node (lf 13624254603) (lf 6715371526736136437776) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 91268860657676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 53331750395921) (lf 3211529)) (node (node (lf 14026940553) (lf 7527055291976643887128) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 9076626837863919976486) (lf 135802102669479) (lf 135802102669479)) (lf 53332287234073) (lf 3424585)) (node (node (lf 1253401) (lf 7896125283639350624284) (lf 1253401) (lf 1253401)) (lf 4362592287) (lf 7047258149) (lf 89619862126608))) (node (node (node (lf 4630814725) (lf 963877534855512118) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 95663954591790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262138234951729288) (lf 134706416615604)) (node (node (lf 112709673787531) (lf 810727102059282448) (lf 112709673787531) (lf 112709673787531)) (node (lf 11678351504) (lf 134150485868566) (lf 11678351504) (lf 11678351504)) (lf 14430134419) (lf 3522845)) (node (node (lf 29139004497941) (lf 7527172385566955733016) (lf 29139004497941) (lf 29139004497941)) (lf 3825655833) (lf 1827027) (lf 3391835)) (node (node (lf 828746454143238280) (lf 6715398556030482104350) (lf 828746454143238280) (lf 828746454143238280)) (lf 175926223011896) (lf 7449927751) (lf 774708756574732316))) (node (node (node (lf 2617368583) (lf 963882483530252364) (lf 2617368583) (lf 2617368583)) (node (lf 15637881001) (lf 900819985864589366) (lf 15637881001) (lf 15637881001)) (lf 100344827885064449117683724) (lf 7986913385)) (node (node (lf 1171471) (lf 963849491537641488) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 107764488110136) (lf 64325255864357) (lf 64325255864357)) (lf 103366625961301253300994070) (lf 3391789)) (node (node (lf 810733705035423890) (lf 756690505747988508) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717040857240) (lf 794719) (lf 3408241)) (node (node (lf 990895282651824268) (lf 900806793335734302) (lf 990895282651824268) (lf 990895282651824268)) (lf 8412634141899923931268) (lf 860263) (lf 878301993499017246))) (node (node (node (lf 79790579942186610048679940) (lf 6346382602065745772560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068316684945203691532) (lf 127552476479496) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 16040845521) (lf 210014640652350)) (node (node (lf 96217938911371) (lf 7379409281792660979736) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 134153707094086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1777753) (lf 3522875)) (node (node (lf 100615582834835) (lf 6715425576528734748700) (lf 100615582834835) (lf 100615582834835)) (lf 104466222563498) (lf 1925349) (lf 734172510832263184)) (node (node (lf 1466531) (lf 963862685677174824) (lf 1466531) (lf 1466531)) (lf 44535120453701) (lf 7315693645) (lf 92369916264488)))) (node (node (node (node (lf 1597579) (lf 95668451147822) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6715425586424339398702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128106595147973) (lf 202317522370640)) (node (node (lf 24740957888523) (lf 6641602564839673528336) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452267) (lf 118756651761676) (lf 16040452267) (lf 16040452267)) (lf 5436416017) (lf 3244303)) (node (node (lf 3422740499) (lf 810731500105793560) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 135252279214136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564376728) (lf 3440973)) (node (node (lf 31337759301641) (lf 6420223629252828135454) (lf 31337759301641) (lf 31337759301641)) (lf 516151) (lf 16443580645) (lf 878294296514854936))) (node (node (node (lf 10000375941) (lf 112161125400640) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 963865984212058158) (lf 57727112241161) (lf 57727112241161)) (lf 1679563) (lf 974935)) (node (node (lf 95117487743109) (lf 810727104206766096) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 118757322850326) (lf 3691421747) (lf 3691421747)) (lf 12544308438262711205956) (lf 3490079)) (node (node (lf 1946329093) (lf 963853889584152600) (lf 1946329093) (lf 1946329093)) (lf 31339638497305) (lf 1810525) (lf 3375457)) (node (node (lf 972878684850651272) (lf 783713203023888414) (lf 972878684850651272) (lf 972878684850651272)) (lf 680003) (lf 6912794663) (lf 89620667170844))) (node (node (node (lf 4765048839) (lf 117660831187030) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 900819987475267638) (lf 3154485291) (lf 3154485291)) (lf 114912724082829) (lf 7852466233)) (node (node (lf 25840603750411) (lf 6641530511643681980440) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 129754720993336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441748119) (lf 3359023)) (node (node (lf 1237015) (lf 774704902110019612) (lf 1237015) (lf 1237015)) (lf 499763) (lf 778271) (lf 3424633)) (node (node (lf 104464276177038) (lf 774711501327269928) (lf 104464276177038) (lf 104464276177038)) (lf 12027736550504451858498) (lf 7047028777) (lf 918823944785068062))) (node (node (node (lf 110511187370119) (lf 7379400270195359711248) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856010252) (lf 101164197019656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 16040648847) (lf 3162371)) (node (node (lf 10671480967) (lf 6641584554839210524696) (lf 10671480967) (lf 10671480967)) (node (lf 30239992635415) (lf 127557308317776) (lf 30239992635415) (lf 30239992635415)) (lf 53332287348809) (lf 3440961)) (node (node (lf 118208171548823) (lf 7896017197248293535772) (lf 118208171548823) (lf 118208171548823)) (lf 4094074925) (lf 1990887) (lf 774708755769425936)) (node (node (lf 88253503491431971867082756) (lf 783720899605282860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 57729796874311) (lf 15906676941) (lf 94568939257900))))) (node (node (node (node (node (lf 155655) (lf 94564442800163) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 810742497369554988) (lf 99517413531813) (lf 99517413531813)) (lf 57729796874309) (lf 909419)) (node (node (lf 110511187435657) (lf 6420178585559972954128) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992653) (lf 7969885227341442498568) (lf 12684992653) (lf 12684992653)) (lf 1071978771065159822) (lf 3293443)) (node (node (lf 44531361882121) (lf 774702703086764056) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 1900648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288969) (lf 3195205)) (node (node (lf 118208171532435) (lf 819740900531290140) (lf 118208171532435) (lf 118208171532435)) (lf 1548469) (lf 1925283) (lf 107212047908880))) (node (node (node (lf 1409359877) (lf 900818886352863267) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 810743596881182766) (lf 100617059360903) (lf 100617059360903)) (lf 128107668971721) (lf 16443662515)) (node (node (lf 24740957888517) (lf 774698307187736592) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 118757188632596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 114912724066449) (lf 3277079)) (node (node (lf 14161207443) (lf 819738699360550936) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 8560262135479863541828) (lf 35737953558581) (lf 35737953558581)) (lf 778323) (lf 3424597)) (node (node (lf 10330573028832560971784) (lf 6641602572536254922782) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12819292319) (lf 15906676901) (lf 900827138058944536))) (node (node (node (lf 13221798021) (lf 10939531328) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 900818886352961588) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 59928820162635) (lf 135805995245751)) (node (node (lf 95118293049477) (lf 918813493921579024) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1343524) (lf 12282388627) (lf 12282388627)) (lf 12544308438262711091220) (lf 3162407)) (node (node (lf 99516339626131) (lf 711654507326717980) (lf 99516339626131) (lf 99516339626131)) (lf 4362543129) (lf 761885) (lf 3514795)) (node (node (lf 1279072875734867980) (lf 819741997895434270) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1613893) (lf 16577847527) (lf 89620667432988))) (node (node (node (lf 13355901063) (lf 6641512492847125954576) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 112156629106752) (lf 11745452171) (lf 11745452171)) (lf 121509793800333) (lf 1693417238545760312)) (node (node (lf 87420906365067) (lf 7895909108658213191704) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025301) (lf 127556503011396) (lf 134702591025301) (lf 134702591025301)) (lf 118211661586583) (lf 3424565)) (node (node (lf 47832447000599) (lf 6641611578635998052380) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881738282) (lf 12986944728738600517712) (lf 3359103)) (node (node (lf 303139) (lf 819747495453573160) (lf 303139) (lf 303139)) (lf 14430052551) (lf 1049465172316979368) (lf 774711505823563816)))) (node (node (node (node (lf 1335429) (lf 810743593928343587) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 819749696624312364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729259970569) (lf 16040911023)) (node (node (lf 7379454317793767399556) (lf 7526983229984559317008) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 8560262102494514708488) (lf 61026049810471) (lf 61026049810471)) (lf 53331750395977) (lf 3514795)) (node (node (lf 9731956873) (lf 6641611576436974796824) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 1998964) (lf 105015777091751) (lf 105015777091751)) (lf 5973286937) (lf 3260743)) (node (node (lf 118209782145159) (lf 85768349941788) (lf 118209782145159) (lf 118209782145159)) (lf 1564735) (lf 1876069) (lf 963849490866135056))) (node (node (node (lf 2483134469) (lf 107214464090164) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 900815587818078254) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8560262142083443769540) (lf 958517)) (node (node (lf 81000833945388945089052676) (lf 7895990169053459496976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611218065) (lf 7969930269934786052116) (lf 11611218065) (lf 11611218065)) (lf 942163) (lf 3440925)) (node (node (lf 29139004465171) (lf 918817891968090136) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558553) (lf 127557308317776) (lf 35737953558553) (lf 35737953558553)) (lf 1827037) (lf 3424599)) (node (node (lf 119309428007063) (lf 7895981169550786134046) (lf 119309428007063) (lf 119309428007063)) (lf 1441187619047702584) (lf 1892455) (lf 734173611149213724))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (node (lf 12416524453) (lf 900818887963639860) (lf 12416524453) (lf 12416524453)) (lf 59928551661581) (lf 135805928128694)) (node (node (lf 7526974222789667537028) (lf 900799096754339856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579237) (lf 134151559610406) (lf 31339638579237) (lf 31339638579237)) (lf 65426915254295) (lf 3326247)) (node (node (lf 99516339626117) (lf 6420223628153316507676) (lf 99516339626117) (lf 99516339626117)) (lf 101717107875993) (lf 1810589) (lf 3424615)) (node (node (lf 120956816359564) (lf 918821190502973470) (lf 120956816359564) (lf 120956816359564)) (lf 97926681079912863791333380) (lf 16577781927) (lf 774708756708950046))) (node (node (node (lf 40133852209157) (lf 7895891089861657165840) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741897609229) (lf 963882476886474828) (lf 24741897609229) (lf 24741897609229)) (lf 8707854109071898132620) (lf 15839494332)) (node (node (lf 96217938927759) (lf 6641539518842936737816) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 114362497499206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076770979996205891734) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 7527055294175667142684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564851) (lf 1585320401323098192) (lf 3473791)) (node (node (lf 1351843) (lf 92365419708456) (lf 1351843) (lf 1351843)) (lf 14430036103) (lf 16040943819) (lf 92369916002344)))) (node (node (node (node (lf 1597575) (lf 918829992434565166) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 7527172396562072010796) (lf 30239724216359) (lf 30239724216359)) (lf 99135164195684672269221896) (lf 7449944145)) (node (node (lf 11476787339) (lf 756683906530738192) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 114358605185036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5436448785) (lf 3293449)) (node (node (lf 936828446616682632) (lf 7895990173451506008088) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617327796375) (lf 101166210285606) (lf 100617327796375) (lf 100617327796375)) (lf 6510288921) (lf 3457353)) (node (node (lf 13745439023113) (lf 918820092333621276) (lf 13745439023113) (lf 13745439023113)) (lf 532543) (lf 7852564517) (lf 79171280199696))) (node (node (node (lf 10000343173) (lf 100062001127478) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 900815589428756526) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 2023543)) (node (node (lf 95118293049483) (lf 7379508356586416799760) (lf 95118293049483) (lf 95118293049483)) (node (lf 11678318736) (lf 135249997512726) (lf 11678318736) (lf 11678318736)) (lf 1089988771729391762) (lf 3359007)) (node (node (lf 1946361877) (lf 900803494800850968) (lf 1946361877) (lf 1946361877)) (lf 35737953542185) (lf 1827019) (lf 3440987)) (node (node (lf 972861642219094152) (lf 783713200876404766) (lf 972861642219094152) (lf 972861642219094152)) (lf 565315) (lf 7449927719) (lf 783715955829489692))) (node (node (node (lf 4764852231) (lf 112161125564492) (lf 4764852231) (lf 4764852231)) (node (lf 15637749897) (lf 918834384642506806) (lf 15637749897) (lf 15637749897)) (lf 100344827939109294114947084) (lf 7986815065)) (node (node (lf 25839664226315) (lf 5829873772398985314328) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864341) (lf 108863999754296) (lf 64325255864341) (lf 64325255864341)) (lf 103367511432038939215151126) (lf 3440941)) (node (node (lf 810731505810817156) (lf 6420241642551826022428) (lf 810731505810817156) (lf 810731505810817156)) (lf 101717040758936) (lf 6510338079) (lf 3457393)) (node (node (lf 1302559) (lf 7896125284738862252062) (lf 1302559) (lf 1302559)) (lf 1026930679425286276) (lf 860261) (lf 89620801388574))) (node (node (node (lf 79791760533807327459983364) (lf 6420169578360718196752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532865973856059428) (lf 134149546344456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16040730767) (lf 210014640521278)) (node (node (lf 10671480971) (lf 7526983234382605828120) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 135253218738246) (lf 1499191) (lf 1499191)) (lf 6510288983) (lf 3350935)) (node (node (lf 118207768879251) (lf 810733699129049116) (lf 118207768879251) (lf 118207768879251)) (lf 4362575925) (lf 1876163) (lf 878287698908119056)) (node (node (lf 1351717) (lf 6641611587432091074604) (lf 1351717) (lf 1351717)) (lf 48933166964805) (lf 7315497005) (lf 107213658783784)))) (node (node (node (node (lf 1597587) (lf 107214061436974) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 810743594733699118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119311039013061) (lf 202317522337872)) (node (node (lf 42333143932939) (lf 774698305040252944) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819226791) (lf 1163278) (lf 12819226791) (lf 12819226791)) (lf 6510223377) (lf 3408145)) (node (node (lf 10134659219) (lf 7379508360984463310872) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 7969885260326791331908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564262040) (lf 3457357)) (node (node (lf 48932092846103) (lf 6715371534432717832222) (lf 48932092846103) (lf 48932092846103)) (lf 4228243487) (lf 15638241477) (lf 783709901133471768))) (node (node (node (lf 11074117765) (lf 112163272884288) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 819754092523339828) (lf 57727112224777) (lf 57727112224777)) (lf 13758980235) (lf 974903)) (node (node (lf 112709673787525) (lf 819734301314039824) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 91270471270436) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 12544200349672228290580) (lf 3522847)) (node (node (lf 3557007381) (lf 6346391615862070296604) (lf 3557007381) (lf 3557007381)) (lf 3825639465) (lf 794717) (lf 3408225)) (node (node (lf 1286173) (lf 810734798640676894) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 108203214782563847118569510) (lf 107212853215260))) (node (node (node (lf 10134560903) (lf 5756068777307456864272) (lf 10134560903) (lf 10134560903)) (node (lf 3020251147) (lf 918834385984782390) (lf 3020251147) (lf 3020251147)) (lf 112713566560397) (lf 1693418338862825560)) (node (node (lf 25840603750407) (lf 6715317487938654404632) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 1507384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 122610110881991) (lf 3457327)) (node (node (lf 17044108140563) (lf 7379472334386467536924) (lf 17044108140563) (lf 17044108140563)) (lf 499755) (lf 1827031) (lf 3449251)) (node (node (lf 122056462221454) (lf 7895990182247599030312) (lf 122056462221454) (lf 122056462221454)) (lf 12027664485213765386246) (lf 7047028777) (lf 918841536971112478))) (node (node (node (lf 84122371432581) (lf 7526974222785304559632) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234445) (lf 7305793433487435923464) (lf 11611234445) (lf 11611234445)) (lf 16040845455) (lf 3195139)) (node (node (lf 11745222791) (lf 756688304577249304) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 1704016) (lf 65424633258023) (lf 65424633258023)) (lf 6510288983) (lf 3473729)) (node (node (lf 100615582834823) (lf 810733701276532764) (lf 100615582834823) (lf 100615582834823)) (lf 4094074909) (lf 1892547) (lf 783715955024183312)) (node (node (lf 88255274414894044227608610) (lf 810742495222071340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 44535120453641) (lf 15906676909) (lf 107213926957100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939520044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 819749694476828716) (lf 99517145063557) (lf 99517145063557)) (lf 44535120437257) (lf 7449927727)) (node (node (lf 110512261177481) (lf 6641539514444890226704) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 8560181037701221892104) (lf 15906218125) (lf 15906218125)) (lf 1071978771065127054) (lf 3326211)) (node (node (lf 1225023080250851340) (lf 7527046284777389129752) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957927) (lf 1933420) (lf 101717107957927) (lf 101717107957927)) (lf 794713) (lf 3162439)) (node (node (lf 100615985488007) (lf 900805692213428252) (lf 100615985488007) (lf 100615985488007)) (lf 12684992669) (lf 1990851) (lf 900827137522073616))) (node (node (node (lf 2483101701) (lf 963869282075574307) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 819750793988456494) (lf 127005875364007) (lf 127005875364007)) (lf 119311039013001) (lf 1108019665060905138)) (node (node (lf 42333143932933) (lf 6641611572038928285712) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745468585) (lf 1212436) (lf 11745468585) (lf 11745468585)) (lf 114912656949392) (lf 3424537)) (node (node (lf 945853788350218387) (lf 7527091320773662916632) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772813337) (lf 127556503011396) (lf 31339772813337) (lf 31339772813337)) (lf 778315) (lf 3490133)) (node (node (lf 84122774184073) (lf 6715389548831227346974) (lf 84122774184073) (lf 84122774184073)) (lf 12819226783) (lf 16443547845) (lf 963877532842246168))) (node (node (node (lf 7231862348606289805445) (lf 6442999872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 918833285130879028) (lf 11342766245) (lf 11342766245)) (lf 59928551710789) (lf 135805189939383)) (node (node (lf 112710479093893) (lf 963849490866372624) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 101166210285606) (lf 16308953267) (lf 16308953267)) (lf 1761367) (lf 3211559)) (node (node (lf 86321931657349) (lf 7526983236581629083676) (lf 86321931657349) (lf 86321931657349)) (lf 3825541145) (lf 6241755165) (lf 3539297)) (node (node (lf 103914386137229) (lf 7527091324072197799966) (lf 103914386137229) (lf 103914386137229)) (lf 5167980613) (lf 16040911047) (lf 85768349966364))) (node (node (node (lf 13356032135) (lf 6715299469142098378768) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 117654187327552) (lf 15772016811) (lf 15772016811)) (lf 130305886822541) (lf 16443613373)) (node (node (lf 9731956875) (lf 702645111196188696) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 134153572876356) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571270) (lf 3359031)) (node (node (lf 30238650327059) (lf 6715398554930970476572) (lf 30238650327059) (lf 30238650327059)) (lf 1564861) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 319523) (lf 819747497601056808) (lf 319523) (lf 319523)) (lf 15503794375) (lf 16040960235) (lf 783718697226534947)))) (node (node (node (node (lf 1597573) (lf 95661806960675) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 918828887084367916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57729796874249) (lf 131407344877742)) (node (node (lf 1006739467) (lf 7895918111459421437968) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 127552476479496) (lf 61026049777679) (lf 61026049777679)) (lf 5436448841) (lf 3547567)) (node (node (lf 9731940489) (lf 6715398552731947221016) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 2015350) (lf 105015777091735) (lf 105015777091735)) (lf 729113) (lf 3293511)) (node (node (lf 7895918115861830975622) (lf 7527172387765978988572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362592311) (lf 7315726437) (lf 963859940119330832))) (node (node (node (lf 2483200005) (lf 100066497396790) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 918829986595995694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7969930299079227113608) (lf 16443662517)) (node (node (lf 86321394720907) (lf 783705506442493968) (lf 86321394720907) (lf 86321394720907)) (node (lf 95669055717520) (lf 118757188632596) (lf 95669055717520) (lf 95669055717520)) (lf 679955) (lf 3473693)) (node (node (lf 1946329107) (lf 963853888912883736) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 130856380121176) (lf 4362543159) (lf 4362543159)) (lf 1810643) (lf 3490135)) (node (node (lf 119307280490633) (lf 774706003769131038) (lf 119307280490633) (lf 119307280490633)) (lf 175926223028284) (lf 7047274567) (lf 878288799225069596))) (node (node (node (lf 4764803079) (lf 109957605818435) (lf 4764803079) (lf 4764803079)) (node (lf 15637749925) (lf 918833286473154612) (lf 15637749925) (lf 15637749925)) (lf 100344827939109294114947140) (lf 1112522164304265398)) (node (node (lf 7527046280383705464964) (lf 7896125277042280857616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 135251071254566) (lf 64324987412517) (lf 64324987412517)) (lf 65426780905495) (lf 3457321)) (node (node (lf 6641530511650192507012) (lf 756690503600504860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973658265) (lf 1826911) (lf 3285391)) (node (node (lf 120958896808084) (lf 963857187447767070) (lf 120958896808084) (lf 120958896808084)) (lf 112713432342661) (lf 15503777959) (lf 878296495940796446))) (node (node (node (lf 22541666230281) (lf 684626314640162832) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 76974940848136) (lf 59926403964965) (lf 59926403964965)) (lf 8707854107422429315212) (lf 134156258083004)) (node (node (lf 10671497359) (lf 6715326495137909162008) (lf 10671497359) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 118760544075846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061472918) (lf 3391803)) (node (node (lf 84023517546408279848181766) (lf 7895990175650529263644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1564843) (lf 106994141370981130044981282) (lf 3506559)) (node (node (lf 1368227) (lf 900812290893873192) (lf 1368227) (lf 1368227)) (lf 8486466154191170060422) (lf 1941613) (lf 107213658521640)))) (node (node (node (node (lf 1204363) (lf 963877534318641198) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 918828888426643500) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877768) (lf 1657385143260479568)) (node (node (lf 909820592747806859) (lf 7895963147455695224848) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745452199) (lf 127552744914956) (lf 11745452199) (lf 11745452199)) (lf 6510223433) (lf 3326217)) (node (node (lf 1204243) (lf 783709904489005080) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9076770962947600744504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 119311441666201) (lf 3375437)) (node (node (lf 31337759301653) (lf 963856088607408156) (lf 31337759301653) (lf 31337759301653)) (lf 4228309039) (lf 6778560549) (lf 107212048171024))) (node (node (node (lf 11074084997) (lf 107214598307894) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 7896125293534955274286) (lf 22542605918217) (lf 22542605918217)) (lf 1663051) (lf 974963)) (node (node (lf 112710479093899) (lf 7527082309176361648144) (lf 112710479093899) (lf 112710479093899)) (node (lf 11544101008) (lf 1228822) (lf 11544101008) (lf 11544101008)) (lf 5570600981) (lf 3408159)) (node (node (lf 3556974613) (lf 7896125281440327368728) (lf 3556974613) (lf 3556974613)) (lf 35737953542169) (lf 1728715) (lf 3490139)) (node (node (lf 972878684850667668) (lf 7527055295275178770462) (lf 972878684850667668) (lf 972878684850667668)) (lf 581699) (lf 7986798663) (lf 819744752848519196))) (node (node (node (lf 2617434119) (lf 112156629106755) (lf 2617434119) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 963870381587300406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 100344827939107644646129676) (lf 7986815033)) (node (node (lf 17043571204103) (lf 6346382606463792283672) (lf 17043571204103) (lf 17043571204103)) (node (lf 64324987297813) (lf 114361557975096) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038939215052822) (lf 3457325)) (node (node (lf 810733704834072708) (lf 6641602571436743295004) (lf 810733704834072708) (lf 810733704834072708)) (lf 101716906541208) (lf 778327) (lf 3482023)) (node (node (lf 1288081174635470870) (lf 918821191845249054) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1026932878448541828) (lf 860233) (lf 107212987432990))) (node (node (node (lf 79791760605864921497911300) (lf 6641530507245635469328) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 135249057988616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13624729743) (lf 210014103650366)) (node (node (lf 11745222795) (lf 7895918115857467949080) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 1622086) (lf 31339772796951) (lf 31339772796951)) (lf 729175) (lf 3375425)) (node (node (lf 87421443301511) (lf 7379508363183486566428) (lf 87421443301511) (lf 87421443301511)) (lf 4362575917) (lf 1876131) (lf 734173610343907344)) (node (node (lf 29140078370853) (lf 6715398563727063498796) (lf 29140078370853) (lf 29140078370853)) (lf 57729259987013) (lf 15906726093) (lf 783720904101576748)))) (node (node (node (node (lf 7158066364012550996100) (lf 98960341893155) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 7379508373079091216430) (lf 100617059377319) (lf 100617059377319)) (lf 128107668906181) (lf 202317388120144)) (node (node (lf 24740957921293) (lf 7379472327789397770256) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 118756785979406) (lf 16040583343) (lf 16040583343)) (lf 14027432137) (lf 3457297)) (node (node (lf 12013707411) (lf 7527082313574408159256) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8560181070686570725444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778333) (lf 3539277)) (node (node (lf 48929945329673) (lf 756691603112132638) (lf 48929945329673) (lf 48929945329673)) (lf 516143) (lf 15638241445) (lf 878300893584719896))) (node (node (node (lf 13221601413) (lf 117653516058659) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 7527091336166825705524) (lf 57728185999369) (lf 57728185999369)) (lf 1663115) (lf 7986798647)) (node (node (lf 95118293082253) (lf 7896026197850478526480) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 101166076067876) (lf 12282405043) (lf 12282405043)) (lf 12544308438262711205908) (lf 3178789)) (node (node (lf 3556941829) (lf 6420178592157042720796) (lf 3556941829) (lf 3556941829)) (lf 3825639449) (lf 6510321741) (lf 3440993)) (node (node (lf 1279055281468375052) (lf 7379508364282998194206) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1630403) (lf 16040927463) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 5829855753602429288464) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 963870382258569270) (lf 11745468587) (lf 11745468587)) (lf 130305886871693) (lf 1693418338862825528)) (node (node (lf 9961448974183116652550) (lf 702645109048705048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 108864805060676) (lf 134702591025331) (lf 134702591025331)) (lf 122610110881943) (lf 3506479)) (node (node (lf 17044108140551) (lf 7527046286976412385308) (lf 17044108140551) (lf 17044108140551)) (lf 516147) (lf 14967038111) (lf 3187075)) (node (node (lf 122058542669974) (lf 783718700582027304) (lf 122058542669974) (lf 122058542669974)) (lf 12027736542807803314182) (lf 128108608430249) (lf 963877533244899358))) (node (node (node (lf 92919001325701) (lf 7895909104260166680592) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218155) (lf 7969876220142187741192) (lf 15906218155) (lf 15906218155)) (lf 1071978771065159878) (lf 3219847)) (node (node (lf 11745353871) (lf 756688306724732952) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258007) (lf 127557845188696) (lf 65424633258007) (lf 65424633258007)) (lf 53332287348761) (lf 3506497)) (node (node (lf 118207768879239) (lf 819740898383806492) (lf 118207768879239) (lf 118207768879239)) (lf 4094009373) (lf 1892515) (lf 819744752043212816)) (node (node (lf 88255274378863047984037892) (lf 7379508371979579588652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 57730333745223) (lf 15906480301) (lf 900827139401121836))))) (node (node (node (node (node (lf 1106053) (lf 94564442988588) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 7527091331768779194412) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745221) (lf 909359)) (node (node (lf 110512261243017) (lf 6715326490739862650896) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 108860778528776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1071978770662473870) (lf 3449251)) (node (node (lf 1225023080250834952) (lf 7895981166252251250712) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107957911) (lf 1949806) (lf 101717107957911) (lf 101717107957911)) (lf 6510288921) (lf 3211591)) (node (node (lf 118208171532423) (lf 918820090991345692) (lf 118208171532423) (lf 118208171532423)) (lf 1548461) (lf 1990819) (lf 918823943845543952))) (node (node (node (lf 4630585349) (lf 98966986031156) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 7896026214343152943150) (lf 127005875298439) (lf 127005875298439)) (lf 128107132035209) (lf 2007157)) (node (node (lf 42334217674757) (lf 783705504295010320) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745468561) (lf 7969822183543728963604) (lf 11745468561) (lf 11745468561)) (lf 1728595) (lf 3375389)) (node (node (lf 1220629) (lf 7896026202248525037592) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 8560262136579375169606) (lf 3825655861) (lf 3825655861)) (lf 680011) (lf 3539285)) (node (node (lf 119307280507029) (lf 774706001621647390) (lf 119307280507029) (lf 119307280507029)) (lf 1441187619047702584) (lf 16443547813) (lf 83569326710808))) (node (node (node (lf 1006706695) (lf 13087014976) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 963869282075672628) (lf 11342766217) (lf 11342766217)) (lf 42336231399437) (lf 135805928259798)) (node (node (lf 112711552966797) (lf 79171280175120) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 114360350015526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 65426915254343) (lf 3260711)) (node (node (lf 99516339658901) (lf 7895918118056491204636) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 1810637) (lf 3309923)) (node (node (lf 121506572181645) (lf 819742000042917918) (lf 121506572181645) (lf 121506572181645)) (lf 6778626117) (lf 16040911015) (lf 107212853477404))) (node (node (node (lf 1122313) (lf 684626312492679184) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 918844281589432392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898132676) (lf 16376496316)) (node (node (lf 87420906365063) (lf 6346391613663047041048) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 135253084520516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8191327264458147414166) (lf 3408183)) (node (node (lf 47832447049751) (lf 783712101364776988) (lf 47832447049751) (lf 47832447049751)) (lf 1548467) (lf 1585320401457348688) (lf 3408255)) (node (node (lf 352291) (lf 918826688061112360) (lf 352291) (lf 352291)) (lf 118210990497927) (lf 15906726091) (lf 783718705078321192)))) (node (node (node (node (lf 1204359) (lf 95668450885678) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 963864884029161516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57730333745161) (lf 7449976937)) (node (node (lf 9597722763) (lf 711647912404434960) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 90169349013516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 6510223437) (lf 3178761)) (node (node (lf 14026940557) (lf 783709902341521432) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 118758262374436) (lf 135802505339063) (lf 135802505339063)) (lf 6510288969) (lf 3342663)) (node (node (lf 7896026202252887867526) (lf 900805693824106524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362592303) (lf 7047258181) (lf 963877532305375248))) (node (node (node (lf 4630683653) (lf 107214598045750) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 963865983540789294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560226109437932765320) (lf 16443547829)) (node (node (lf 95117487743115) (lf 6715425569931664982032) (lf 95117487743115) (lf 95117487743115)) (node (lf 11678351528) (lf 108861718052886) (lf 11678351528) (lf 11678351528)) (lf 16309215443) (lf 3490077)) (node (node (lf 3556941843) (lf 83569326686232) (lf 3556941843) (lf 3556941843)) (node (lf 3825655849) (lf 135254426697816) (lf 3825655849) (lf 3825655849)) (lf 1810635) (lf 3359067)) (node (node (lf 119309428007049) (lf 6641611579735509680158) (lf 119309428007049) (lf 119309428007049)) (lf 175926223028280) (lf 7047274535) (lf 756694358065217564))) (node (node (node (lf 1543626759) (lf 109964249792584) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 963869282746941492) (lf 12416524425) (lf 12416524425)) (lf 100344237589254090412032012) (lf 135805122822326)) (node (node (lf 7527046286980775231620) (lf 918813495263854608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1359910) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038939215151174) (lf 3375405)) (node (node (lf 702645114753925252) (lf 7895963154052764991516) (lf 702645114753925252) (lf 702645114753925252)) (lf 101717040857256) (lf 6510338135) (lf 3375473)) (node (node (lf 120958896808076) (lf 86867861569566) (lf 120958896808076) (lf 120958896808076)) (lf 1026932878649893058) (lf 1908841) (lf 783715955963707422))) (node (node (node (lf 40133852274697) (lf 5829873768000938803216) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 101164197019656) (lf 59926403915789) (lf 59926403915789)) (lf 14027415751) (lf 210014640652382)) (node (node (lf 11745239183) (lf 711652308303462424) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 127556637229126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798001593970114710) (lf 3473723)) (node (node (lf 87421443301523) (lf 783712103512260636) (lf 87421443301523) (lf 87421443301523)) (lf 1466539) (lf 1892581) (lf 3539327)) (node (node (lf 1400995) (lf 918826689403387944) (lf 1400995) (lf 1400995)) (lf 1646665) (lf 7315742797) (lf 918826693899681832)))) (node (node (node (node (lf 1335435) (lf 95663954444323) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 963864884700430380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99135754527527676485861384) (lf 202317522370664)) (node (node (lf 1155085) (lf 756683908678221840) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 1146892) (lf 11745452175) (lf 11745452175)) (lf 53331750363153) (lf 3195149)) (node (node (lf 1543675923) (lf 6715425574329711493144) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 118759604551736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564376776) (lf 3391821)) (node (node (lf 48929945346069) (lf 6346436652957855711262) (lf 48929945346069) (lf 48929945346069)) (lf 4228309023) (lf 15906709733) (lf 878287699444989976))) (node (node (node (lf 13221568645) (lf 109964249595968) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 918829987938271278) (lf 57727112241189) (lf 57727112241189)) (lf 5167996939) (lf 974951)) (node (node (lf 86321394720901) (lf 7896017190651223769104) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 101165136543766) (lf 1466419) (lf 1466419)) (lf 7852302357) (lf 3440927)) (node (node (lf 29139004465157) (lf 918817893310365720) (lf 29139004465157) (lf 29139004465157)) (lf 4362543157) (lf 122060556353738) (lf 3318163)) (node (node (lf 972878684850667656) (lf 7895990176750040891422) (lf 972878684850667656) (lf 972878684850667656)) (lf 614467) (lf 7986798631) (lf 85766202220572))) (node (node (node (lf 4764917767) (lf 117654187327555) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 100062001102902) (lf 1400875) (lf 1400875)) (lf 100344827939109294114897932) (lf 7986683961)) (node (node (lf 25840603766799) (lf 6420169582758764707864) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 127555697705016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311441748167) (lf 3522861)) (node (node (lf 810733705035423876) (lf 6715389547731715719196) (lf 810733705035423876) (lf 810733705035423876)) (lf 516157) (lf 6376054815) (lf 3252619)) (node (node (lf 1288081174635470862) (lf 963857188119035934) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1630279) (lf 860201) (lf 900827138461597726))) (node (node (node (lf 79791760605869319544422404) (lf 702640711002193936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059404) (lf 1114120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14966907023) (lf 1720439936224313406)) (node (node (lf 96217938911367) (lf 711652310450946072) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 118761215164496) (lf 65424767508503) (lf 65424767508503)) (lf 5973401625) (lf 3408193)) (node (node (lf 100615985504407) (lf 7527082315773431414812) (lf 100615985504407) (lf 100615985504407)) (lf 4362575901) (lf 1925351) (lf 878288798419763216)) (node (node (lf 29140078338053) (lf 783720897457799212) (lf 29140078338053) (lf 29140078338053)) (lf 40136939708425) (lf 15906726061) (lf 819749693805658147)))) (node (node (node (node (lf 1089541) (lf 98966985769012) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 7527082325669036064814) (lf 100616656707719) (lf 100616656707719)) (lf 119310502109321) (lf 16577896691)) (node (node (lf 42333143965709) (lf 7527046280379342618640) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 101165002326036) (lf 16040452239) (lf 16040452239)) (lf 14027432081) (lf 3522833)) (node (node (lf 14161191059) (lf 7896017195049270280216) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9002902928456405270596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761939) (lf 3375445)) (node (node (lf 48932092846101) (lf 756691605259616286) (lf 48932092846101) (lf 48932092846101)) (lf 516127) (lf 16443613413) (lf 89620398735384))) (node (node (node (lf 11074183301) (lf 117660831105088) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 7896026217641687826484) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1679437) (lf 7986667575)) (node (node (lf 112710479126669) (lf 819734303461523472) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 134151425392676) (lf 12148170899) (lf 12148170899)) (lf 12544308436063285182484) (lf 3195173)) (node (node (lf 86321931657363) (lf 6641539521041959993372) (lf 86321931657363) (lf 86321931657363)) (lf 35737953443865) (lf 6510321693) (lf 3473761)) (node (node (lf 1279072873654419468) (lf 7896017198347805163550) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1663171) (lf 16577798375) (lf 918823944650850332))) (node (node (node (lf 11208351879) (lf 6198790635077291409424) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 109957605818432) (lf 11611234443) (lf 11611234443)) (lf 130306155323589) (lf 1693418338862694456)) (node (node (lf 9961448981879765196810) (lf 7379400274593406222360) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573461) (lf 114362363281476) (lf 134702322573461) (lf 134702322573461)) (lf 135804250415303) (lf 3195187)) (node (node (lf 30238650343447) (lf 7895981168451274506268) (lf 30238650343447) (lf 30238650343447)) (lf 516139) (lf 1826975) (lf 3219847)) (node (node (lf 122058542669966) (lf 810740296198815784) (lf 122058542669966) (lf 122058542669966)) (lf 98531217821732469624815622) (lf 128108541542600) (lf 86867861594142))) (node (node (node (lf 110511187370117) (lf 702640713149677584) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185293) (lf 8560172030501967134728) (lf 11611185293) (lf 11611185293)) (lf 999913480043151502) (lf 3227907)) (node (node (lf 1187857) (lf 6420241640352802766872) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 135254426697816) (lf 65424633159703) (lf 65424633159703)) (lf 5973401673) (lf 3522881)) (node (node (lf 118209782161559) (lf 7527091322972686172188) (lf 118209782161559) (lf 118209782161559)) (lf 12685058221) (lf 1990891) (lf 79169132453904)) (node (node (lf 88255274414891845003001860) (lf 7527082324569524437036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 48933166964745) (lf 1067481769849749676) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p21440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c0ff41038b6200840818ba497130af418c45cd8b9a08b2382c70500e52dbe15e83a106312dae0b981248ecb167410547618ab61a8a150c147070215240e642178b5e08e410b42318542171c11845318aca1b7c39d40e1857a0b9a06fc5310a6a120a000c0e10002037a33fc6a9166517ae1b481ce8b9317245df43d18a6e17ac30640dd8cfe037201bc0370b360f423afc3a303b11d7615f81248cff1a6433f475b8b422f4221dc43b01291d561d08b6e8e97157c0ed47498b8a0fb23a0c74117591d1e298853508fd1d0e056801c8e831c3c36582168e6f167c5cd473596be2f021d8c37d07611cce2e187328493165c12444cd876a1332398c1e317111cbe2aa8b948e0315245b541fb83c607ea100c1e3040107e60f181f883ff078c0ff421b83ca086a1efc3b507bd085e0f2821687c30ed41f046b18e021ac234fc7010d3d1bb63a186ec8e4b1d0c3a046f38e861c92342c6f30d091a5637986948d071cdc341470d8e6e1c3238dc7550e351c4e3aa87128d9b1d54366469d8eaa1a722ddc75b0b751c463ad87108dc71d6c37146df8ec21b7a340c7610d011c5e3b087168a531d9429446e58eca1b9215dc75f05751a5e3af86968cf31d7433c45bb8e9616ea2b6c7490ad91bbe3a3856c8a531cbc29446ed8e6a14a236fc7310a510d8e37783628d031bb41b142bb8dbe0aea002c681000919fe33f80048cf319e400246838d060012342c68500090a0e1ff8282975b01645d6426783de099a116c1ed045908ae0f6822a841f07ac107420d83d60832104c1eb0411082e0f5820a845307b411443d587760f521f6c3bd07d90b1e0f882c689670f0425943d187760f42049c1ef01252dfe0328b7e96cf151c5b34bd982de00725ebc127036905360a6801501912f56295852f08fd2d6e1d08b5a8d971bcc3654bd3860a0dc25e8c43908d52e3e2a88b8e979f14d42774bcd8ab613a2188c1ed06212f2e39d87218ec21c825e4cb63074d2f063108537024612ca399c4dd0c8d08660f28218812717a404945ad87060dc20cec5ad07b9008e011819d00ed1cae26785290e561d6c39943118b960c42242c117032e05aa23bc4770a6d1206240853309091bae3b286eb06c52efe30f864687b70ed41ed474d80b22f045df86ca87a70eec1e944e58a6a14cc27246a38872120a231c11702d5116e231845b0a6d13b6351874d09d9024e14b827d0126099a141c04d05052f1e3118370973717fc3328b9a845f07b41174bc585c618c25d3c5e50bfd0c46188822e84cb09941b84703974e1c0a5e1c1e50b6e0bfc10c4249849217825e0c1e50b7208625dfc6f30e1e2eb2141c3b50b6a131c1ef427b850609ec1b847538b861d4c26ec57f0c19136626e84d90a6d13b61da870b07b513ae275853109d92d4628d83e30a311d5e1dd8b50899b16d426683de8d2701dc18ec7370d250c6e18d836b06391a663ab869885e31d3435142ed85e20d9c1764bbd8ab60f8c2724bbb8722154c5cc4bb9868a0d0448c4bb7887211fa36ac7550da91b5e38086d6811f023c0644bb581e60072187c30f06120dc20c6c3a10629046e08d818c976715bc2b8860c96932d241494bb18236054a327c08f0199192e32585790c9d2d865b085368de31dbc1b187010de12ebe18187690dd31d6c3744b81874a2e0212fc1ef04be00725d2c04d17492eb62dc83dd876a0f721e7c3bb079d0a7614e860c97570af41b84ba983da171c2c44ba78ebe1a425d2c3b507ba2e8e03a87058e0a1d7434747638ec61d9438f47238eb61c8a2dec5bd0bc12e861c783a88eb31cec2b246878d0e1d621e5c3b307950f661da83d8973f1d7438241fd83c607f230ac49b0c292e7621c8468973709f41b846218c4214da5a9c3a316a52e662908564972f0e5c0af81d4972b18e43374b938ace14861d684578e821d0c37e445188a2148422b4b918a76140c2b0467d89a62de435b41578a8e19aa0a8c6690cd6187c2cf85888117054400481568113022c00380888cf71a4422cc0050cfa19ea048c09108b203325c7c567171b19d45c5cb3d0e711a963ad86a4971316440fe4b87858a0dc25c2c2bd062d2e0e02081528d7f0eec1ea849d07a51aee3af86be85370a6c14a83708d1b1aec2b3868d0e891ace5c186b2846307b41184b838eca1ce25c0c55f01fa077a5bfc1ed0b9a08c25bec75f0e051ca63b2872896f71aa439d46d18ec21b42396c7430e592de6343872a96ef151c2364b378a922cda5bac6e30eb61aaa5b9c54b0712073a5b8c74f0c311d4e2e186488e9f1d8c3b2874e8d131a243a94b6f863e2db61b782a296d703140e74b6983de07c41b84b67870e17f43364b658bae186a5b1c6f70d531d843544b6182460772370c7610dc12d7e1df83c10a6d2d7627a84a909792d6e15e8b5984ba0dfc1b84b57894e14da5aac381028e07325a9c17703b92d462d283d28d871d743614b4f96720eba5a6c76f16970ea437fc68d0dfd2d2633a876b0db71d5436d46d98eca1b625a3c391075a2d160eb8b438dea2d063b286b2967f1db435cc7430d712cf63b2876296770eb459cc7630eca1bd259bc0c7166b0e140e746af871e1a6e1bb83ad013a1bf40e1868b8d161aba1d8c09d0386041435487610d350ebe1d88357075d2cce29f8377038115ae2a9839103a915a62b5851d0ad12cc6195838d075d) (ReplayFast.packedGroup 6 0x3372680c94901ae25ba5dac0f917690a2e1b0828b0601338607b8ce098b7052c62d4cff83e60b9a67ec6d50d5933c61a08cf099f7260c6418a5a99f325bc6418a3699ef25bc109895099eb050c0a5801c99e70d0c196892899e30cb44f24cef96c60eb2676c17718a933ae1a0834311f933a61968ada99cf0d0c48a4ce58a722d7a671c93902ce23da670c0f10039337e0a0801c901324a452e8161138d18961608624900b2014404858899bb15240e84cdb87220e344e3476580761d9266bc38f19ad193e0e781cd0072193a66ccb63075d335e1c68a2899ab035c0eb4cd386e22da4130858899a327bc6418950999f152457d8461039d017602e8228999b0d841484ccb8dee33263548c82998f0e8c1b84cc582ce155c0ea4cc38dfe326a660c33f075d32fe15e8bfa997b0dbc1434cbb850e09741594cb98702073265bc55b09052fbe1ce8bee8cbb0e6432e428387fe0a0a1e9c5a507a530261ce8c088eb710e43ad4bfd870e2ff25f1c37b17c52fee1bf8bfa857707a415d4cab86fa31e2650c55919552f7e1cc8bde8b5f016c2d746c3870a1b0a62ac55f19411d062d287408843152c62a4037884200da65ac3890cda17e42fa8537095e1622274c39f16822cf42ac8cab03aa18cc0ac84e8996714f4247856698f3151463c4cb18a8a0eac5b18c78995f14fc1bd85130aca2dec63b4cad839e31d40664cab873e19ca654c21d03192f7e2aa8bde987b15541c98639187a326a653c375074d0f4e1e7854907a532962a18b20994715645a08b3d03aa0bdc3394c838a8a320a650c3a501fa078264fc5510ac91d6e3ad8468993b153c29f856499370d0c1d7475f83121d7a33ec67d03a90bee59e867105f61baa64cc329075d325e2ab816103a9325607681129927157c07681de99231594647cb8b0ce532361c98bee991705dc1d18314991301046024c878a92073a642c5fd02ad1a3634681d69907027c0e142178096085a3a0c04107a916e624e8bb680b301642dc41fd806216540fe46938d261b022dcc5b90e81216e42d8863026621d242dc13b026a216a640c5a1007a11941ea458f8b1e0f2a2e0c5a1079d09262e0824889b7169c26d4c7f807203225f3c23500e92ea62ac81d68b9b2d0c1d5406580ca17321fdc5590e4e2cfc5cb410387f6040a5d2c55917cd2e8e2d88ba485cb00fc1724283809a2e8c141470d89e61e3a22fc5a108bd0f7e02683de8e0b17945d444cd8e0a133222fc45f079d0f8638683e08e070f2c381807498fb154c62b44638326118a63dc391075531e605481c298ef14fc5f14c7596e600e46214c4f8306061c00e42e585ca313a639c62d0c5e1622638c5510e622e2c2b24c6f80da041a636c3a30aba06240ee45798af215bc3184c6b874605dc0ec4c698aba05e40ed4c678aba05e40ee4c65874606140ec4c638a7e2c82630c53f16422dec2b24c5f8a7e2c8462ecb7b0acd1a7e2b481050d3e1d121e9c5a508ee0f4c62dc0c503a1316629a853309d1315e0eb82798d66159213ac27906b609d25e7cb3d16820e7c61a81d70c0203442434b258ab62f3c2434b2186fa02740e14a8d880a100c5464a8196422a042068b2498ab0e2433444f7895213dc25e46d38a961b4a621c54b1885314e1ba86e298a3127c5ce4c4f8b4e083a626c54b16a9312e31384bc985f0e0461747638aae0e7c25485410c561d8a624c21d0635311e3398be1066e2fda269c63909a5311605f8b7298870e240e64c4187122dcc2308156987f0ea461ecb390ce530ee05f81ca8457172c1154c398962049261bc607186b0e7c2ac8674984b0cec6124c1d8e2e1c842298527183930ce21e8094986307cc04b8270985f051c0e44c2d891e2fb25edc59f17b617fa26ec57909b930ae31d82b90de219ca614c65f17c219ca613c6cf04e51b7635c86dc851f1b6c109828e984b07d4139836105b1308e3038670984313c40dc4c1f8a7614142b045a38b4e168c3364c1d8a0a12f2371c25904ed1b4e1c4866a86bb0dd460b86f707520d7c1ae827705b61b8c3694c178da21b8460b4c1b824e12ea60cc15909a712a427a84d2982f09dc1b082da982b167c5d34c07887a301a609c223031930062aa8c00982318e4607c3930ce5303659e87318aa21cc2605c4a90ec713d431c84bd0ec619ca057c0b9015d30263038674815f02bc00e4c0781ca0252220c441097130162d083d2980718cc0ac831a8e4f1564398465d8c7619cc5f0865c8d631ac43934c018c7219ca5ffc5d70c392ff65b9854b050a19aa5fdc20305d12fe605e8b7297ef18ac32f4bf584260c025f9c0bd03912fc631d85d70cb92fbe3038bed96e219d25f5c6db05212fa627d856897cf0e7c3398b3f03ad1886310863097cb2cf43394be3826207025f0c6870ed12f7e32086728e630e6431d86728e5b1cb43b646c3817a073a348c1590b3b18cc18c42098b3a08222d7c1a5023516b631884c1857a16b21b1c71f098108c602f82308433164401286910d1e1aec361873103fe085c1bc82590b5e012c10b821905720e5414986db06c52f7607f8ba497b715fc3184bc18076082a163c623058d16a601f85a705ca0832021c5a900860f525cdc6f707551d5e01380768ae315fc2b8863089b7092c170820c88df11bc26bc4db09ae14da23bc0410ead106620c83d288eb11d423b4b9585a2)) (q (ReplayFast.packedGroup 6 0x199a0ffc37707561bdc3548d1a81a70dfc12482a5190a0b7412480d3042a0c841a38cd71a4a0f1c0ff896f197a1bd21e3c3771792358a10ac0d305ba0854472834315b5085616e83771ac61aa437b83af075a0e3c67340d38c4e0b74497898b16b2298c518850d0a86354404f86ad0d561a7438d872309ee12f42618527095612b41e383c9078a299442288410926114c08381050bde01a406b80d3139e1a14636870f0ada295c1ed85d10c0a18f410a85ba951f129457d4a6d850a2a5a16ec2dd0cfb0dfc64244278aae19f216ec249054a011c4c58a63013e124c2a18a3105ba049c6a886a70d5a2cf434e810501a2035c4e78c6b06b734e452b42dd808e09241a68a311316298c04f849304060dfc17382bd14ae355c641835b072a34e4303876b0d3a1b6c34481070522186c03382110b9e0952124c0ff1abe346416e85fd05020a141598b5b06a603fc02389eb1316298c2eb8493013e2a3c5498a95094a109c1248a6d046a2a4268cc37f18860b8c6b042dd9abe346416e8b5b06a52d66497813313150b7668c8d5f06fe011c1a48a570cce27ac2eb832106fe0b8c17082dd16b20e946b289ce9ab7150c6ad4d69987a252463689949ac7150c6b14d6782ea1d2a6b2c36b05de189c2ac865c9abf357c6758ada9ac70ddc0e08c83026624da6b0c54b16e60a143364d5f9a32011c4f58b5b14ae0cbc56d45c79702273a123c2470b8e27aa6aec54306ee356e09981c09ab32cf43934c1382f6304a675cceb13d60d144974d578d4e355659e8d39872a34e22e3c32f068a24a2130c5c704c218326a9c559073e0af418b8d431a1b18cc0ac8d0c9aa3027c0df4d4f8a66353605980949a972ed43a54d498c722e926a3c3e50901342e1cf85591a1630d26a2c63914b9350e15e83149a830fec52b4d3f968223f269ec37f0296030c0e44d3b967a2f7a696cbb503b1349e295852f090d34761f18d178ab611f257fc63915fd34262ab839f17be059c6854d03857a08b60bb8c8b0632172c116805f03b134063068b0699f70e6c59f4ce9866224ba65ecb3d1a712cfe3038cd5167e30d2611c55518112b160af830291fb15645cb46af8a922f42349c74709cd16762ea807689af31b449c4247848e0cfc19589e4848f24a419488fc83ff0ebc1d6837703c323941958982808f31340f08047069a063607f82b4808f07841c9818d06b2064416483ad0dee1bec36887171a3a1a74344899312c217cc24980a10c3a0414083845104ea16440238025081608ec0ff418d83c216741ac839301fe151c1d686f516822cf40c68439048e260c15e83a119da34244a44247967a2d045ef89951a0a156c4a48559194632840ea8bcf02b20bfc26b82b5036e091c562418d83c20d641c983ad0dee1aa437a8b3d0b3a0e0c6968693057a0e84175862d0c5e055c2fa837104ae32f44028c01044a285c0bf818c8d2707841ac8393075a1bdc3548ce91a5116761ac8393075a1abc37a86f7057a2d0459e86d90d5216744b7896119aa181c12c894905220844645459d857a349c66a86070d2619c40bb83a30b391abe1ac8393075a1bd436c86af12de25844c1860704b20bea357c393075a1bdc35486f5167a349c3038c090ce21474357863b14152fc63198ca08df30ca44ec4693994a26b21acc37706ea2582110cbb503bd07861c181e106420d341a48c85075e1bd437b86fb0df22cf437286a90d121a1c1108cfb17e218ec3138ca10cce17b41ac8bff12a20ddc668435989262e044ea4221872634941ac863b184633e20f0cd03054a340c1c18c850d2605240a081270726345c15e8bfb15b607842f685f71a020ddc3e387c312de264c6398493044232346458559129134061c983ad1a761bd437b851d167a1aa433a860719f10786642866b0a5614e469d83770f8e1f0c4b789930c0e124c0f08d01160e2bec2398a9a83c305dc1d18bb503c134ee1c983ad0dea1bdc37d8b3d0d521a240e08cf91326181c24986710caa186a68bcce91a49340e68c8b5b1a050d66678837712de0d644c146938d262d6c1c18693057a0b9c1018d188d271a4c1528d0299f7260c1bb8cfa97e3345c1bb8bf112a1345e5f88cd08d2734641c98383190a34943498d169a4b28a44c18a5b06ee320c6928b631741345e1968393075e1bd437b8b3d0d52345c69cc63b18451a4e1c1820305ce0adc04b86930bda17f469c8983013e296a69cc32d075e1bdc3548d3912de0ddc67c4d39875e1bec34486f5072634e41bb89930926181c30c4d398dca2cf4375863b05170a2c3384d3786ee346a68bc39312de18ec1bb8d1686b30e4c1ac4d179a2e070a1acc35906ee254431d8bf499ff08c423e4cbd813a1bd437b86eb0d521b4415b8d2d19fe09c2349c37f197a0b9a0ffc69303fd34d61d783ad065a0dd45054d3386822542698ccef190534be10282e69a3b1aa468e4d2d824e34ae2a181c09a5332945054d27994a27e2692c32d19de33ea691c21d191534860a482e69a3f0e9c653837712c134761bb8c83194a285268dc5430385346607f82b29a2f14743394d1584c60dc2689c3e3090134460be83e709d5343e1e284509a1b3284685cb3f03a934262ac869199421a440ea4d0786820eba682c17918a90986130837099ab156466a42fb85f60a425a5cca316952f660ba8bd89a0733c456d4cdd818e) (q (ReplayFast.packedGroup 6 0xeb437b86a9190a3342393cb390e4d33166628d151491331619b832714ad2e7e1cf8d2e96eb0e4c68d4b4982d20a940474b3f878a104224cc15918a905a60b4849912de33ec4a4474d86e6169a24cc08f070e00cc24c8a2306f628c42d386f70d52321467c4499873a2cfc24c467786ee0eb224cc169006627041bd89cf1aa6169a145c5550ced05a624c803302d20a2c4bd8a23148201a61bb832d00d20e9a145ccc506e60a2c4b78a290646354c1d3428b86e60eb437a86f70d520b944c1833702db0ae414541698066262c5188a4914ae0dec15c832705161a9c172400382da000c0b4465f8c72197a24cc08f00660e1c642849912de288c5188a3706f6332c2d34499811e0e1c130447986ee34c2239c33517922f8a130c3a305e6181c583855f03ba077c23c847315ea2bec24c874d159e0c4c13046c98c722c322cec6a71905016e09d805a82c7058c348428b8c760a2a047c08f12c2276433d8b81135a28441c9803314060dec2ce8b751aa60eaa2cec21d0b3916fe2df86f48b4f0e4c5d7459d849e2842169c6f505972cf460042c180660b2a125cb41167a2ea461a80d10495023e0c6867b011e262c5c08949006625ec160898306462d2437a8b3d0ab22e7a160c03312f60de410e824e811f023c6b582c1072634d437a86f7167a1aa4590851d181e18ec69442c1939e295c31d82c119410b3e19b833d125d023e6b5867b043a0df4019808f14920b2e4e0824f872615645a383ad01a21bd45a08b3d03aa328461a814d82b218cc3008754811f03fc6b5867b0742087404e828900662a5c567814d15b6085c04782d3059e2c2c2d38ac2811f0e7c54b837d037a2a9435382cb00722cf412b808f186a092e30082a2842f0cdc4e7414d849e092c128834b14ee2b0c581814d004a012c10b8aa50d9204c418e859c9adf1d9c60045a78b4e00ec1074d6d8c3e19226b5cb810cf535966a983ac9ac7195430e4d618c560b6a6a9c6f71a8b1aa41724b9f973e303a69fca491a3f0d0c4904d15865a290267ecb3d18110b2e1bc82ca98f31b8c67e8c7899cf187c2bc8648998b0e741cc8a28978308743aa4baf866e0eaa5baca0b064628420a6c03902992d661618ca896930e3465342cb8d4e1ab437586d506c20b2c1384691873219045d78bde8b7f2d045d442e586f6150c09d81c083c30e5c66240d38d52070202dcb7505b5011e00b800b019500ce0f080d300660e0c0f08b49008e0e8415e837104c609945b48b591952087418b8c43028631d4626854b07061084172805b108e067456d405b82a200742df805b04a90786023803301fe07841a382b483c30e0c5a48047057a03fc01983a10d222a5c0198b49008e2d6410e83a11aa62e040f04b5981fe00cc15a469197821a42023cb491702011a0ffc63b1a89011e0238ce903fe2dcc0198b5919b6347c54b8ce70dea078404e8d3e96b324bc5ac8d149a7f260c69f88e483ff011c0ff8ce901a62b6a68acce9139e295c68a88fd0a1a1b9268ac9cf125e057c52b41ff812e011c674803319ce345466d81ff194e25245cf85d18ba21bd2023cc4d008e34564e7898b14ae0e5c2ac863b0066284416086728d2334543484c7f86ea09ca243c48707c6129262dc34d18b51a4663f86909abf192c58c473598aa157c21c84870a6e138c39a4d21803200340644bc197820dc2102c2051a4135562ac839f03a9328e1cf8ca297530e7c5d44ce999d23552105c3811abd00d6105803505cd357e0a38691185d355e28d8b0119e71434284893299d333cc6744d5599e6295a697c3ab168623f2692ca11121230f450b43a7871a0e9a349c55b0d25348e0b1815f13ad346e5a686749a33098c61946858d12185a105c2e70d0a082a673c909135a331e1fd8a0a8cef190433b4cbf8c12182c2c44cbd8c0230d2652c1850302007262dc2bd1a450bf61cc855919420bf40ea4bc186de098c06480391a5d2e7e31d8982969300cc33d40d381a61082598cc0112712b566898a5e957b15241c08c5a952b24bc2808a648e5b1cb42674a93896214da548c381029634ba110c55f16be088238dc37507591b9635b86a503411af6319865a8d231a145e082e68d1715641cf8b41167a1a42342c2e70b4e0baa33dc0ff056118f631984ee80c7018c0c74605857a331a2f7c127188517763b686b9192d174659e8ca08b7733f413b42fb873a1b6417d44f78312350a1e3c377078e0f92256c6a91ab512ae35486f707cb0e4c1d643c9868a01b40d1428b872a2cf4372828b0dd50f1e5b18d5a86b70e745a44293873a181c14942ed8baa187216ec55f16a50b0665282498d161db210ac67b00ed07864d6809d129100ce5fe8032833b0d0c3d440d385c6310a019c249054a0d6c4c5896f071e034c5b382dd11ca092401983471a4a2cc4034cd550de900ce10a835b01a62d9c4c984930f8e0b7447287c3131617dc2fd80ff0492080c119826905922fec17682c1057a0afc0a780330b12078400f8a6f157a2b540fc806f00d2129435e83e50bba2e7c569819d15ad0d6e1ad82a504910d6e1ad837701a62d9c16e83c704910d6e124835b054a28c21adc0d316ce298c04f854505ba0d6c5ac8d5086b7034c5b38a6309261a9c3568b3d0d3a041406880d7139e157c0ef83a306b50f1e6b186a90dee0ebc1d68321197e335a10ac0d306fe) (ReplayFast.packedGroup 6 0x131c55784cb15e5131e26484c71565367e24484809b3b0a7c23f475780920664205875697cf18e451348318c7220c23b2c5050a76327a2c9c607171d0e9e1c88553172509fe19683a68403057c5cb83250dc900b6016859304010936126827e804b00945f3427f84fe1d92018c0310401366e6778b3296c72d8c6074d998aa6159c5c58ca0991f154464748c9892a126c4644d978a2615a26cac15f072e09e20b1c2b902c5364e2eb832f0cc536461d584570ad1363e61a8b8b0ad136361cf8c00975f0dcc5d746f184b21bc46044d8b8a9e362627d85649b0f18e426a43ed87da12026c2c39d18ad354637f83ae9a3315146a84171869605c263bc37b18ed08e607a8d18843308e410c4cb58a9632d25e7c559179d302e2aa8c0a984b0de46124c478726311a6b9c3771ae5360e29d8b8d8aa22e342b24ac58a262b126c0c37d038535fe3548b229afb09245994d7b97be270a6bcc149040e0b9a6bbcc71140935d66558a049ae72f240e142bf82820afa6b8cc0d0e7135ae2a985650e722cf461a4d678722325a273c55b09cd1ace35985669a8728146848a0e87db32dc1f6485f91260d0c42f4d3f8aa22e4a69ac55107260ddc5c94b6396c61db2647cc8f0acd34c62a88c0e9a5f15441c98375172534a62a88393172503362b4801588ae0eba004c0150012033208fc11f029d34962a5866c9a470e4c5c74d1f8922125c4c64b2799ea0732324c3c10b0a15ec32484ee96470ddc0e1440188022c8c1fb8b269a371aa437b8b1b87260eaa541c40114fa0fd454144018802102c58d4cfd8a0e219a67cc3930fa90afe25882be99c70dd41f24ccd86ee333266fc17f1a85193e2a5864e99bb15442b34cd58a7631c2669c507126133362a883931731332e28384f312591bce37986fc996318ec4c04c918a7a31c2643c37d196131e61c18c730cd9315e2a88c9088cf151c2334c2b8a92119a5b5c9a71956250a05dc0bb00390afe15f8b6a982f0dfc66940398072337a60ac6a919552d361cd8a2c93372d341a0832d133501160a4804497eb0e3c39a46b38d66075213cc55304f207525f1ca05117631844be4be1829205045da41e183c222ea5b1c7250acd2d8605f8c8696b3154c1c8868c969b267419789c2958b13ec4834a878aa60e4462b4891867e0cac448484181da31a2404c0ed18d50bb624682ec8e6b32ac5b1871a8d8f0e4c5a68c008d2316142b9863086bb0d7437146858746324a33dc0a90be631e2330c6850ed516de2108c150da516761be8d5a86bb33f4367405b8c56016a19dc54517c505ee0bd822306350c26184880884b70e5c12d43099a46338a183c0c3028a0722167c2cf1a7d0c16109832f199a2fd2180c549028a0c020b8c17116b1093e5a68bde831b140461186390bae063210bcd39031b2f84330416782ce1a42047c38519b9016602c818d17fa00cc6428a4d12f629241c98cf91a6101660c68bfd042e01640c6803301fe0d74159825d190a0e1c0478adb069e2b6c144819105e60e841b8830706120c1455a8b0d159e01542db821b0d8e0bc419d8373049e18e4001433b9316273c531837b04961672047c33b011d085e0c68bfd0066022c10b8aa486bb03fc02c8b8105650a2e1cc828a85830e7466a4217826a04ec472418d831a0166119805906ba023c5fe80330e6a3314190867b043a085c665817716a631b41b382c5063614ac32385790cd1085e0198cc5042e280c1ba82c0842f00cc6628373049e085a39ac2cf1a3d0d761ae8bfd011d1c061b982da86bb01641d786f5167a2d041c9803301fe0ac4380835d138215645d48c351942075406886010c6618ec0ac8bc114810d761d786f70dc2023c36985ed0842189c1b9835d06e6023c36985ed075e1bdc2108627043a093c4d68b731886025c0938c168e03016407f82b10726023c36983af0dea2cf421083890a9600cc3808c0118aa293c0c487348e03016404786d30bda0ebc37b86e10842189c1b9870106b91cd61d2859f18aa03f40c182c704ca0dc42ff82990e691c0602c8373075e1bdc04786d30bda10843138b7318862b6c6368097024e0d2c60b8d2486bb2dcc6218097024e0b6c1ae82b914150c0606281ca85b3062462a4261976a359c00e425b8d6e1ba415c83251589016604784210da6189c2cf85ed04c2273c67d8a310e020a940c88cfb073e15644228841006629243138a1106f22d8452b8cc5057218ec32e8d0918562e9465085d514ca096c06a87670ed2297c37086e9010e0f8c16d82d906060c04016816500b208545434b6199f628c4019834b16c20c5a380c9cf19f628c41cf8559006629241678b7318862b6c04b812706a20a9410e8a1106f2305c3b386b50e012dc606884808bbb0e7c2ee8c00890f156c2438cb684c3023c36985ed1ad63214531849304c2295c1528a310c0e2dc469c4d0d988631d40a94261811e35ac01986d30842167c1c483a304c209745b0837084c309845184b61858a18c2380cba903aa328461a814d81a2053218bc3a1043a0e7c2ac8ca91a1a0c5a166c6d10d020b3413942218abe2da42a4870108722d841104c85870e321268ac33519b333645f14cf986e60ddc4bd4cd1870e0dc2665c21d0696322a5a4c5a50c61016e1bd805b05c905a619183a6811f2d240b489eb1702267c1cf808f070e00cc4f0895106f6)))) (q (q (ReplayFast.packedGroup 6 0x1544630447181d61d7a233c4f11b05100e075840288570e4438d43f396a6062428c42538bc21e52000c47f000215ec2c0860d08e20fcc12984f10c02004c24d80ff0aa2119c6c783bb077e15242348097185617b421585e30f9a1d443688bed06be0d5c13b45e3877e0eec61585ed0c3111fe000857b0b02183423882530c020fcc278847f0eee30d42ac876d0e4a004c2d7c53b0ac911fe1f983bd077e0eec0778bd508fe11a42ad80bf002613c42d7839f1b0516be3d687dd0e5e2e2c64e447b81a22ea21eec63b106100062bd800107de15cc2ef83dc87e32a3454043dd800211c41f840018b0215ec2d7801308f6156c295860d0512094c2788601077a161430a80ff0bc617bc54d8c9f15ea1ce40298b3d0c8e2c342da83dd0e121a6461a80008bc716042b9838917f217fc33685e30a31185600984710f122bea2d7c57b0b02183423883bd077e36722bbc1331a3111c6009848904a613c42bd85810c1a2e042b4873908e2180467283bd077e2e3c5e78cf8899b0df433d44c7877a0eec3d4442b877e0eec2a480c708d10fce1de83bf0abe03f423f42538c0216042bd860d0aee094c5c0801307e61544215876d0d721c9465980130aa20ef41e087db073e07540ac84e710a214ec6c4442b80260f042a8866f186a18cc5de872f0fb90fce00983bd077e0eec2a4849d085a10ac61584690b9e17b405f8a7d188615342ad85af099a0fcc3378c350c661f74263849b15ed13363b58689099a18543bb44cd873e14ec26642539702004c12987d70aa20e7c61a876d0ede1c9437f8cb310922cdc3fe871b106d15de2c0857b0c1a2e0400982530c020efc1dd87c10aee1f5c3de839f186a14fc2a38b8f0ece122438686a908d22a0c04b8d810ff915de2bd8573077a0eec24e842d085615dc233c3bf07761f1c2fe84668f8f0efc1dd8d210a8e11a23e0c5810af618345c080130c0217bc3e08aaf0f1216042bd860d170218042f78551171e159c1ab839f0e761ddc3d68cc90fb51f0600982530fae21241cf848f171d13365c784cd17191ea63d4842c85070ef41dd8b0d14ee2ba457a802705051ea62bd8573077a0eec21580870bc11e561de83bb094210ba3c4c48f0f110fd66b38b4318f50fc61f883bd07762b7c57583f515f11e1629f8377074d1c3624d84950f091ac624788c8835f0fbc0d7469188ae0eaa326c51704a5192660a873a8c7f14645804201826a08022f7c53f0a7a1f022f1cb550d21169e1d18177171108d65b08bf90469136e1de855d02f231b4324446d9a360702213c2e507ef1ac425e41af8a36094a009c0130f8e06bc42c879507ee18e4626882b0d222a2a1fbc0130f8e29f42af87a9035e21642ee87e0841b18cc5c441af80261f1c2ad8a7c833b17b42364013833a211c1bb801304fe0ebc1d6883506820cdc1c783910fe620ac40d8c5b0fc1004e423837700261bdc3548d2a833b211c3d4819d075e1bdc3548d5d108d004e009820d0a96049c00987a9026a06ba188c549017e074211ac5ff0da508be1c985a6841b20ec3e341af997220aa024c5491875004e2f7884714fe13c40938013009206c40ac81af109e145442c84a9041a0cb441a81770fc20e4431c8426841b004c56d41af80920ef41dd83ef0e1a0cb441a817f0a2d01262bd85730106020442787f30bc6176c1a08ad6802729fc0d7857b0ae60ef41dd804910560d343f9801307ee213a009c57b009220ac1a68013069208bc41a87f314fe06bc00685850776145442c864d0c7e2b3453a8ae7046a12dc56084db1611012653f81af035617bc07f81910ae60ef4009800d0b0a0b2453883ef15a218c41a5862b027a29cc5788ab10fe608340248abf161208d41888aca94e306bc542884e87ef178c2ed8ae315de0fdc5384a85859215cc2c286310c560ef41dd8a73150a2bc2568c835059215ec2b985850a2a216432686310c7e2a2e3158b08950b0fdc572470d94de2b441fb8ad28b4f0dcc16985a68bdf17bc3864a83877e0eec2fe80c116ed29fe0938a7f105604ec62187c694ff094c427857b0ae60ef41dd8c4d15061c341a68a7e8e1b1c343e34a838f8e094c427812715061c3609d870c9507020c0dc4a7f810617842184a7d8a962d7a53dccab16f615a23c4c49b0f1120ee09987a88d670e745c6440f8726315a203ca77046a2b3a200c4910acd0fe620388470a8e20ec24784010a960fe43dd440997161582203c505108d1006129883707fb128457b43f9908e14142a3883b0376003400c87830196027c54c43f3986a1dda129c50907f20fcc12983fd15f90ffe29581cc87fb0ff41fa83bb15c10ff61de8aec87f30ef457683ef0af615cc2f183bb15fa0fd457043f387760ef41f983f908020ffc207840916390fce2b9857b07de0fcc1dd83bd1506177c54543f38ae615ec1f783bd07fa0fcc20343fd87760ef41f7857b0ae629ec53e83fd0bbe29fa203c4070bbe2a121cbc553072e1aca557c5730af60ef41dd8aae88070e940ef43f987de2f4a1f8c3bd07760fc456e83f915c50fc61f8840315dd337e0998aa297a715ec2b985de95e70d2466f4ab383ce07a43404aaf894210b42bb842a8f2b15ec2c286468d571aac39184ba8e1b1e54019882a8aef02142f044cd89e6141c24d87a501061c32185c30b17a513262b785770bfd012602484cc898f) (ReplayFast.packedGroup 6 0x1ebc3f88a8b0fdd1ece30387b29517123c3c246618cc230d2542c1f103d60dfc17344f7874613da541c543026611b253fc393022211b437a851d17c929f62a1846c94eb027404f87fe80df01bc20a4a738952109a538c6f50dee1bac354826b1b01277e2a98b968f4b0ddc3d248fb8aa219d247cc2590c0e0bea464c5070b5d216629f8c708397152c0e545e18afa15d42f048518a0e337a3ddc55702c21eea064c7b101421efa023c00b002e03246428046909f1a045cd447386f611ca425c1ef03e20e241b8445788ae0eba151c3a10545212631d88be908f00cc465483f8066225a2dcc55b07c616e22e6c5cd03a90bae15e834905d520ee29384ba906f127c5e848358a0e00542d7483182c213f413c474b81da1d2a417c3a501d60762415cb370561208628483c50a82130a40dc693090205643008d0a902b18ac60548118a0a16ba400c54f0b5d1ff631584bc8ff713f464e445788ae15923f9c3e309cd158e27984a90ac62f2c25e47ed87260a0a07ac25d016603d461947dd8922155c29e87db8ace1f5e39c87d5967a3632236c37708d91f461e2844c8f7b2d042b547bb87221b9637281d487ef0fdc0e047a59792356a213c5430276109a3d1c07f00f20072381c74717791016013840500961c0a3d0c1df0f3b0d940e745c58b8619ac2f28150857717942e282188233046417a82bb0d4205aa234c3cd018a11a201ec03d19020f542d2866c8003000459347998002305a3cbc00118f11e560008be08073000401c478f800233d23c1c0011949098600082608e8700045ec470d8002352a382c001197d19fe0008d2c8cf700045da465f80023382326c0010e09191e0008cb48b1300046274585800231ca057c001015d097e000825e82a300040a842198002162200ec001003900960258219004915ee1958b9e804b012c012457387220ddc29f8cef0385131e19a83f488d711ac6448b9c87e7126c5c943c187d22c9205dc1f504e902c600080b101750efe00080b70e850ef61de88fb066e23e21dec33d0686277a00ccc81169219b2009cccb152900362f989608003004c282800d0002004c1de83bf0ab61d945e78738801b000400c8393002600341de83c10a76315c31984c702fe1c321eec34916dd00061f983dd000219343eb40018af62e940688573000213ec0094001802600642a88c0f0eda1c9400083bd1b3e15a22bdc6390ae70fcc326884a87e71f6c1f944c787ba18ec3e843f38026141458080190026154426384890ace1ce459e8d310e8a1bfc691800d000215cc1de858509e214541f9857b150e0344323842b0c0e349c4008815070e0e8412e85ad0cd1191e00c80130b031544608457b87ba1602263c0190726004c1ee800d098e13c428a8c570af62a1c2c0c6390fb915ee00083bd16e1136e37f847d86ee09fa1fcc3a302ee0d245c443f380320e4c282867a87bb004c00083bf077a157c23e8489001a2d4c26d853b0aa200642b38739167a0f7460742678c72311a129c0eb18d501ce3918718803301cc3ea839f002614ec00083bd0a0a31f413c8c5701a205643198639003101ce00684db107e004c29d84f3193e1ce459e8bdf05ba20ba00ccb25107d00360098505001a160400c867f0f421eec03983210f3a0cc41a28253070220bc15e864717f6197c302857b04ce2d7c65483f307f1197e33f800d0f7601cc3ce86470a760e0419087a1066220bc15e82e903e60d141298bfb0faa154c2b2873b0da21fec2a5866d16e617b404b82748c8f19fc00687bb0c4e29f42a6853b0aca1cec3908c43024e2d742ad883e8af715ec2c2855d0c8e20fc28c8afe80e701cc33f8783093615a400687bb0e7a1a1c53e84210ab6189c32f883e8cff003433f878f0f2e0d0c066c49b01991e3e3b283930e722cf46008a7d0ee6156c3d2477399861d1233fc00d00e61dcc53e85e30ab61e3a2f1c3930c7214ec62b41bb8686053e29f8c9f08ae0442006c53f0a0a3334006401b868600546cb400d8a0a06ec00d800d029e01cc3d0878302662a8c28c853f0aa231c42b28caf18c220bc39c88210ff631b45ad8b410faa0b0440844ad893615a21efc67f0e750a0e1b98335075506be2ae840280e7004c0d78073106e15443d1851306860a0c3de853f06ee15941ddc4ad0e750a0e2c085730b0a2dcc1c48c4317f2152c05f85e30bfe2b645e2866c82230ddc58d407380e60214000857b0ae617845838b030c26044457d42538fda0d0c3cc40738506094c1f780ff0af616143238adb098a00041de83bb160e2ba457a8a770b62009c02683df0e1e1a54039834500e90a0e07f83bd07761fcc141879508610a0e2bd857308461784580823305051fce1f783bd07761fcc217479d8f3a0d0c19e88208f3b1e8419b879c8fe700042bd8573077a0eec2f08b0715d22bd453b82330fe51e5612983ef00020ef41dd842316062c1c5748af514ee2b6c11e80270ff9094e3ca857b0ae6094a3fec5b117b91e5612887948fe7009c5d147e18a7e1eb23edc53b00251f3659e87c78aa230223e0c49b0f5b0e742c943978a0a31c20afc15f072d10062a884008f5315442f747898a2631c23bbc4090e611cbe2448cdc8e1b156c2774709821e2dca378c39f192d101e2038ac28d330e74378467b87ba315a30ac55117dd17be28985648bc71ff42f9884888ff)) (q (ReplayFast.packedGroup 6 0x13420d1c06d0672068a25fc4bf0a3e130a2c3c39304b20dd4427458588322dec56045838a3e147431c84ce8afb186c3a78c348aeb0cb419883271231119614e85eb0129090e34486cd0d3a175c0368c6f068a2ffc1378242883314f4200440d8712193a1f8c84714950fb61b58b6c877f126c62f438b871604d409d88de871725d4099891a8017002c30c431d80161e8a15dc00b05750b4600585c4853b002c1df40b1801602c2000c00b00010a4e0058796851b002c3ca4039801600e2130c00b0f1d09460058260846b002c3a1421980161c320f8c00b0e0907be005867e83db002c33d41eb8016197a0a8c00b0c8d042e00585888213002c2c240af801602ba081c00b02a103260058218803b002c00e408580aa2f0a03acbc70cd1012e29581dc808f0dcc69440258a262e62010c38116c1005e12c829280232a041f88b2b08162a22005c5e103da07bc0f58017190a032400587eb0fe20abc3f187af046a14fc5c08ac307261f241d686f514e22d0459e824b05fa0e843f4400b802e011c24f85e10b0615f40f681eb05522b3c5618afb00160044010828d160900460058047002e0aa421c849f0b0615f400880850c1a0fb2010cafb087e03fc0898a7708ca07c4574400b808e005c24f8afb03d62b0c0f68acf0a8e178407f80d10216042453b8837152e2e740058adb04a22c0c2068024801707b45678a77009600840f58ac306420954005866916160e0c5ca82d10d82209c18e849500e9002e2ba800b0cca2da414e810308322bd2146c6111a01033e05f85490abe03b43d0401783da2b3c2f0804701921df45b4838b053a005c07683a515362afc3d9828d0f0e0aac3f340178192011c00b82ab1515005e5b4829d019207ac56185830afa15d40058587002e17fc0678b050cd62a5c29c878104de18444028235074e1f2a3bec0c903d62b0c2f080470b0615d4005801706ca0e1c64985ff019e2c1454b879104de0aa43ff87830ef903261c480c88f3f141463e46af893e02fc35747838a7a1e7c11a8783091e0e9c3e587350f551e7e3cf87b88f630e4c39a479f8ff21334407479d8dea2cf461b47918fde17cc3f1478d822e00a406e45e1846607b40f585e1158608de5818237159d1e1e3fa873510251e0e1c783910f9d1e063fc87b9015220e23bec5830afa15d42c38843100a214c40c8bf50f8516fe2df871a8eeb2cf45a085590eea07523bdc63b161918f60ac863c8ef31cc459c847c8eeb300c6504679874a3342336c5470cd9184e08b804f0cf10376027808d01b90ffe1ff81dc804b184c0124771871234923abc1db03b214ac3ce42f7822e0bdc0ca816a8d2331dc5bd87fa8c331e0c62a45a986ee2e622cac3370545065e1bb86f50dee2d04354856b032e0702263c6010ae511a62aa8d86872b152423442d586e6131a11ec23d0ead058e192816280631654018402d85aa00b2166c37905990c161ca830480030e040004205869a08122b9c439093e32da063c38916ce17f4063808f0b5232ea202c7d717d10bbe1c48ccf0da50a8e3488564853b160c2be829d160d08d61ba83770f6107c62ca84048193011c2c185750469011e02380c90ee21e041bb839303e20eb437a8b41167a0bbc2b987751752328461b80d10ef60a8c31d877c8ae7011c1d283a30ef634e43be41f1808e1e041c980c90ee20ddc1d686f503e22da41c382b083e307b40f7824b03e10bbe2c1857d0c02183461a81f197021dd2064c047109607c43bd83a10efa1e043c882ef0eea2ff40238d090f1a154c425838b16e60e242a58017195a1de41ba871b0dea1bdc5a08b3d0872156c2b581d7186a14dc06480d10912180406f41f1808e07c43c04461969e30da177c0470f02212c1d2877b03e32dcc04b879103e209b62f686d283e31f1c3b386d10aa2314c6468779091e2cdc3c341018a0a3352023c04700b1032e1ba853b1a51027660686f4808f02741c4849b008d032665081ed03d60bf417f8681158e2aec1368461159102765588b8103e22b5c04e87ab0936032c06482ef013d032604b8ad70aa6126c55881ef03d603243df83870a7a32cc1438b590e7e1d142f682a501a21a2437f86190f5e180464c82a30f69032e04e80ff0016005c08082ef01962a5a177c1f106ea32143d84101813a07c43d58ad70936027e29d83a6813b07c456b809d0ae62b6204ec1f115ae07bc0f58097013e02740808aaf0fb104061bb83910aa61e141d68101168907c656b81ef03d61ee43e985530936317c3fc838703e2025c04f8a8d050d07c656b855309361ee462f87f9070e14fc2b3873d0d0e1cfc34e873b0d521ce45a081f103d6070c0df810706ae0dec09381d5103e0bbc0c98a850c4e1e7c1a4834d105a14146c987ea955f1f2c1c38aae95b31eac565c49b15c52ac656c8adf15ae2ac41c5839316d220e41c38aca9563126c29f8ae31562203a571c53f1a692b7e2c1857d0c1a1ecc5834ad981fe32141584ad78066209c3e18843066e0ebc37b86a900660b94413404796e603fc2c18575008e2ff466785fe95a70ddc6cd40478da6011a568c53d159b0dcc1f94acb8f721fe463185510d521cec6594ac186f6320a381c3e30e0529d61718350819329d40644abf8c0e203a151c1ed03de0a8a558c49b0b252abe2fe8286952b126c3c24a8d8bfa20e2545c7eb0f92) (q (ReplayFast.packedGroup 6 0x328c51f41eb874a09741c2830707fe160c0f582351a9e077a1ffc16f027e0ffa395c2590c0e035c1ad445b8726116a38fc37b03851aae32586ab16191c365c08946860f0e14183470597fe0a944f446ef8c762822355c63b17cd1a0e4ca87c112d919de37b86a91ab9184e09a81a0893b127449340198032184a06ec01901b9085600c8214800b0064002466580321bba2b6c0190ad9193e00c868288b3006422c443d887a3532324c7c1145d165e2a885968c87127452e46258a2618fa308c49b0b270e7429d85928b2f0e4c01245898f8226da025cd3d16aa30bc0a3852d016608d4025836b024a09421e7c0b30c35096e12d8b96862704d43fe40df81be154446840df81be23420c7c3931676302206fc3cf111a037c2cb88a1118a0e4c59b88cd0a7a123c2c9858882430c4c090818e8b2f231426f837504fe165c45e45c18ee6327a2d2c38f1725165e1e7888d0e360ebc1c7834106860cdc455889510d6316c45b418f80c2063a06fc0df190a23341e7888d1966165c39c452985ca1aa429440df918a228429d887d0726037c4668c8719561a9c3548b3d0e76303c32b856481bf23141c988a110fa0df429d83cf111a151c38d8d290dea122459e855f0872302433a853701be22aa2d0c13b15a516663a286ff0e99165e59e8c090b132e0445545298e76204226fc6fd09471c9440843cf8ab20f3c45584a3186e1db439284df166e233465988d089bf0f3c4558c370ede1bfc1cf887d0cee231226dc37307cd128e1e788ab073e2284462879d0e350bf61cf8b41167a0bf43754317857a0d1c18b43cf879e128c46240c7854a031a251c39f116e0dcc1d686fd0e4a1d9446843b987722c8a24ec64b0ef50f3e46883cf0ab2231424e88a116b62cdc45e88cd19661ce43a28ca31aa112764628477873e116e38d84558dfa1c943b243cf879e21f2218c64919650f9e2828bba879f0a241cf878b118a0ddc1d686f50dee2d043548d55175234dc46883b980321e3459943b786da1a2a1dac4db0e890ece1c38c85079e17042d2866686c713c41e9401986c6154400c853f07720edc282853086c7006442283630f4e143430843958abe03b424f86a286c70d8c2ac85550fbe215c42080590f250d8e422801906ee0e4c1dc83b7075a1bd42a18528838f1db461b40b5895e189201ec3e30872127468b4019838e0e543ef87c5007a143427a87a710ae310c6268019024e04fc41484550c561aac1b14019838e00f4284884d09ea215c28687a7072a1f7c1cf85590f8a13c45b98c43189a049c09f88290c560d8c3558b37016a01e440383e7036e0de427583210c6619cc3b386e100320b6c32182b9106500660e388290c5600f4284884d0f8a0e242a584f107660ed400c8431163e113c318436387660ee43278362872b071c3e2803d0a1a13d43d38857188605e40a2813f043103962a484a30872156c2dc83950a6e039407484b100390f4e62c8cb680830e2402083d30e0a072a22ac17d08a901e603c8455816a2dca062c54b087214dc25884af07120f8c1f483eb02a20f4c05a81cb16ee051c2cf8630816b02d4062801c889f16642cb8770838f141401e41c58ce619d431986010b1105861c28bf28083010423b8c050ee100f601e84551886154409383b30772168201ec45502c200f2039c55d0de500f642b803d00e61e9c1a1884480e701cc3c980330766310c5b98c75024e04fc04b844f10aa02d400e81c5097e1c7c2ad825108720fac5e787de838b18ac41440738a960ecc1dc83b70d86201c6218b73188a049c04b88550d5612ec2f98072807b21141d7803d0fbe0e242a5855907720edc37a85290d56073c01e87df108a0e7c05f87930066310c4148127038900f601e8b72838b0ecc332403d988631b4419855d160207140e384df007a3204622845b0ee21e4c25785a5006618c226fc3b3076a2b7426f877a8e0b32043b8466586e618ac33283aa8de7152c07681db0cf71e8463a80ad021519b6258818302861d7222ac7c50a761152249c60101de15ca22ac7c50aa20ee41db853082c319ec0b0853b0f8905860b08454889f124c227416182c2310c2a783b30772049c35584bb0cda1c7a35bcc4316e602b463a861a8d5714ec2a088548cff18343ab466d87720edc294460d81ce038c00e4583874a07ac0ec416182c215245aa8c43024e1adc2c145a18a761aac25d458387660ed4414862b0b0619fa22ac60d10890f566218b7318ea02d430d416182c21adc3d3422181ce31920b0c1610d6e1f143ef82210de501ce039845484430ecc2a5838907aa07345b98127190219b431384bf0e3e2cf45ef8833074608821eac3890a9600f40e580410e820f542d087708de713141d9851915c11ade29d867a8d571c843ac465f826a197a227c3b307720edc2274583897e1c7c39485828cff13d433d465b8baa196a33dc3b9076a0edc2aa86390e55193e1dc83b70c9d113e2a0844f00e612ea332c6f3097d197e31584be8c9f156429446478c4e1dc230dc13f04a1186619587a48c1b0e4c30644278c56109a308c3b30772150c09986ab1ab918361dc83b50c7230042aa872c81bf180407e80de8bd70cb45d045e18dbe35ba0b0c559073e058464b45c5868604422c4c3e309ca34720b0c5010d6e2de40b0451f8106044a268c3e3103505861dc83b502c2) (ReplayFast.packedGroup 6 0x2bdc55085030715060e1c88bae828b0e1400e80b3028a07420bec4a50d622ca2061c5530d19017e0be817300bd01c60388575018504f658684e1156903e658080d986322bea061c343066e245a038c57512460cf451d405f81662dca00cc50505de2cdc29d8019193e1d1437f807100be036407c80c302fe14ec64f87450dfe1cfc3898393171a180420786330e9a221445a8c7d01a20ebc592865507ae0f8c2c4848b167d03e631d840e81b3327c3a286ff0e9a326c431405f989a108400c82ef0a76327c3a286ff081e18cc2a58385039a2cd40a182e3016618ec02f8b5b03160c6c10f82b280e30f3c00c82ef0a76327c3a286ff081e01c431d8c6d01871d34457407180320bbc29d8c9f0e8a1bfc207866d0c76017c3af83a303da03e406182de80bf326c432401985de060c444839f00be22c459b88c30a7a1dfc2a884210c4e1414638881118fa09e45c68c5711761cec39f80d1009e0564300863308021c8438988a7164a03641eb83e31182122c1e2865f097e1044209813d0032176c347807083071574177805f11622cdc461853d0aa2152c0c1850518e2204430d88bb0e760f3c319875f03121c8443382c7094e0c4a02fc2ef00be222459b88c30a7a15442828c71102222ec39c8b5b167a30dc453405f85de2cdc461853d189a33f433684210c5a18bc63888bb0ebe0e8c0c4858517120c7c171805f0166072a328c3930e722d2c3a246498652219218fc2bd063d186e2078d85114d1626460874d1165161615e86450f310b7e0e5814b0842097c16f8cd08a4b14bc04a447596a20f4a163c47509dd060e12e83a50842100466882c703063152275c17f07b9139e2828c9e897b1d1437f899b075d11e62578bbc887b0dcc0b440d58e8a1bfc5d740b381660352200c38504ba0e845c384210da60f262fd863085870b0c66842ef887a0bbc1cf85050a76315c5c6827918fa18cc300815901a22c945a8840a868f156c27584e70c6614d45d28bcf01a21ce4397869285df11e421e82ef068e141429d8c9f0e8a1bfc6388c9b166e14ec47988ed09222d6c3d688e8868f0bbc282853b193e1d1437f874d193623aa177cb3711de272c29e84010a2631c439e89c30d4a0bbc69e8c4316e62d6c0938143016626cc1e4801d1b0a26740c5821f0c660d1c18d42ef966e272c2488b73012e310c09389bb0c560bba23cc43d030e31b42ae854b1a1a12c40c181db08ea13bc673842088a70cd428382a2887b2cdc24d8afb094a10de28a840b8a0a2c021ffc5151a210c1631d83048633145425242ef8a76154460f86d30e7617b460e428589162e420c3c66d1a7a08640f681870216097c21e425198ce0dac634817901e6094430d8c3882a7154462f400f801e001c0a9427583262aa2136c5050a1a24e211dc3550d1508561c9869a82f7179c24141238a0a18fa083c3751731041628981ba804f009c3a040d581860072065cb81145d009e013812301be126c06a810501961d5a082c105190a126c3a18551072634a42b3837706e61ce43a28979167a1bfc69883af0c661c345a081d5194605641ee8980820b126c642847881ab009c06f89890aa2317c50780d5190a298206ac551004e262429f85670e761aa439c8b3d01be317c50786490b0a320c52383570ce618ec5ad8a54804f037c01380a189360bba013c4210da6167c06f812304da05ec013849b014217fc2bf85e90a7634bc6cc86ef074216b2050c0df024609b40bd8027170226ac29289d2804f126c2a88a0f004e0bbc5304027907a126c0c8853d014217cc65987390e761cfc5a086d10e2e1c8434e8689170209d42298451020a041c30e89cd0a4e10dc205802701aa08ec1cf8d9903aa194c10a8651022e12f20bdc53b01be048c13680c70b12126c18c86d3050a05ea18cc6d303d60e4c2a886d7050b051c14281ca82f7037c0f583930aa20fcc2b383730e721d145a086ff01ea36640ea83af0c66056419083ff02f60e845b9831901860b0c00e46d7937e2b444e9458984da154406380df09362984659873f0d121b4c2f6870484db0ac406f849b02460f3c1368b370dad09b62a8826d0a7a32cc2c4873f0e8a1a2437f86d3075e17b46b18d988daf274c67d8a34879f310c0a283cf16e5137e26f83ac8d0705ac002c2f10009048e091874086271434189412381be1a0c09186d709361c0438e4759872614fc34d47018eae2e041ba83930e361bdc3548c630e0225b23abcae312bd1b5e06f849b0d06048c17780df0dae1d3e24d801a8e3b006c471878511e91b5e48389350a4b0dd424d853d014217cc3ab8cb30a4a114c38e86ff0dae1d3a3abc3750e761d1436886ff0e9f1d3c1af871a8247189449640638246018a136c49b145e09b430a474f814217cc13b468381be2ff43a78683127229940198a4f132a275c19a83910f491a0e3a78bfd0d06037c24d80df0036238c54a88f48d071d3c4e6855317fa262429f80df093624b434185670e721cec5a086a9172e31dc52a8b5b148d1d3e5c086828e8714fc29e89908d071d0406f849b190a1d0c5fe80df08f311e451a87e1132111e61c9853d08f21a0a3a1cbfd01be262429f86488e83016406f45f78bf617dc064472d97fe27a2380c551031d17c631581350e01174e2e985f10c3917462e8847c8b0718ec52a405b85720c9c02d43ff937e))))) (q (q (q (ReplayFast.packedGroup 6 0x30d46aa8ba90aca18cc300815901a20d8a017c55d01da1d2c017867a87a314ec1ce8d85171a31f413c860101a20564319847509010b1e2828c7d171a0344163434f8a262e3217bc383021219a20ccc06b05ee066218cc48f00d50bde247829f1459068629d8d9480a709e463e815901a2014a0ccc48f125501ae0cc801b00d506660d0806b03320e442a98593122214f4023856716b2348c0c5890b0e721d1406886010c662d0437f81d502b21c6c21086d311fe18b418c41a18b2606840dfc53f0a7a25aa0d0c4c50b2601ac0cc83910342154c2b387390e761d145a086a90dfe075418f851307920dd44a9800315f60d3c58041a18722154c488879b11ae14f40c5856716b21ce439d874516821aa437f81d516662c8c0888117009e0bdc014809b000906660358593034201be00d88e880d7164c0d08a2d13660e7c29e890f0aa2159c39d86a90e7e1c4c39e86870e722d040ea815b02b20e7c29e8c8f0c662e3c30080c301a22c941eb83e31456144440685d500de10540c9819900d6198c06e8627037e10844b3431f86ee2ccc0ca8c7a86330f042fb4261878a104c2268193107502561f184a1012907364958b9714a506ee2508d12834307340d0820f0aba03b4379875f0726098428981bb12d632444b2426191ae243429f8260839b083c076875f0aba1bcc0d0801b039a238446d863b0a7a062a0e6c53f0ef215440e641a1834228b429e85510ace1cec354831f13ee32ac18c8966863f28b429e85510ace1ce459e800301da1d7c3988a248343068410742f18da610842cf85ff0afe17a42d641a181da1d7c2ae86f3063e0bc4076875f0aba1bcc18f81a10a2614fc2b487390e762cf435483d118e2294a1e8c73107950c7e0d0892b120614f42a885670e761aa465588dd063301cc10742f1930e14f418f41a1800603b43af82f1068a06844c38a530a7e0c620d0c00301da1d7c1a2853d063e14142b4873d0d4a1d2c282800301da1d7c0ac813303410bc6495853d073a0bc464743cb9aea25f21e4c513068636420e6c1cd11b50d165fc80028343068419883450556278a1c5c5f31919077e59c81c986ea2e82085c55d0cda072405b80ad0c1a042c0ed41c98aba19b40e4867f021618340ef434f8942146a1a3c4a11a3907261c0814b03910c7e4be83198a260c4e2a8877685e318ec49142618c76323a107c0030561077e0ef836d0a4a1e8201fc261039500ee107803f0076072a177c55b0c410b7e5d982ba858f180468942b381162a9214fc39d04eb181c2898d8283fb14f40fe423d8c0e1aca119c44f0bbd08c61f1855b1a2600bc3a383d080eb1b4c2a58074843f09d455b407580ea17da0fdc433085a166c2de417d87361e7a029c3e3012a014a09ecbb1188501be288806e812b156c01784810e8e13bc32283d080a7156c24087470ea613ba017c3e317a9008e6028b9c803f00740598094803314543f9400380460064282801f0a76000c6388b5b117500666428003004600645c08b5b003e131429d849b005e337457d83ef07c61ce439d8af516821aa402987070e1e1aec34a840b0a2a1094211841b03f604f453b8b0315d20d4c0be8d5483fb123c3d6413d928623bc2bb89ca803f321400f802f0006008c5ad82a5086e087a011cc850816008c001840b005e0fbc5a88af5027a1c1c35d82b303f70b24134823304062b0c0fd81fd0b222ba420e8b02843f0d4c56d88910c92217a0fcc34909ed0746291881080ff0ddc1f2853f00fe1bf200fc01f06ee0e4c290801f0a7e139a07cc49b0c29036601e829f0b71007e642802f07c60fbc00c801f0eca1d1437f87391682000c1648269098a126c57d8af501b22d6c02987070e1e1aec34a850501f22c0420d842508462ba453b8b0300622b0c10184bd06a615ac0bec23d15b5036624d853b0a0a0ebc3d6834301f2235a00fc0d907c60fbc5c08003059209a4262849b18da2bd4159823304062bec0298ac30e0e1aec0fc81fb0062007c2c586bf15d1036600c85051a3e12940e880d902f9074628d8af6836f26ec0dac2e51285062e2a88b6282e726141728a4282ab0e1c29684af0cd20f24335408784ba19e203fc72509cd01de28388f080a70f6c5d683d900a62b3c2d88a9b04622c1a02bc38f175d00b643b82e51161000e642802d0006008e28a84f10d6203e2001cc85005a0644262853b005e0fbc1f1802305e605fc57a8ab5068e000c02b84ec804700bc1f1802d0032131403b87f309622c0457a8023069e01fa03bc3e3098a05cc5808af500460d3c56d86570cb22c346738b0a80470fbc0c88233010e29dc02683db0e1e1a5403b8023003e0554552407f836e06d403f8154805f1ac4547402d8032022c016885b154900b60c583e307de006404584c5081607445528af505e604f4383870b16fa0bc40178a77009a118c55a8c85005900be1f7841f085210945748b0315f600bc248858e805b062c205801904d20fbc0458aa507c62bd409e8707005a2c2c5be84e1161a087c581842309362bea10fc5710af214ec0e8808b154a087c58285f7058a195456d830d0e6d087e2c6849b09e20fbc57d841b15d200bc1e584b5088a1544298413d898a0f641ed85b500ae04f2016c6bb096e00b457480431585062e28d8019190a062a0e8c35100e22b6a0e6c3770b49062e04586b1094a) (ReplayFast.packedGroup 6 0x30c29e800901ee037c5fc81cd0a7a144c64f8739167a1f1c6608215054a04144b64215820a253a0e6c5510dfa1c9465941a18dfa1c943d4419781fe124401386390315057e04b8447052d03de27e8639081d030e00480c3004e13f431f40f18e7a1a1c27e8639067a2fda065c4370e7d030e29e80090aa2030c07b848f019613f42b08739167a1f1c5ef80f08197032c24785510a7a1f1c3b687250026158207bc5510a7a123c07b84fd005e158409ec9c31a761ce207bc9cd02be2952061c0090d0a154429e848f018613f401785610e721cfc59e86890f8e26cc15389a70be62ffc154899c8187123c2a8853d139a0e7c6cc8cb30f5a030c5c786330e721cfc51780d10c022d0434482a71aaa283c0ac85f317821cb2078cb811449027663a813c80a7192c364402f873e20c200dc6391b09002600d8009125615441c9802f000621a4482803f86ea14ec1f9402f8a76002400d892b072600fc492863b18e20cb43988c8f0a1e334c3b786ff09120b1c088802e807f002400d805312560b6415388f308ee2412012c33505290026012809d000600fc029809d000600240cb409d80a606bc0cb823117f200fe00d803f01e203dc4d489c506ea027413f40f7803600fc1a183fb140e0dd458d83c90dea12240cd40f1871a0e444e2403f8036144c0d088c3093615a439c8b3d007e1cc4529403f832e08540d0801b1186144c24d85690e721cfc506824313ce0734029875f01a203c407b869f012e1084369803f17b507361c4854b1682006c02989cb195a154c0e682630742087412541a180a606bc00d851313960684118c463032d06860d08a52842b131422b834e832f065c118801b042a1d3c43d4215803608c40cb8053032a2e0429f8003111608544d441978462000c00d8053118628344c3853f16421aa439d8b810802272a0cac3770a7e154c1c881970aca0a8c0ca8278852b0cac51e423180a6006c11880eb0ebe0a9c1e54231803608c414a853b0662100214ac2950e7214ec200429580a60e841cf855116822cf40eb81d5194219d406881590c6618045e08755052a1052200c5530bdd0f2e1e5853f130e25fc4ae834306ea1cc459c8b1a879715442f783318e8a1bfc2898c7114a617144bf42318462272a163c01b11e61224200839f058d0c96192861285330cc41bc82b9026a3582012cb8100a5006e0298b8100360094477853d0532000c42e88e7092234ba14cc0250036014c24788ef0726154429e85670e8a1bfc38d82a711cd009601283cb0e7102465498d0c804b154c65940098712152c656826316e6002423a8d0c803711140128491090e006c001829916e631d420684210da62bec048859f08590096243801b000614f4012448780361ce4243819b967a32843198c350c022d045d480d11aaa05640cd448787be1292012c8890aa222041c9802488eb0e845d5446796a2097a20ac4c10671006e20a801a852f306c0e5401b852e006c28984671ae2270a233c48f0ad109861ba83431635006e29e85530bde123c00d82970aa61ce45a08b97091e14f42898457140a17cc39c8b4104be35541eb83e304c2294214bc463052d098639f87130e761c8438b8260814f029c06e446380a60bc61d082a705e1113e2a586d309920bda1e5c50504be2d44580419b88ea097a0cbc3770796065c63d86a703361ef21e5cb3306ee065c0cf8c7a852f115c14b82990796113a14bc457052e0a6614c84458aa232ca14cc73b0d522dac1a18444852f014c1d082f30512113c39c873f167a1a2422682bd07060dc414d8299052e2b3c5838a9b03ca16cc028821b0d96328431a848f0ba6180c2b64457854e014a227c5530a7a17ba226c2a906710f2e39d86a90a260fec1e583430aa614f46ca85650e761d1435486ff0796044458d837512ad111628985510a7a159439d87450d521bfc5b583930756053c1dec37512750ce61aa8adb077a0ce45dc4409891e102221bc68917fd10ce30081bb81de06ea100c553040110262a884090cdd10b65d38486885332ac05485ba8403141c10044258916124444e427183ea09c2211c6071719107e2b2873b0d52167220ec39d08390f7e1f1825e80ef143c03b425f967a2d042ad8bcf1aaa328429a863c832b06541ef402f805e238200fc25f003d0f4e1a185f0832f14fc0cb43458a9e0d1216fc4dd05bd0f462798800869f000c01343458a76158a18cc3910b9906661bb818e80d703441ad40538332014c00ac343002a1d92029c3450632014c0358489122224c4479850f07a10d1603581990632014c21183930a260d3c1a280730aa2107c24b83d3113d107e50983d38a76041a1a7c4230912107c24b85130726146c29d810512d60d3c6c28c7110f61804319897f01da06241e944239262125c287886901da01cc3af88e1124a0cb40a7441f820a2632200c495126108c6082894480a708c42008319033201ac20d848900a609d44da441d8c0e0d3a20dc38f072226d2118c20f033201ac24480ed1a2618041c984670461100618c819900d6122420d88f30a761002029c53b0a0a014a20dc19906322444035849b10d203b4039875f11c2249423e87cd0de908c668982310b861c0a20ac5130a7a1702209c3430aa6115a200c393058d0f961968b74804b0dd401243db8a7e0ddc15143638aa61d9c35a873b1942)) (q (ReplayFast.packedGroup 6 0xe4c1d486f5167a260c4c7863b1a72093c338896f086626520cbc5f306ea10fc03481b9001a1b4c21084c90b3e35b42ff85e50842064467481bb00e6310c28c8a7516322c5c280819683770e4c1d486fb0d120bb437a8b3d138e27441278d3913ae06ec4dc41b98372003421f8069135a0d0c1c981190a9608840e78444837310fc03483430be600343d883af0df61a241768d6900d21b4c210859f0bfe17942f3868513a230f41a389d6801b10fc034800d198e06e421f806903220034674839106ea1c6c1fa86f503a60f7c28d8cf3162e0aa41a941d38af6297208cc7a512c1003621f806901fe06e4144800d10060d0c18c82f112c100360dc8119087e1ec4178897b062e00320dcc391087e01a40c881b906ea1c6c37a8b41192e06c41ef8d56837327e41a1846083630a9451c41978c76297208cc119087e01a416481678322113201dc3890a96168c01d4119872210fc03481190a8a11ca08cc2c9087e0464222896e82330b240e9843f088a104a071c64b03fe2c3205ec1b109c206e2040c0e3010205040d840bb967a1bac6508635023101ae1a481fa80d301a4531810f017627540358bf913260ddc4048a5b108229ac1278329055627ba035cb81142a0dd451b82590c0e01ac52d82fb0dea17aa035cb5318d6153403540bb80d2298c0878559017a02ec52d8727085502ee2ac80bb017b28545fc899306ee063c1538a36817715641c883750856063c37a86f70df628dc5a08b3d0da21b3407782a903aa328461a89ef02b218cc30083dd0eaa2934108833303ea08fc30785d90176299c04b8440803f02f4306867f02ea007a074c841142d020e074801c80d3043c034820b02ce0a9c4f58a310106273c129860718120c144048a56810727ac518816717f2262c2a28387186e1dac34487670e421db42ac86070bae0c145b286610106295c24685ed0dbe297c33384a70c4e065c532817f0031059e15785c7055e27ac50885f3088e175c4c5843706fa198430080ef06ba09dc145836114ae0cbc31d8167194229943b381bb0e2e114452f435d8be6175c33086010d9e1b4459e87511b1a2ffc1768a6509122b52145c0bb082a09da129c55510822992105c069021e0aac10582a91461082e50885f30c0e082c4e78253131610dc1be86e30d9e2cf436c801701a231ac6348a5705162992129c20b0d6e273a105ca110be61564223898b086e0df41ae4069821e115c10582a700d102be649874b06da05bc0ba8235015e301a041c57d0886185a034c20b17f203fc0348321066e33c42318341133e094c4f0406984162fe41c98465090e01a404184b106ee0ea437a8b3d094a093c69c8496894b28a461184a4896325bc4c18607060a34e2034c95113ba01a44f24487890e2024041c39313722524303837707521b1c37a86fb13ae2cf4344867116ca18cc246808313a1121e4cf895118da0ddc36389f088cb2fe407f8462849f0e4c12742538746340a105c20b08ca111c1ac848719e2094c1a0899e890f2e041c983a90df61a244d6899f0be6175c36382ed0c2e275c21989d088cb082c14480ff088e1194006cd3306b20a241c980ff07521bd437d8b3d0d1230d4300848b001a121a252c84114b9125e4208a3888af0aa408782ab0417115c223820b06b2063c2a6855516a621043214457888e115a20bc98b0a8a273c50884371b02105c3538d5914ad122e1bb839302221bdc559831888cb1ec44ec880308c9121e69986c705da26540dd898e88c715642318377031e205c4ee846586820c62231cd3308c225ba18cc55906ee15141c981111ae60c6423686f5014a045c5a080dd03ad0ede1b783b688af082c209c359031e15644d684cd1291082e4fc841312dd07ee15e820a81071284041851507c613940fd4451891a343a0a0c14102920072223c54b16aa11163698bdb08411106250851e886f2844054898a885b12a427a842683d3079c0f486ea88530b94527441799561ab436a837d0be61ec44f580bb085210565248257070611d2209c4cd0f6228c2208c2070039103626e84b287c3363431c84ff0ed21a1c32d404d8baa0f1428484510e2a1c6459e87110e46328461a8411082e12fc31b86350c06013431483e10cc9065e2ab84f50952065a0efcd39065a077a201c54110290c163b586db0ed21ba418244018c72244a14ec63911c5073e1c08cb902860a740e743fb895217821e5c6f519c50f2619182b90b0d0e9e6c68938821f043c02c886c821f24bc08783a717f223943428b81125201a448a43a7872624dc4848735074e23941c4854b0abe03b40bd410f821e24da1d3c7350e122392087c8f7125e043c484892f054e24541558ceb08c1043e1c8871b0e6a1bd44728b3d16e6043c0cd8b3086af15041e285ed0c8e130a198c32311b50b1e2a28b2282f719a4335859f0bfe17940bd41fb83f63472161c63b0ba10a962ac818e852f09741d082c2852b126c454427f9ace2d3464b4263813a20ba130c0090c49092e24d888a8487080452a423186ea085624783a6839b0e3c14141a186ae320a0cbc4410dd904161eb84d481ef098c23a400181d6100c110882f0a5614cc0c084650001030e061853d0012065c061853d01ee0414061800901be073429e81a10a7a09843778ac5081d073606180090a7a068429e8ce30d0a26ac5628412820b) (q (ReplayFast.packedGroup 6 0x18e1d280eb0abe315421c849f0416018a04ac00d149200ac0748351012a03ac131875f016a262a04ac0e9001a28c404a800d149200ac6228351131631b405a40e9801a24bc524833d15b502d62168a64812b003453184cd088a262a015c0b5005600344e7402b81d200ac04a800d055227ac0c880690bae151c1c182530cd217b42fa86270cc20bdc30080ef0872127c65b8d4714ca0f8452f409581d200ac157800d146231344c5837d073604c404a8a5682630d340068c4d13160df40c88069070604c453284a909ea057c0f9800d14620e6c12c8547048a094c3ba85ed184d057e2a182bd01c20ba4093862707ed04c66268131131503a600689cf01d2003452482a913d607d400689eb0bae2b0c1048b0281d300ac0c8800d00d229245188547188a0de412c839b1316127c02d8a57026215643038c3706b61a64685876b01a20adc0ac86db05220844074834b055d03a618a831b06ca1ccc33485c9090100ae01580b5801a284204ac60704b2156469c8d0b0d321dac17c8bea8127177451c402b801a24bc4e78d41012a00344e7892f0056262c049898b0706273c4978317082e33ac0998a6315b62a942a382e30cd1024e098809280570af41c1800d0a9600ac1d082650bba2994210844f05ee0c44322822505c62e12015c54b04a617b40068a3104b217745328a310c0e1564685835b0cc2056406885d5005502560068095016a03a2098ca31099a298c2ad854708722a4c0dc80d117521b7400b40e9925e29244c58131056502d61c4854b088a02ae0728310812b273c49780938bba2992028c50104d900ae04a8a5e804b354c3a6400d82be0d64012896100560144505838d001a024c30c890881270e946338a1705521be4127400d804a0144505802b001a28540af8359135a15646848a1709260f92028c02b001a009450a8547001600ac012815f12c20d644d6839100a2280c1c1831713b20eb41a084750dea0edc3d28349121101461c88d64805700340128a150a8e057c4b0835913f20144505802b0126059c501409393f20c8c58d824f0dea2cf4604851d01d234544844051804a27e40068a150a8e057c049802b86b20a944d6402582be003405a802b00a2009407580ab0a8e058c12985f9030a15740c041858322151c1d28062830310e42b98537095e07c20b1c39302c619dc38d4163930625ec0b181af132902ae1c989930c32296a012c051005602d40af8359001a02ac2a3802502cf094c094c0ed0abe127c09440ab94b628dc19588f90dea2c6a012ccd719c61bd437b86a9004a151c0558181012e03b424f8166830306f46c081310a3a063c51141678abe20dc094c6a305be2eda055c96f11f2260a005c0eb0ebe157c62a8439093e120c0c28181176e02c43a48239173a0f340054093874603b42af81d90872127c241818503022edc05882df106d0146342802b816a057c1ac800d036200ac66d80510e361bd437b8b41167a1aa411f819104d6065a028c9d50af6296a012c993149a009452d813105060ae40dd402b83620a2405a819102be0d6400680ff05e60e4c0b38383057a09fc2a3871b04a61bdc2f685f50da219a417b847505362acc15480930b56095c5678ceb153609dc63f805104362b6c046802b0d8a0b8c34b8459154a04a4055427f8726264c4ea831713de0cfc3d2426b81de32f42b941b1816a057c1ac800d036108fe6ae8948837706ec37b41b1872609ac2a3823f08721c6c37a8b410362156c549847b037109ae4ea82a5146d06c61c9826b0a8e08fc64b81b084d7275413f8a6a84a70e0c33541fb8a8e10e4076855f093e21043a586a30a6e05bc20641d58872094a05ac1d500d2057c0fd8b810169082e29b84e3176d018e2af8062816b151c47b8949072610e424f80ef0e361bd437b8b3d0d52082c4e38bdf13ae156c5498761176e1804304860b05ca0fac33889c1016218cc08482930eb602d415d420b81de127c60089d70ec218041728671138218cc27541fb83aa01a42a3815f06b208fc0fd826b10820e4c38d86f505160e4c105428b947223e452e426b922a24a447c83ca83f70d6440481fa847f26e41c98439031e1c6c2a685550dea275c36c8a93002e03440dc41fb83f623dc2aa84d680c710e407681d9093e14dc031874683ab15640ea839100d21c6c37a8b41167a075c33a81ff81a2131a0eac23f07221564135871b0dea2d0459e81d502b219cc31983a707ba07fa137c225177d09ae137826a83ff1c6c37a8b3d03fe19ca137c3910e361bd437b8b3d0d523004214426b8722057c105899484a72a4c0dc423f847e0e4403485470872156c54981b901a216fa0dcc55b093e15cc5db82df07d606e211fc15f06b206c41c8820b85a61c6a0fdc18f1229074e096868283771b8435481bd05ae0b6c137826b059906e60588bd082bf00341c4815f16c228520afc38916c2057a0cbc3091aa9057e1ba815f001a0e4c0cb89d50d0a296c195824f194e29ac37a81af11f228da0cbc00d06ea057c2ac857b031e296c1788a3681cb02fc21c849f01ca11aa0afc38916c201a208cc54108a2142c053852702bd029e24687d080e7029c228400d887e01a40c881b919d200340cb8a0b135a0e3431d8119084201cc621864b14ea2c620cbc43f00d206440dc8ce906ea17cc1c983a90df61a240cb87b105da) (ReplayFast.packedGroup 6 0x1a429f839d021a029600180a4821b04341ce855100d214fc44d837d04b204a4013863909f6308c3b387690eda1a045bc87250ac212242af8b530c9622ec156834d0abe12a426983fb099e056417a82f9086a0f5c0ed8cff162104a644d8259073a0afc0bc8c6718d231b410c836b06ca034445d82050e62224c147876a821b01a41ce810d023e0d3a086c39d00d20434013811f8a7e026a086c069073a14fc15f8179055a0d3408683a318d6169c0f7828d0c6601f46108c56821b1544086850510b104361df8a0481f30714013406980d2012c074c147197214ac5a980e900a6009a074c38118ce09441b582050559025601c80e9012a00e408688dd10ce152c12985ed01f10436086806980d221da086c82b04c103a6074855107061f1c3b68725183e123c094892a81d303a4130407f873a01fa04ac39d0a7e01fe2828422807300e403f8095021a047c04a810d00fe00e429f8841101202b45108a19143e0496320848f0315043603f8039012a242c130810d188a258a086c393012a0ddc08686010729047e35b896280ff00e404a807f023e056c42081250d6e14f40a4897882b70254056807f8072025403f815b0012098448e891f0a7a052627d86390291056e6228c8511b225541a185510c0e0dd45ba407f807214fc03f800904c2247c00dc4fb0035049635b8976803f05843618307027e14bc00f40c18aa2181c2f98c2c80ff0e3c03f8039012a03b42af849f0d4618041bb853f021a2e34049c4f3123d01fe04a80458a8e157407681d480730254022807f0126049401c81bf12d600e404089650aa21cc43b68725018225b427d848f0625030601c80c10a2a0a144b4412580fe002413089130a9e18e40928580812701fc049808110821aaa049c00904c202dc049891280ff02b4010807f11ae14ec2cb83750cfa254a05bc50709e6244a022c045012901ee6558906808b02dc0ad837f01da324c057836d00f602e41038c950882011422f828682b702dc01c811f10821f1c3b687250ed22de42a880ed0abe324c056874b06ca0564282853b0ac212240bd8bd507ae11a4247899081030e8c15e8c6b069205dc1168221010102de074800904c2141405b8bf90a76047c14e88e10293181c204411f8aa2066205bc0e9001214642828261023e02dc2db8607165904a60948156824b1da45bc8c190e95047e08f800909f62b145fa8934823f15441c78050816f154447088d5091e0e2a058c37f192602bc1b58d78815b2104076855f0e9605bc0ba80b080732d5461780b7015a00e2060c0c1029203040bc807b036502c624f8bb701621a8c2208748821b14fc2a88b8d16ea23ec0cf8d7c812b0254086839308aa1c6c4f9834f09f618e4207853f0a7a258c59b8a1e821b0254086409381263272086c2b1069e047c626867d037e043208fc2b1069e13ec001867d04c21004488853d081d046604286fc822713ec2f1410d9b16024e0498738821714ec0288b9906ea21c205ac53b01350256158834f07a20e3c04a40a5804e026e6c5809585961ce2049cb3d0b01023e3208c8e810b1c941e840838a7e0ddc1f940698f8203e429c85ed04a50186101837f05ce2fec093862706890176093808e80a314fc2d44037893e301c0418112806310d41e1819c801b0e843454007801a00ac00682a7006e01a40c88ceb001a00c45fc805106a6021404d80a5162615745bf822b0452017403084ef000e29e408f821e80a300dc049800d00622fe403480b518da064467580950a32014458b813305c62ab205ac031001a024c1c3860504fa199a052c1910c9618ec28c80511629026e0c88ceb013602141098cf7078e27aa04dca3112de335c3d2408594ae335c042403180d206440188037048e0d4c56d40858f4a260a01bc2ab001900c600682a700d206440858093057a003407f82ab19d6046409280b500620db4006827b04fa2a5c582844908962bec57484a1076500c656d8093001a0af4034838719a20c3c185830d161a2ad40ae815b05920e1c018866705c60b8455282870326043453b4031959e0794134828114da2b0c052809b08b2193c36286c1010a00c411b8407006e2ba2092c98b08c6264a08cc9cf1506252205aca6308361e92028c19100a102564b78951031a2652049c093054e0032049c093012a042c52b8a4900b6262a04ac093012a042c0348a410656058a04ac069066a042c049819106a20252049c093016a1a144e740b5816a024e034800d01fe024c5188a4914c630dc3b386a902160cec4c5409383220b3c0498461146e122c4b7409383220b3c2a584611446024c3a6855b02aa1bd4274819b08de097a073c1190a160d5a05ac10b00d2064416780b518da26e40af8948816b01a40c882cf02c604d40458519024a02d4073416392f6288c0afc38f0f49049603481910a32022c167813501ce151466c40e780d20644167800d132a140455382ab06a902560c8808b012a2a7c099897a80d300346428068818331a415f860c807308d4296852b03ba076c1b580e70c1a00e4092402b818217f40154131818217f441b410b97f20032075c43b003902d62168a6a812b022c09a8a9e8057151c41b400d801a28440158b81001a00ac04a80b5131628c42668a6301d3151c0b340b58a96042c0e7822101c502560158095170200ac0c881fb00d1)))) (q (q (ReplayFast.packedGroup 6 0x12c29d8157128614145c080c282af14140ab8b810096058629d80c282af1414025853b02c215442b287390e761ca43548cab01b22e042a883a106920af41c189cb02ae151c2fa82f7044a0c54579815909a627320b0c04b170214ec63889c282bf123c53d415d857a0e8417583dd04de0c52025c4770095010e29f8a950722010c0f382fc809714ec02580d90a0a0e7c62b8c7104f218cc4be815907b9012e282853f01b206441cf8c710136012a006c2bd06920032025c5530a7e159439d86a906fa31f413c804f1566012a039c5f300e5030e2a880c282b7087457941539aaa03745d440c38726030a0a0c2bd182603dc0a0414d971a315c63e814d04f1048e29d802e81b3036400481228293050c24e407b8012031403d88e2828f03bc2dc40d98816048c164809101b2146a069c0d30e75050e262805282630df429f81c08253123c24d886880c7002c03141199702024205ac39b0169044e29e809a821b175c35e4109992e2d040304107898a048a082c39712ad03ae0fe801481d3128c3b640e58a7e1f02066c37507cd031613089348047152435780bf0045030e5cc8051077903062b38cb3049502e6130892c816f156c2a381d4815f14ec11e4091802a01fe29d807e8063269c0a98942802b00c450d80af002a2fe44b1801b135e03fc405855301222042057c031143600c44f98375003626bc1c8855309bd0056018801b135e229400a89f3069e02bc4b180b18a7e0132057c01b006226bc59b87dd143d0056018801b135e154c00a83bf12c50056018801b135e14ec00a804d8fae362a00ac031002a310c09385050a762dcc04b880b003626bc5108c71073e2e3462b8a1918fa1804319817f01a2156c59280c507c6287c24d8a1d0be60132055c48f0529024629f83910aa61ce439d8b410d5215ac1dc81d68087154c5a08ca30ad6075c6b9846d02ca010a032c7d500c31ce41e8404b86fa360404c81c10052074a018c505003600540328031002a31341c1855300c20e4405581bf0aca1cec3a286a90dfe012c0488c4d037e026a048c96d01222ccc23e834d0406049c0708a26815719f4025409192da276c1a083da8097154c62683910122014408c804a812301444b64061802a3134517896700731f5c64e4031936626dc1c1854f09f600e4626893d0a7e0ddc64e873b0e8a1aa436887210dfe2ccc5918d070156049c04b899913620bac155834d0c4e2684070871b0f6207cc254835f136a09cc25c85310a8e00c201cc4fb0a9e0e0c4418039019a12b4190832d06821cec3a289b113321b4437f82bd00c226841ba871b18c20d7c49e8147039630c40704065803602442828015015e083c62685530a7615943a286ff0e761aa439c8b41098a06440588065150e15ac683804f016e2ccc591847d022e00a4046816b05561a843f28458816f0aac4a540658aa6159439c8b41073e31c462b8d55144a18cc0ac834904be0c6c15580648163154c29d85650e8a1bfc058839100a2012a058ca2d12ce10c44fb40af8cfa0ac429d839f0041024626289b30a0a02444da848f0ad21d1437f8d0713320e4c38d89a105560d3a055c47d189a24f2048c5050a7626cc1c9867d0aa2041c4d04081887201be2ad809080ab15241c480aa802b0054485801b135e286c0ca89630712144c1a182610a9203344528311024e1eec0728a20808700a406e40398936220a010cd6b03fe31f200fc49b0809005600d801f002a002402182610226244a00ac5470262151c1c182530cd214142fc85f50c5a04242d580150072048c5808489098a0fa428d843915ea345c1f784d907b20b443268ab50e1e2c3456780550d960bfc10d40158a8e094c2fa83830cd20424282831105c601bc1c98015004223fc022c375008900862a98143157a02fc46485530e721d145a08b3d0dfe15ac4ef81d702b200840688bf117120c6c1b6822701d5005600a88e880df26cc48785dd01ca28ba022c53b177500e628285690e721cec3a28b410d521bfc022806f0ad600e418f804b8856254a022c90f13ee16744b34039885623fa010c42b13e9007e158834f003e000c31f401f898a02da00dc0390036007c0108a1b01022894398876d0e4a154460f848f015a28b2010c01b0072007c50d8551114e008451684910a7a0114001802709f6158439c873b167a1aa40258c010342259a022c551114e0084516849113ee317c07489668043229c15089670a7e15442828c6118e227dc5128b6707460af41a483f9191618bc31685cb0f31007e01c801b003e286c021890f0a2600844b3853f0cfa154420f89f6803f006c01c801e8087243c0618a2c803f229c24d890f0a26365c39c8b3d0e622894636863e8037006c02180390f8e15443b68725008a02c44fd801f12e614fc0608a45091e210407680af0ac2291c05c84f90882290a060c01b015a0112058c39d018202b452240458036010c01c891904c201145238c230eda1c943fd8c4512e50116021803912320984022801a80d314fc034401b85620d3c29d801a812b047c4b9406989360ec2021c039012a01a404088410c9604a42a8839d0ce61db4392876916f21d2c0ac8c9306ca0dac056884101da141429d8b2f0ac2145c0d381ab0352122422082e70162010c126810d020a10ba094c6390b0504361ce8a610182283a034c0950072) (ReplayFast.packedGroup 6 0x1a402480310046226c08089a7093610140134069871210e42a480ba8093154440880690e72001436985f90842003401185490faa0122034c069020200c42a88005001a26ec24d803b0da610842f6862717de26cc40887390e761cfc59e86d10dc21a243988c250c3a270c4ce85cf0baa0d2c0b8821d04aa01e44e44069820200c42a88023000a152400688890da610842fc80e91b1a0122018c0310ec90126013803788720bba018c45b02021ce43a286ff00622cf422d8023000a15241c4800d087202ec013818302b500c63a286ff011900a62a883930545008e0028b6106d2012409f8301017e127c6038037063a008a002c02900620034002810513f50016014853f006200140688101001a01a408280d1116226ec077817d0029010e1728014805300c408089430052040401889430aa6001406880ef12ce0e6c0214031800a03440188377012a154c5a3408d801a1d344d1404383ae2d0439c8553102100fe3e3801480630014068800d011a154c1c881d716821bd42158baf12a9001601f853f000a0404021800d0062269c44d89fb0aa6126c2b3809f9a8a1cea018c03f000a010c0188553077e003408288b08063001408080431112126c018403f820200144a1804300530ad429d887719f6259c1cf85530936159c64787390c662d046aa802902b2035a014cb3d02bd001601f800502021d641c98a95001a16844d14005807e14fc021809f0aa6028c0068005113203342b284f1113e00a408680de800b010c051809f007e003400285530a7e22d40548cab0912154c35386a916822cf439d83630ad634c42b284cb01bd028e04f803f0086003405188990aa60ddc0c783910a7e2b4c1d6813702561bd437b80511afd028e00680a3000b0e442a983770a7e2eec56983ad000a04dc09586f50dee2d040f486a90ad6075c06e8b228147154c1bb818f013213cc2818160813f00fc02180a2807f00fc053800d0186255424d8373013d030e23b803f820215441c980a7007e24ea053c101008621bc1c8855310e214ec21586f5021634bc5a08b3d09e2122424a856b1a6221e426580f8814704040068105110902662a9853f0aca08f4039c7391682355439d86a90a7e0df40988d810146045c028cb41073e07a40a940458a7e14f44a240438086011408085050a7600340b585530aca1cec354816f05ca08f400a40438a0a011429d81010086030c2a985650e761aa4144800d02ea261c022848f12b214ec2a985650e761edc00689730e421c5c35487391682014407f8ba91aaa01cc1fe817280e717cc1e280a700e6149c09784ba80871414022853b001a04040b585530aca1cec35487391682010c14480ff05ca27ec40e81311b0204b409c81528087011429d810112860e7c0b2400580860ddc29f83910aa6338c25586f515a6070c5a08b3d03d204dc09580990ad6075c33984cb01b60014242404387920ddc21e80430de903562a98594819b0e4406a4045812a01140ae853b02ee0ddc00680cd042a27fa0aec53b09b600344bb823112a9011604a804500a205740bbc3910b4105760ae800d02ee13cc2818a010b7227f20bbc55302ba0ddc07f800d09e6140c0c7816186ee14fc1c8855308561bd437b8ad316821aa409681390ad6075c0e180dd104616e4412415d86ee14fc1c8855307b609e42b2832102b21cec3548bd70381011604a804502ba13cc281895f0b72256a0aec47701290116080815d00890256080850502c102362828101001a059c49f405180a2025429d84f10202003406185530aca1cec354808d02eb05d417289fa82eb32ac098813b1489023627880950a76040402880c3011a05be11e8966811b014404a853b0aa6261c4ac808d055225320afc73112f9030e4a189a702be272a046c4f10119014629d84f10186154c1c885650e8a1bfc5d784f102020144022416b928604144dd41678a76058e1b985510726165204ac4f1020202540b1853b0aa2159439d86a9036a0b941cf853b09e20596010809b1311058e06184f102bb14ec1b98bba818713c40808160812b003408084f1018626ec29d839f171a18042b98095148d030e2788101008a14fc1bb8bbb018501160068955008a24fa054cc5f0a7e22d445880a918ba0b1a0adc58113f50436117889a820304040868157801a111208cc39d102904361ea8100820b0b94354873b0a0a0744213410182021544294811882030b74082810112f904162a88b8100360e4c1b984de81af0d2c62440cb97be25c205ecc6d004d02ee334866b0b3e0bba046c5f3091e032c2b0400d85920034048404f81ae3522025c2c9012100d629f839b013500761a68381057a05c407b8c1315220072014c5530ace12242688424801b036462685511702012c006853b07060364282881118e21ce439e89a5167a1a1c1a4814105d6189c01489ab0b02269a014c3a102b613ac0868996801b1414006804b0a7603641cf8c570136041431984eb12bd00360258383001a0ddc2a9853f0aca1d1437f8c7b06421cec3548b33164600a4543808d0e722d042b58117024e05640278a9507220a2416480d903220ed405d84c502ba00d205dc16b0d4211640f380ba806b1fdc0a9400d8aa614fc2b287390096036401a800d1a8500d6025853f01b235dc1c182bd06920e840a0815b09d600d405e404b9702)) (q (ReplayFast.packedGroup 6 0x7c00280a7006a00ec02a89cc807b14ec010403b800a141405380a908421b4c2b885790bf203241628037873e004c1d085510152064429d88c9029a1ce410e823a806b064428280a9002622241cf853b067208740a6401f81d20012007c73d0d4a12641924005801e001406c8035002603fc01b80c708aa0e4c38d801f075900de01a8005001e03fc004802707260364117809b0a7a247201ac00f0142004c5c0800f01fe0014062800f01fe00240138005080a23ba018cb81002500160078035000a0e4c018402b939635ec5c58418800b004c00281eb0a76005c2a7849b005604f42b340358a76013400b402b8026001412e83a1003615bc03a401f86e6240200dc0f50a9609741c283a1052e2e1c668814503e2088c07d83ec801f036c007810f0026001400b81eb00c2004c5a08b3d00362d6c6c68884801f0b241c4854b00260a2400f809101462e0405f831101de00ac02a8c51001e034c01d85050a322c3c5c1811b15322a740f181f7022a037455c401f8592152c21086d30b3e007c1a780df006e111200fc4210da6167c16486310c4615e41e8873916822cf400f8005045e219a00fc013010e097403a83a1003716040704017800a02441a740138026157c2a8801f014e10e405380170a8e2d5a00bc53b0026006c28381351192005c39d401f806a00f400f853b0aa2004c00d849b0ace1cec35480430aa20e4c566403d803e004c00d803d01ae017201ec01f002600f404880a301da02dc489403d803e045c4304035803e004c09780cf10c2126c00d890f0a76011a00fc29f007a00d4009801b00ae1bdc354855106e6007c17280f0806b007c01a803d01ca237201ec01f006a00f401fcc85000900f607f8005069e004c00d822f01fe00141a7839d023e044c4c34035806a004c01e803f0aa2004c06a801a807f006c433809501da02dc496403d873a028c004803f01bd00d61ce8031812200f4002401f8c22004c06785510026006c00f812d01aa219a00fc12f0261005e39087fc802b14ec01840138026005c2a8801f012223a400a807f1365005e14f8013003e012c04888eb0aa203544774013802600542a98017195e007c00980170a760e7c0848553014600d44b68507004100d60518055002a00c451740178026007c00a80910092243a009c01f002600d400b853f0839005e05180910096005c05b80d117521ae40e34017923e1f1c12482e48027004c00f839b016a09d4051809111c61f1c01580b70ed6235406886db002d00c61b984528027007c025803100260a7c03c407f866a20d203cc5530146024402a80d5123d004e051809100aa004a018c09100f2048c051809100620dcc1ba802b120100c629d803080f31314009c013015d01261b9804880cb25144a08491011d017611788a6807f029c0898868807b14ec052401f807a126c00f803f069e18444d0853b1a5e26ca01fc01f007a00fc02e80050c22005407488e880bb126c5b386270c220054085834500ba24f201fc03f022e030a01fc551003e14ec0608739167a00fc604822f136500f62a8801f110630243b68725007a0d3c00288c910b900f600f8551007a220a00fc04b003d00f60428c08803f02ac00f806500f214ec1a7800509360e7c00a85530ace2e3c39d86010d5201fc045803d18ee0efc47f403d802a25b446b803d0a0e04d428d8aa280ff0d3c00280270a8e020200fc01f00c901e667d8065815601fc29d8065069e001443080df0ab610e41cf80150aa6141c09a88c900f22e3462b8c7d04f21cec43985470c0218cc06881590e420f0429b8151094e312a055c0f719f602ac0048139080a28d209cc0090172009a07bc00901be03dc05584048263029c0fe886881ef14ec1cd80090136037a070c1e1111102b61bf834901ee02b415e80e118261042097c3cf000904b659b800482532374560892a801300240018004822f0d3c002410f81b2218a086c6a90e3d042e2798a72820b12a427d84268087010c4b34101988a029a07cc54700c503c60c788d6812b0b242628091012903ae27e854f0aca1d1437f8691005e1fb44a140e98a9e03c446440db988a028a06bc6850285034e0698902819f033c05140b98a7a0132051c0910146029c1cf80b90122036400480a701ae2474117893481af024406c8009014e036c06b891e81b714f426d80a281af14f402680a281ab0dcc0c740b99256044c05c40a38122028c05380d911d623bc004822f11e9030e00480a7122607f406140d3845e241a051c0910012029c3428148812b1a141a880710c72357a048c005054e0244082800517f2025400280d312ce07f40158986812b035404a80050aa60dcc069802b0146166465940a3831e25aa04ac0d70a7a03540698095128a028c0df40d781aa0dcc1c980d7091e34fa06bc0d501a60014015894512d6028e05187c681ab035406980ea81ab001401580d512ed0216042876c81ab012c069c2a70009033627a8266815b0d240a04063815a018a05cc00901710006000826280eb0e1403a40c58252043a061c009018902ee00a8a228153064406c40a783220982051c3730ede1bfc0b4868512fd0256015800480f30dec03c408d8aa61f6a03cc53b0276008a034c93f08fe2212011c55301a61592002c02302ae0012024c5050a760e4406a403189f62eea011c00d000a) (q (ReplayFast.packedGroup 6 0xb7401d8559062e063c025405586860cf4019800500260122000c00107e1014e000883e80a30004424404f80023312026c001117d012e00088ac8093000446340478002233a022c0011305010e0008a588083000452b403f800229a201ec00113a100ee000888e8073000452f4037800222e201ac001124100ce0008a4880630004499402f8002228a016c001131500ae000898e805300044bd4023800221fa010c001112d007e00089ec803b0004436401b800225ba00cc0011195005e0008a4a8023000451940078c76175410b40058002001a001c003003210842bc82328007310c001802708421b4c2cf8005035a069400b4005800a00640008041088e0164620801080330e242a58003004e145421086d30af215c42cf810308f218c2008c0111195005e31884af0c3e2f32007c00111720cdc46340058012000400a88b9066e000400281eb111e156421086270006009c02f81550da600642fd88cb0036175432e88be800b000402c8001115a000445c862b118e0cdc1c78373166e233c621813f16e602cc0938003004e0f3c44783a900021bd437b8b3d0e423284410863307fe232a001c0031702001400b8003001e00740354017800a0e04001825d03d611d400740058002001402c88b8802b000402c88c680170e4c61f40058002155402c800480070004001800b0176004c456400b802a000400540158006313400088b9009e2702009c0010065003e0008033111e342445f400d864e05b2001c0010006002e26282dd01c500260008058800b03344634003845e15540018b370002273c4638a310e562842001cc43024e000c4e589b30a820462001c003073e33ec2018a2c800722243b188c28003004c5c0800100060034002867d00060364004853f002e153c00583930106000c06c80910012002c00b8887024a222a005c00301b2005c048802b11110016000800301b202c400b40018006036400b8091001a004c000800b128621bc002867d07260114032400b8006003433e80010006036400b8d09001202e44bf4009800603640068013000b0a5c0564003800a000c05180f900250016005800f002a002400180a3012200140008013093e03bc0a3855b011626f403b8bb7026612545a88aaa802b0024002801300060a9c4d1837d137e0eec3fd400b801e141c00580090a7e003c017800301fe001400982a71402144c04c400f8006024400288eb0006024400280090a7e154405180ff00260a24153890100e602642b384951236051c0494009800a0004004897280170e7c001803d0145002600280010026000c05182a712aa151c04888d907261c6c37a80ef00c62d0459e893f11f6325c300857312f1000e2a880090006001428384f3002e0d3c08783bf1201000e00480050002002c00780150062022c03489a310a2000c28c4015801e0004005808b001214fc2a885650e720014017834f002a3184500846710a100560028013051201cc44c400f80160024002810f15962462005c005001214fc2a885650e722cf400b8bdf00161cec3548001002633b401c8885159606da005ca3b159622ba004c00900160004002853b10ea126c00189551a5e25ca005c005000223642a8853b10ea126c2b38739168225e43788031127d00260098001000a154429d88750936159c39c8b3d002e032c676808d127d0016282800b0a7e15442b2873b0d5231dc004800518e202444918071029d002e00280090016005429d801300021e244a081af00a62602005c00501fe002c2a98013051214fc1bd80230aca04dc09587390e760144086400b800a002400585530002177400f853b001d007e4c08cb104b5002e048800111b62374048800100260a9c46a83790aa619442d740098aa2002400540158122000400988d3012a06bc471400f873e0084051400b8016003c2a880050002004c00f847113120e4c00a401f80020014048808b001e007c000853b02c6250a00fc33d073e004c29d8135006e053454f836706de0c2a00ac001002a2622005c005001e028c2a380130016000429d80ea801f001404880010a76058c46e4005800215440028143002e00240078373003e14ec014401f866a0cc2007c53b000a050c00b855100120d3c00785650e761b84000895905322f8a007c00118e2236a002c5510012059c00240098a7e027c2b240058a7600142a88565001215442b2873d0d4a1cec35480170002004c01388dd18da04d40da81a3073e053410e894c80131cec3548001005900161178105000a0004009853b11ba2e040754005807e14ec2a885650e761aa4004822f0a7615442b2873b0d520014004c0a70002005c1a7807a800b00140048052800b000429d85510aca1cec3548739167a029c009802d025233b46c681b4800300140808031000a029c2a480a90322003c59b85510726000404080268003000400280a9003e1ce43a28b410dfe359c38d89a2801f001405384390a9202a40c8806f0aa2009c007801f91920012007c0050152000439c8b410de226ea000c001000a154403f40018002001407f800f004e2dcc00280a70a9202a421086d30bf21174177400f8322041a000c001000a029c00f8c450aa2004c45d8507001e232200fc001003e0014053803500aa090c4e640359112080445d4001803e001400980350322000416c80de806b) (ReplayFast.packedGroup 5 0x280090002004400e800300920e4c007800b0c4e00640038026800701241c98003003a003c006803b0026049c28686e502b200541d084610095005602483930006003c000800d0016189c171820d1851002e210800a8027310c0054011989a002a006c04d0002002c2a58b55003a012419580030732002c31d84210c4e005a001c5590019000602480370016000c00e833506e60e4c1d58001002a01241c980130016000c37a8b3d0cea0044300804b000e315407e808702420fb2000c03700160124001801d026a004c19a837300760b5463d8b37004e1bd437b80470e2e1c8407383df000100662aa86390a0230a2009c049006e002c001801d066a0dcc009801901be0fd401a4019809200dc0058003003a0cd41b9839300260eac37b86d10dea2cf45a08389005e001c01d8ca1186a15ec5d4809d1a1a2dcc62186330c020134068811d012e0e845e083710042095c1384013805e012401b800b0006007419a804b03921bd459e8011981230dc006c0150075000601c800500020034117801a801b001400080190026008c001803107260a0c37a8b3d1682003401e82c11aaa2ea461a8ca111fa00440ac80d10c0218cc0218bc1003e0224036835514dd008e0158005004a000200dc007007d002e00780490046044437b86a9001600ec161804d15b6357400d83490039002e014802300920ddc0078015001618e405e4029804601241bb800f0092014400580158aaa005200bc50d1851005600380de801b00c400b83350071001e004800500920e4c003801d002a00dc19a800d02b20624026805105720c0c37386e107a500360028049002a00dc1b98007003a31540258c6d009a003437a81cc802b00145c080150052049c0098049005a31b4011805114fd00b601480130cda052c0f6875f009a061c024804b03be00ba014c01300920e4c003801d002a1e946218022803701240208023027600da003c841003614542788d0518da003c004804b009a001c00c401b908200cc001801b18da00b200dc0331a0a006c02780bb004a006e42080330006003c68280290726006c1b983ab0dea00346368044809f0e3c1bb80331082003c1d586f70d52002417280368083003c53e8022806700cc0bc8c69051a06ca019cc6900ce0afc4208d0501e607b418e807d0592003c009800100a601240258d070bb61bec36682410422084c0fc804c805b00cc016805b008100d65c0803a802b0014007c015001e013c19680130099003e00a8055001e007419b80130069003e02b8009001d015e62680150026008c1bb83410042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21440 : (runProg 6 (evenMask 217) (s21440,get4 s21440 0) p21440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h88 h96 h103 h106 h112 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s21440 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4348,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z908,Z5437,Z908,Z908⟩,Z1828,Z2787⟩,⟨⟨Z184,Z4769,Z184,Z184⟩,⟨(R u88 Z1134 88),(R (R Z6847 u64 64) u128 128),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u103 Z2026 103),Z3323⟩,⟨⟨Z357,Z4953,Z357,Z357⟩,⟨Z1382,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z1382,Z1382⟩,(R u60 Z2252 60),Z3620⟩,⟨⟨Z550,Z5132,Z550,Z550⟩,(R u93 Z1532 93),(R u113 Z2516 113),(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4428 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5515,Z971,Z971⟩,Z1860,(R u113 Z2927 113)⟩,⟨⟨Z263,Z4807,Z263,Z263⟩,⟨Z1193,(R (R Z7194 u16 16) u80 80),Z1193,Z1193⟩,(R u103 Z2063 103),Z3424⟩,⟨⟨(R u65 Z446 65),(R Z4986 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z7747 u64 64) u128 128),Z1413,Z1413⟩,(R u45 Z2299 45),Z3708⟩,⟨⟨(R Z588 u16 16),Z5208,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1590 93),(R u113 Z2554 113),(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4533 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),(R Z5593 u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1925,(R u63 Z3018 63)⟩,⟨⟨Z289,(R Z4849 u96 96),Z289,Z289⟩,⟨(R u93 Z1287 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u42 Z2161 42),Z3495⟩,⟨⟨Z488,Z5061,Z488,Z488⟩,(R u60 Z1431 60),(R u45 (R u42 Z2334 42) 45),Z3762⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5242 u112 112),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2605 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4737,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z5719 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1966,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z325 u39 39),Z4912,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1348,(R (R Z7446 u16 16) u80 80),Z1348,Z1348⟩,Z2225,Z3564⟩,⟨⟨Z519,(R Z5097 u112 112),Z519,Z519⟩,(R u29 Z1477 29),(R Z2456 u64 64),Z3875⟩,⟨⟨(R Z776 u77 77),(R Z5347 u112 112),(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1791 u39 39),(R (R Z2676 u120 120) u124 124),(R Z4236 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4352 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z5448,Z931,Z931⟩,Z1833,(R u103 Z2829 103)⟩,⟨⟨Z192,(R Z4773 u96 96),Z192,Z192⟩,⟨Z1148,(R (R Z6862 u64 64) u128 128),Z1148,Z1148⟩,Z2030,Z3335⟩,⟨⟨(R u88 Z382 88),(R Z4961 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,(R (R Z7486 u16 16) u80 80),Z1390,Z1390⟩,(R u60 (R u42 Z2256 42) 60),Z3645⟩,⟨⟨Z557,(R Z5142 u96 96),Z557,Z557⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2521 113),Z4016⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4451 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R Z5527 u112 112),Z983,Z983⟩,Z1864,(R u60 (R u42 Z2960 42) 60)⟩,⟨⟨Z267,Z4817,Z267,Z267⟩,⟨(R u88 Z1233 88),(R (R Z7247 u64 64) u128 128),(R u88 Z1233 88),(R u88 Z1233 88)⟩,(R u45 (R u42 Z2084 42) 45),Z3452⟩,⟨⟨Z460,(R Z4997 u112 112),Z460,Z460⟩,⟨Z1418,(R (R Z7802 u64 64) u128 128),Z1418,Z1418⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3716⟩,⟨⟨Z600,Z5213,Z600,Z600⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2558 113),(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4556,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1022 88),(R (R Z5603 u96 96) u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1940,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z294,Z4859,Z294,Z294⟩,⟨Z1307,(R (R Z7418 u16 16) u80 80),Z1307,Z1307⟩,Z2198,Z3505⟩,⟨⟨Z499,(R Z5068 u112 112),Z499,Z499⟩,Z1442,(R u109 Z2364 109),Z3774⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5258 u96 96),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u42 Z1730 42),(R u113 Z2615 113),Z4190⟩⟩,⟨⟨⟨Z146,Z4742,Z146,Z146⟩,⟨Z1095,(R Z5774 u112 112),Z1095,Z1095⟩,Z1972,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u103 Z333 103),Z4923,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1355,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z1355,Z1355⟩,Z2238,Z3575⟩,⟨⟨Z535,Z5105,Z535,Z535⟩,(R u93 Z1486 93),(R (R Z2460 u16 16) u64 64),Z3883⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5367 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u103 Z1808 103),(R u113 Z2714 113),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4380 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R Z5459 u96 96) u112 112),Z936,Z936⟩,Z1839,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z227 65),Z4787,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),(R (R Z6933 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2045,Z3352⟩,⟨⟨(R u88 Z398 88),Z4970,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1395,Z7586,Z1395,Z1395⟩,Z2260,Z3654⟩,⟨⟨Z565,Z5159,Z565,Z565⟩,(R u29 Z1556 29),(R u49 Z2526 49),(R Z4030 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R (R Z5537 u96 96) u112 112),Z988,Z988⟩,Z1868,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z277,(R Z4827 u96 96),Z277,Z277⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R Z7304 u16 16) u80 80),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,(R u109 Z2122 109),Z3458⟩,⟨⟨Z471,Z5012,Z471,Z471⟩,(R u60 Z1423 60),(R u109 Z2318 109),Z3735⟩,⟨⟨(R Z612 u80 80),Z5223,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2587 49),Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4600,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1033 88),(R Z5653 u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1947,(R u60 Z3054 60)⟩,⟨⟨Z300,(R Z4889 u112 112),Z300,Z300⟩,⟨Z1322,(R (R Z7434 u16 16) u80 80),Z1322,Z1322⟩,Z2211,Z3528⟩,⟨⟨(R Z508 u106 106),(R Z5083 u112 112),(R Z508 u106 106),(R Z508 u106 106)⟩,(R (R Z1462 u96 96) u124 124),(R u63 (R u45 Z2385 45) 63),Z3827⟩,⟨⟨(R Z722 u77 77),(R Z5272 u112 112),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1761,(R u60 (R u56 Z2633 56) 60),Z4208⟩⟩,⟨⟨⟨Z162,Z4753,Z162,Z162⟩,⟨(R Z1116 u24 24),(R (R Z6787 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u103 Z2011 103),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z340,Z4927,Z340,Z340⟩,⟨Z1359,(R (R Z7458 u16 16) u80 80),Z1359,Z1359⟩,Z2242,Z3596⟩,⟨⟨Z541,Z5115,Z541,Z541⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2507 113),Z3978⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5403 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1819,(R u56 Z2746 56),(R Z4294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4402 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,Z5509,Z960,Z960⟩,Z1847,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z255,Z4800,Z255,Z255⟩,⟨(R u88 Z1178 88),(R (R Z7021 u64 64) u128 128),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u56 Z2049 56),Z3385⟩,⟨⟨(R u1 Z420 1),(R Z4980 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,(R (R Z7732 u64 64) u128 128),Z1409,Z1409⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3674⟩,⟨⟨Z573,Z5194,Z573,Z573⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2550 113),Z4060⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4518 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5572 u112 112),Z999,Z999⟩,(R u109 (R u103 Z1899 103) 109),(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z285,(R Z4833 u112 112),Z285,Z285⟩,⟨(R u29 Z1255 29),(R (R Z7382 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u42 Z2157 42),Z3465⟩,⟨⟨(R u42 Z477 42),(R Z5042 u112 112),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1427,Z2329,Z3758⟩,⟨⟨(R Z617 u80 80),(R Z5230 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2591 49),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4676 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z5667 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1954,(R u60 Z3068 60)⟩,⟨⟨Z314,Z4908,Z314,Z314⟩,⟨Z1329,(R (R Z7439 u16 16) u80 80),Z1329,Z1329⟩,Z2219,Z3536⟩,⟨⟨Z512,(R Z5091 u96 96),Z512,Z512⟩,(R u29 Z1469 29),(R u63 (R u45 Z2398 45) 63),Z3860⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5322 u112 112),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1786 u39 39),(R u56 Z2647 56),Z4218⟩⟩,⟨⟨⟨Z176,Z4758,Z176,Z176⟩,⟨(R Z1121 u24 24),(R (R Z6838 u64 64) u128 128),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u103 Z2022 103),Z3317⟩,⟨⟨(R u103 Z344 103),Z4939,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1374,(R (R Z7462 u16 16) u80 80),Z1374,Z1374⟩,Z2247,Z3616⟩,⟨⟨Z545,Z5121,Z545,Z545⟩,(R u29 Z1505 29),(R u113 Z2512 113),Z3990⟩,⟨⟨Z904,(R Z5426 u112 112),Z904,Z904⟩,Z1824,(R u126 Z2777 126),(R Z4326 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4349 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z920,(R Z5438 u112 112),Z920,Z920⟩,Z1830,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨Z185,Z4770,Z185,Z185⟩,⟨(R u88 Z1135 88),Z6849,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u103 Z2027 103),Z3325⟩,⟨⟨Z366,(R Z4955 u96 96),Z366,Z366⟩,⟨Z1383,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z1383,Z1383⟩,(R u42 Z2253 42),Z3633⟩,⟨⟨Z551,(R Z5133 u112 112),Z551,Z551⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2517 113),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4429,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5516 u112 112),Z979,Z979⟩,Z1861,(R u113 Z2928 113)⟩,⟨⟨Z264,(R Z4808 u112 112),Z264,Z264⟩,⟨Z1200,(R (R Z7195 u16 16) u80 80),Z1200,Z1200⟩,Z2069,Z3427⟩,⟨⟨(R u65 Z447 65),(R Z4991 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z7748,Z1414,Z1414⟩,(R u45 Z2302 45),Z3710⟩,⟨⟨(R Z591 u16 16),Z5209,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u93 Z1591 93),(R u113 Z2555 113),Z4084⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4534 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),(R Z5598 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1927,Z3041⟩,⟨⟨Z290,(R Z4850 u96 96),Z290,Z290⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u42 Z2162 42),Z3498⟩,⟨⟨Z491,(R Z5062 u96 96),Z491,Z491⟩,(R u60 Z1432 60),(R u45 (R u42 Z2336 42) 45),Z3763⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5247 u96 96),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1712,(R u113 Z2612 113),(R Z4170 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4738,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1968,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z328,Z4915,Z328,Z328⟩,⟨Z1349,(R (R Z7447 u16 16) u80 80),Z1349,Z1349⟩,Z2230,Z3566⟩,⟨⟨Z522,Z5102,Z522,Z522⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z2457 u16 16),Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u103 Z1796 103),(R Z2678 u124 124),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4369,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5449 u112 112),Z932,Z932⟩,Z1834,(R u103 Z2832 103)⟩,⟨⟨Z193,Z4775,Z193,Z193⟩,⟨Z1161,Z6863,Z1161,Z1161⟩,Z2041,Z3337⟩,⟨⟨(R u88 Z385 88),Z4966,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1391,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z1391,Z1391⟩,(R u42 Z2257 42),Z3647⟩,⟨⟨Z558,(R (R Z5143 u96 96) u112 112),Z558,Z558⟩,Z1553,Z2522,Z4025⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4452 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R Z5532 u96 96),Z984,Z984⟩,Z1865,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨Z269,Z4820,Z269,Z269⟩,⟨(R u88 Z1239 88),Z7265,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u45 (R u42 Z2089 42) 45),Z3454⟩,⟨⟨Z465,(R Z5003 u96 96),Z465,Z465⟩,⟨Z1419,(R (R Z7807 u64 64) u128 128),Z1419,Z1419⟩,(R u109 Z2313 109),Z3719⟩,⟨⟨Z601,Z5216,Z601,Z601⟩,(R (R Z1629 u16 16) u64 64),Z2575,Z4122⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1026 88),(R Z5612 u112 112),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1943,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z295,(R Z4863 u112 112),Z295,Z295⟩,⟨Z1309,(R (R Z7420 u16 16) u80 80),Z1309,Z1309⟩,Z2199,Z3506⟩,⟨⟨Z502,Z5074,Z502,Z502⟩,Z1447,(R u126 (R u109 Z2365 109) 126),Z3787⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5259 u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1735,(R u113 Z2616 113),Z4194⟩⟩,⟨⟨⟨Z156,Z4745,Z156,Z156⟩,⟨Z1101,(R Z5802 u112 112),Z1101,Z1101⟩,Z1974,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z334,Z4924,Z334,Z334⟩,⟨Z1356,(R (R Z7453 u16 16) u80 80),Z1356,Z1356⟩,Z2239,Z3589⟩,⟨⟨Z536,Z5106,Z536,Z536⟩,(R u93 Z1489 93),(R (R Z2461 u16 16) u64 64),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5368 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z1809 103),(R u113 Z2719 113),(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z5464,Z941,Z941⟩,Z1840,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z232 65),(R Z4788 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R Z6938 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u56 Z2046 56),Z3357⟩,⟨⟨(R Z401 u80 80),Z4973,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1400,(R (R Z7587 u64 64) u128 128),Z1400,Z1400⟩,(R u60 Z2261 60),Z3656⟩,⟨⟨Z567,(R Z5160 u112 112),Z567,Z567⟩,(R u63 (R u29 Z1557 29) 63),(R u49 Z2531 49),(R Z4031 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4495 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5546 u112 112),Z989,Z989⟩,Z1869,Z2999⟩,⟨⟨Z281,Z4828,Z281,Z281⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R Z7305 u16 16) u80 80),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,(R Z2133 u106 106),Z3460⟩,⟨⟨(R u42 Z472 42),(R Z5016 u112 112),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1424,(R u109 Z2319 109),Z3737⟩,⟨⟨(R Z613 u80 80),(R Z5224 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2588 49),Z4134⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4602 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1034 88),(R Z5654 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1948,(R u60 Z3060 60)⟩,⟨⟨Z303,Z4904,Z303,Z303⟩,⟨Z1323,(R (R Z7435 u16 16) u80 80),Z1323,Z1323⟩,Z2212,Z3530⟩,⟨⟨(R Z509 u106 106),Z5088,(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1464 u96 96) u124 124),(R u45 Z2386 45),Z3829⟩,⟨⟨Z724,Z5279,Z724,Z724⟩,(R Z1762 u106 106),(R u60 (R u56 Z2639 56) 60),(R Z4210 u96 96)⟩⟩,⟨⟨⟨Z163,Z4754,Z163,Z163⟩,⟨(R Z1117 u24 24),(R (R Z6790 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u103 Z2013 103),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z341 103),Z4928,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,(R (R Z7459 u16 16) u80 80),Z1360,Z1360⟩,(R u42 Z2243 42),Z3613⟩,⟨⟨Z542,(R Z5116 u96 96),Z542,Z542⟩,(R u29 Z1501 29),(R u113 Z2509 113),Z3980⟩,⟨⟨Z883,Z5418,Z883,Z883⟩,Z1820,(R u56 Z2750 56),(R Z4296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4404 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R Z5510 u96 96),Z962,Z962⟩,Z1855,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z256,(R Z4802 u96 96),Z256,Z256⟩,⟨(R u88 Z1179 88),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u56 Z2050 56),Z3393⟩,⟨⟨(R u65 Z434 65),Z4981,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z7734,Z1410,Z1410⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3675⟩,⟨⟨Z575,Z5196,Z575,Z575⟩,(R u29 Z1567 29),(R u113 Z2551 113),Z4065⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4520 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R Z5587 u96 96),Z1005,Z1005⟩,(R u109 Z1906 109),(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z286,(R Z4838 u96 96),Z286,Z286⟩,⟨Z1278,(R (R Z7398 u16 16) u80 80),Z1278,Z1278⟩,(R u42 Z2158 42),Z3467⟩,⟨⟨(R u42 Z478 42),Z5058,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u60 Z1428 60),(R u45 (R u42 Z2330 42) 45),Z3759⟩,⟨⟨Z671,(R Z5236 u96 96),Z671,Z671⟩,(R u113 (R u65 Z1695 65) 113),Z2600,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1050 29),(R Z5675 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1957,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z317,Z4909,Z317,Z317⟩,⟨Z1330,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1330,Z1330⟩,Z2220,Z3540⟩,⟨⟨Z513,Z5092,Z513,Z513⟩,(R u29 Z1470 29),(R u109 (R u103 Z2419 103) 109),Z3861⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5334,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1787 u39 39),(R u60 Z2648 60),Z4220⟩⟩,⟨⟨⟨Z178,Z4759,Z178,Z178⟩,⟨(R u88 Z1124 88),Z6839,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u103 Z2023 103),Z3319⟩,⟨⟨(R u103 Z345 103),(R Z4941 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1375,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z1375,Z1375⟩,(R u60 Z2248 60),Z3617⟩,⟨⟨Z546,(R Z5122 u112 112),Z546,Z546⟩,(R u29 Z1506 29),(R u113 Z2513 113),Z3994⟩,⟨⟨Z905,(R Z5432 u96 96),Z905,Z905⟩,Z1825,(R u126 Z2778 126),(R Z4328 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z5443 u96 96),Z923,Z923⟩,Z1831,(R u56 Z2794 56)⟩,⟨⟨Z186,Z4771,Z186,Z186⟩,⟨(R u88 Z1137 88),Z6850,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u103 Z2028 103),Z3327⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4957,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1388,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z1388,Z1388⟩,(R u60 (R u42 Z2254 42) 60),Z3642⟩,⟨⟨Z555,(R Z5138 u96 96),Z555,Z555⟩,(R u93 Z1534 93),(R u113 Z2518 113),Z4012⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4445,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5521 u96 96),Z980,Z980⟩,Z1862,(R Z2942 u125 125)⟩,⟨⟨Z265,Z4813,Z265,Z265⟩,⟨(R u88 Z1228 88),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R (R Z2082 u112 112) u120 120),Z3434⟩,⟨⟨(R Z455 u77 77),Z4993,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1416,(R (R Z7758 u64 64) u128 128),Z1416,Z1416⟩,(R u45 Z2303 45),Z3713⟩,⟨⟨Z593,Z5210,Z593,Z593⟩,(R u93 Z1593 93),(R u113 Z2556 113),Z4100⟩⟩,⟨⟨⟨Z87,(R (R Z4535 u96 96) u112 112),Z87,Z87⟩,⟨(R u88 Z1016 88),(R Z5599 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1930,Z3045⟩,⟨⟨Z291,(R Z4853 u96 96),Z291,Z291⟩,⟨(R u93 Z1293 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2189,Z3500⟩,⟨⟨Z496,Z5064,Z496,Z496⟩,(R u60 Z1433 60),(R u45 Z2338 45),Z3764⟩,⟨⟨Z714,Z5249,Z714,Z714⟩,(R u42 Z1723 42),(R u113 Z2613 113),(R Z4171 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1969,(R u126 Z3202 126)⟩,⟨⟨(R u103 Z330 103),(R Z4916 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,(R (R Z7450 u16 16) u80 80),Z1353,Z1353⟩,Z2236,Z3572⟩,⟨⟨Z524,Z5103,Z524,Z524⟩,(R u93 Z1484 93),(R (R Z2458 u16 16) u64 64),Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5358 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u103 Z1797 103),(R u113 Z2708 113),Z4257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4377 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z5455 u96 96),Z933,Z933⟩,Z1837,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u1 Z195 1),Z4778,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z6873 u64 64) u128 128),Z1167,Z1167⟩,(R u56 Z2042 56),Z3339⟩,⟨⟨(R u88 Z391 88),Z4967,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z1392,Z1392⟩,(R u60 (R u42 Z2258 42) 60),Z3649⟩,⟨⟨Z560,Z5148,Z560,Z560⟩,(R u29 Z1554 29),(R u49 Z2523 49),Z4026⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4470 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5533 u96 96),Z985,Z985⟩,Z1866,(R u126 Z2979 126)⟩,⟨⟨Z275,(R Z4821 u112 112),Z275,Z275⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z7277 u64 64) u128 128),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,(R u45 (R u42 Z2090 42) 45),Z3455⟩,⟨⟨(R u42 Z466 42),(R Z5006 u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u60 Z1420 60),(R (R Z7829 u64 64) u128 128),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2314 109),Z3722⟩,⟨⟨Z606,(R Z5217 u112 112),Z606,Z606⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2578 49),Z4124⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4571 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1028 88),(R Z5620 u112 112),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1945,(R Z3049 u124 124)⟩,⟨⟨Z296,Z4870,Z296,Z296⟩,⟨Z1316,(R (R Z7421 u16 16) u80 80),Z1316,Z1316⟩,Z2209,Z3512⟩,⟨⟨Z506,(R Z5077 u96 96),Z506,Z506⟩,Z1453,Z2382,Z3823⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5262 u96 96),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1751,(R u113 Z2617 113),Z4196⟩⟩,⟨⟨⟨Z158,(R Z4746 u112 112),Z158,Z158⟩,⟨Z1102,(R (R Z6716 u16 16) u80 80),Z1102,Z1102⟩,Z1975,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u103 Z335 103),Z4925,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1357,(R (R Z7454 u16 16) u80 80),Z1357,Z1357⟩,Z2240,Z3591⟩,⟨⟨Z537,Z5109,Z537,Z537⟩,(R u93 Z1490 93),(R u49 Z2505 49),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5377 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1815,Z2734,(R Z4272 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,(R Z5476 u112 112),Z954,Z954⟩,Z1843,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z244 u77 77),Z4793,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u88 Z1175 88),(R (R Z6940 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u56 Z2047 56),Z3359⟩,⟨⟨Z406,(R Z4974 u112 112),Z406,Z406⟩,⟨Z1407,Z7716,Z1407,Z1407⟩,Z2277,Z3671⟩,⟨⟨Z568,(R Z5178 u112 112),Z568,Z568⟩,(R u29 Z1564 29),(R u49 Z2532 49),(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4496 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5553,Z992,Z992⟩,Z1871,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z282,Z4829,Z282,Z282⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,(R u42 Z2145 42),Z3462⟩,⟨⟨(R u42 Z475 42),Z5023,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1425,(R u109 Z2322 109),Z3739⟩,⟨⟨(R Z614 u80 80),Z5226,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2589 49),Z4142⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4603 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1039,(R Z5657 u96 96),Z1039,Z1039⟩,Z1949,(R u60 Z3061 60)⟩,⟨⟨Z305,Z4906,Z305,Z305⟩,⟨Z1327,(R (R Z7436 u16 16) u80 80),Z1327,Z1327⟩,Z2214,Z3531⟩,⟨⟨(R Z510 u106 106),Z5089,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1465 u96 96) u124 124),(R u63 (R u45 Z2394 45) 63),Z3830⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5280 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1763 u106 106),(R u60 (R u56 Z2645 56) 60),(R Z4212 u96 96)⟩⟩,⟨⟨⟨Z164,Z4755,Z164,Z164⟩,⟨(R Z1118 u24 24),(R (R Z6791 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u103 Z2016 103),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z342 103),Z4931,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1363,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z1363,Z1363⟩,(R u60 (R u42 Z2245 42) 60),Z3614⟩,⟨⟨Z543,Z5117,Z543,Z543⟩,(R u29 Z1502 29),(R u113 Z2510 113),Z3982⟩,⟨⟨Z894,Z5419,Z894,Z894⟩,Z1821,(R u126 Z2768 126),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4425 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5511,Z967,Z967⟩,Z1858,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z261,Z4803,Z261,Z261⟩,⟨(R u88 Z1183 88),(R (R Z7157 u64 64) u128 128),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u103 Z2057 103),Z3395⟩,⟨⟨(R u65 Z440 65),Z4982,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z7735,Z1411,Z1411⟩,(R u45 Z2297 45),Z3679⟩,⟨⟨Z580,(R Z5197 u96 96),Z580,Z580⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2552 113),Z4072⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4529 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5589,Z1009,Z1009⟩,(R u109 (R u103 Z1912 103) 109),(R u60 Z3008 60)⟩,⟨⟨Z287,Z4843,Z287,Z287⟩,⟨(R u93 Z1281 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u42 Z2159 42),Z3488⟩,⟨⟨(R u42 Z479 42),Z5059,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u60 Z1429 60),(R u45 Z2331 45),Z3760⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5237,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2602 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4734,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R Z5693 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1960,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z323 u39 39),(R Z4910 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,(R (R Z7444 u16 16) u80 80),Z1337,Z1337⟩,Z2222,Z3542⟩,⟨⟨Z517,Z5093,Z517,Z517⟩,(R u29 Z1473 29),(R u109 Z2421 109),Z3866⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5335 u112 112),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1788 u39 39),Z2664,Z4232⟩⟩,⟨⟨⟨Z181,Z4762,Z181,Z181⟩,⟨(R u88 Z1125 88),Z6841,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u103 Z2024 103),Z3320⟩,⟨⟨(R u103 Z346 103),(R Z4947 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1376,(R (R Z7468 u16 16) u80 80),Z1376,Z1376⟩,Z2249,Z3618⟩,⟨⟨Z547,(R Z5127 u96 96),Z547,Z547⟩,(R u29 Z1508 29),(R u113 Z2514 113),Z4002⟩,⟨⟨Z906,Z5433,Z906,Z906⟩,Z1826,(R u126 Z2780 126),Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4351 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5445,Z926,Z926⟩,Z1832,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z187,Z4772,Z187,Z187⟩,⟨Z1146,(R (R Z6855 u64 64) u128 128),Z1146,Z1146⟩,(R u103 Z2029 103),Z3333⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4960,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1389,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z1389,Z1389⟩,(R u42 Z2255 42),Z3644⟩,⟨⟨Z556,(R Z5139 u96 96),Z556,Z556⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2519 113),Z4014⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4450 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5526,Z982,Z982⟩,Z1863,Z2946⟩,⟨⟨Z266,(R Z4815 u96 96),Z266,Z266⟩,⟨(R u88 Z1230 88),Z7241,(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2083,Z3451⟩,⟨⟨Z459,Z4996,Z459,Z459⟩,⟨(R u60 Z1417 60),Z7776,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2306 45),Z3715⟩,⟨⟨Z595,(R Z5211 u96 96),Z595,Z595⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2557 113),(R Z4103 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4536 u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1021 88),(R Z5602 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1931,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z293,(R (R Z4854 u96 96) u112 112),Z293,Z293⟩,⟨Z1304,(R (R Z7415 u16 16) u80 80),Z1304,Z1304⟩,Z2197,Z3503⟩,⟨⟨Z497,Z5067,Z497,Z497⟩,Z1441,(R u126 (R u109 Z2363 109) 126),Z3773⟩,⟨⟨Z715,(R Z5253 u112 112),Z715,Z715⟩,(R u42 Z1729 42),(R u113 Z2614 113),(R Z4172 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4740 u96 96),Z141,Z141⟩,⟨Z1091,(R Z5756 u112 112),Z1091,Z1091⟩,Z1971,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z331,Z4922,Z331,Z331⟩,⟨Z1354,(R (R Z7451 u16 16) u80 80),Z1354,Z1354⟩,Z2237,Z3574⟩,⟨⟨Z531,(R Z5104 u96 96),Z531,Z531⟩,(R u93 Z1485 93),(R (R Z2459 u16 16) u64 64),Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5364 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1800,(R u113 Z2713 113),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4378 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5458 u96 96),Z934,Z934⟩,Z1838,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z221 65),(R Z4779 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),(R (R Z6932 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u56 Z2044 56),Z3351⟩,⟨⟨(R u88 Z395 88),(R Z4968 u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1393,(R (R Z7551 u64 64) u128 128),Z1393,Z1393⟩,(R u60 Z2259 60),Z3651⟩,⟨⟨Z562,(R Z5152 u112 112),Z562,Z562⟩,(R u29 Z1555 29),(R u49 Z2525 49),Z4028⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4472 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5536 u96 96),Z986,Z986⟩,Z1867,(R u126 Z2990 126)⟩,⟨⟨Z276,Z4826,Z276,Z276⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R Z7298 u16 16) u80 80),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,(R u109 Z2121 109),Z3456⟩,⟨⟨(R u42 Z469 42),(R (R Z5007 u96 96) u112 112),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u60 Z1422 60),(R (R Z7832 u64 64) u128 128),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2315 109),Z3733⟩,⟨⟨Z611,Z5222,Z611,Z611⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2579 49),Z4126⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4572 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),(R Z5638 u112 112),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1946,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z298,(R Z4871 u112 112),Z298,Z298⟩,⟨Z1321,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z1321,Z1321⟩,Z2210,Z3527⟩,⟨⟨(R Z507 u106 106),Z5082,(R Z507 u106 106),(R Z507 u106 106)⟩,(R (R Z1461 u96 96) u124 124),(R u45 Z2383 45),Z3826⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5263 u96 96) u112 112),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R Z1759 u106 106),Z2628,Z4198⟩⟩,⟨⟨⟨Z159,Z4751,Z159,Z159⟩,⟨Z1114,(R (R Z6782 u16 16) u80 80),Z1114,Z1114⟩,(R u103 Z2004 103),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z336 103),(R Z4926 u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,(R (R Z7455 u16 16) u80 80),Z1358,Z1358⟩,Z2241,Z3594⟩,⟨⟨Z539,(R Z5110 u112 112),Z539,Z539⟩,(R u93 Z1493 93),(R u113 Z2506 113),Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5385 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1818,(R u56 Z2737 56),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4401 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,(R Z5494 u112 112),Z959,Z959⟩,Z1844,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z247,(R Z4794 u112 112),Z247,Z247⟩,⟨(R u88 Z1177 88),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2048,Z3373⟩,⟨⟨(R u1 Z408 1),Z4979,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R (R Z7717 u64 64) u128 128),Z1408,Z1408⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3672⟩,⟨⟨Z569,Z5193,Z569,Z569⟩,(R u29 Z1565 29),(R u113 Z2549 113),Z4052⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R Z5554 u112 112),Z993,Z993⟩,(R u45 Z1880 45),(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z284,Z4832,Z284,Z284⟩,⟨Z1254,(R (R Z7352 u64 64) u128 128),Z1254,Z1254⟩,(R u42 Z2156 42),Z3463⟩,⟨⟨Z476,(R Z5024 u112 112),Z476,Z476⟩,(R u60 Z1426 60),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3756⟩,⟨⟨(R Z616 u80 80),Z5229,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2590 49),(R Z4145 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4675 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5658 u96 96) u112 112),Z1042,Z1042⟩,Z1950,(R u60 Z3062 60)⟩,⟨⟨Z308,Z4907,Z308,Z308⟩,⟨Z1328,(R (R Z7438 u16 16) u80 80),Z1328,Z1328⟩,Z2217,Z3534⟩,⟨⟨(R Z511 u106 106),Z5090,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u29 Z1468 29),(R u45 Z2395 45),Z3854⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5298 u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1765,(R u60 (R u56 Z2646 56) 60),Z4216⟩⟩,⟨⟨⟨Z165,(R Z4757 u96 96),Z165,Z165⟩,⟨(R Z1119 u24 24),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u103 Z2021 103),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z343,(R Z4932 u112 112),Z343,Z343⟩,⟨Z1370,(R (R Z7461 u16 16) u80 80),Z1370,Z1370⟩,(R u42 Z2246 42),Z3615⟩,⟨⟨Z544,Z5118,Z544,Z544⟩,(R u29 Z1503 29),(R u113 Z2511 113),Z3984⟩,⟨⟨Z900,(R Z5420 u96 96),Z900,Z900⟩,Z1822,(R u126 Z2769 126),Z4321⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4426 u96 96),Z35,Z35⟩,⟨Z970,Z5512,Z970,Z970⟩,Z1859,(R u113 Z2921 113)⟩,⟨⟨Z262,Z4804,Z262,Z262⟩,⟨(R u88 Z1184 88),(R (R Z7191 u16 16) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u103 Z2060 103),Z3399⟩,⟨⟨(R u65 Z441 65),Z4985,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z7738,Z1412,Z1412⟩,(R u45 Z2298 45),Z3707⟩,⟨⟨Z581,(R Z5203 u112 112),Z581,Z581⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2553 113),(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4532 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),Z5592,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1924,(R u60 Z3009 60)⟩,⟨⟨Z288,(R Z4844 u112 112),Z288,Z288⟩,⟨(R u93 Z1286 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u42 Z2160 42),Z3489⟩,⟨⟨Z486,Z5060,Z486,Z486⟩,Z1430,(R u45 Z2333 45),Z3761⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5241,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2603 113),Z4154⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R (R Z5712 u96 96) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1962,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z324 u39 39),Z4911,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1343,(R (R Z7445 u16 16) u80 80),Z1343,Z1343⟩,Z2223,Z3555⟩,⟨⟨Z518,Z5096,Z518,Z518⟩,(R u29 Z1474 29),(R u109 (R u103 Z2423 103) 109),Z3868⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5341 u96 96),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1789,(R (R Z2675 u120 120) u124 124),(R Z4235 u112 112)⟩⟩,⟨⟨⟨Z182,(R Z4763 u112 112),Z182,Z182⟩,⟨(R u88 Z1133 88),Z6842,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u103 Z2025 103),Z3321⟩,⟨⟨Z353,Z4952,Z353,Z353⟩,⟨Z1380,(R (R Z7472 u16 16) u80 80),Z1380,Z1380⟩,(R u60 Z2250 60),Z3619⟩,⟨⟨Z548,Z5129,Z548,Z548⟩,(R u93 Z1531 93),(R u113 Z2515 113),(R Z4005 u96 96)⟩,⟨⟨Z907,Z5434,Z907,Z907⟩,Z1827,(R Z2783 u120 120),Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21440 ok21440)
