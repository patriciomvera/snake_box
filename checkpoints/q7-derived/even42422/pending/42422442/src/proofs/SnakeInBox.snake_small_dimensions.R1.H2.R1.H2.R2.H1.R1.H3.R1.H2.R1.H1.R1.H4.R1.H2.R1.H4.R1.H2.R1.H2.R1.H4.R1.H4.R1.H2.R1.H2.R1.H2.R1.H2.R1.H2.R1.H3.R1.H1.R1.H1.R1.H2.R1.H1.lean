import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1135024762163740700) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845983428) (lf 792724804284579878) (lf 127557845983428) (lf 127557845983428)) (node (lf 9298226494919463764140) (lf 1153052356423565332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9740205143286557491204) (lf 131952334995484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679371776148) (lf 1130534361507938372) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679))) (node (node (lf 96766755176584) (lf 105562780467228) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076626847213796245654) (lf 698134917183275016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 8707493781512778776584) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 96762392526896) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 119307280507017) (lf 8855355973274968883224) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 1130493675953225742) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 6051198666989325418510) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 1062968266563715142) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 117659421818926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1130537658029604902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 8560081966206000955414) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 8265006131814288850990) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917878962176150) (lf 138005084799046) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986913337) (lf 1153029267752779812) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147925139) (lf 918828891647868972) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897460) (lf 85221278613512) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 7969876220142187741192) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 882806687403638840) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635397134) (lf 15033171996) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 565315) (lf 1130511268542185492) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153011674090078222) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 1108015258624950352) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 1335440) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221931) (lf 112163071557696) (lf 131403519221931) (lf 131403519221931)) (node (lf 15973564558) (lf 1062946279485440048) (lf 15973564558) (lf 15973564558)) (node (lf 13577312604388730732592) (lf 1044917583902015510) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 95117487743115) (lf 1135001675037114412) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973625493) (lf 9371954894725486215220) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 17181139024) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 8560262117887677497380) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 698139315498287116) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 9076842994153359736840) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244303) (lf 9003074058645175894072) (lf 3244303) (lf 3244303))) (node (node (lf 1466531) (lf 1008901980485435420) (lf 1466531) (lf 1466531)) (node (lf 13758931077) (lf 85222218055702) (lf 13758931077) (lf 13758931077)) (node (lf 1080992019110461640) (lf 8560262105793049591822) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 864780748853870616) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 1130531062167699512) (lf 1990867) (lf 1990867)) (node (lf 16443662547) (lf 8560036937906308562980) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387275) (lf 1080987068958376032) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 8265105225299742343240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1108013062084804712) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 792724799251415078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31337759301641) (lf 7084333434206809341976) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 137998105182220) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 7969732107153134878732) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098986069003206724) (lf 3227941) (lf 3227941))) (node (node (lf 819750800901554310) (lf 1135007169977434140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1130511269615927332) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 8560117993903508357140) (lf 68726792233005) (lf 68726792233005)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 1144046255204073500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127557845983368) (lf 1130511269750145062) (lf 127557845983368) (lf 127557845983368)) (node (lf 110621361578709332567834670) (lf 6789140491931134230550) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 110510650499207) (lf 11544059948) (lf 110510650499207) (lf 110510650499207)) (node (lf 1080969475564863632) (lf 8265060173910305767468) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1098999269854576788) (lf 140750642962500) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69826975031351) (lf 7969822192339821985828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 131951059927068) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 698140414741495816) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 8707529810309797806088) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124345056) (lf 1071953475720052784) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 119309428007061) (lf 9298122867041077215256) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543153) (lf 85221681184782) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901)) (node (lf 3309873) (lf 1099005860212703302) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 100067638165556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 828759098861748272) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 8560117995003019984918) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 8855401021365870575662) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 17181925446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852597337) (lf 1062939679261245476) (lf 7852597337) (lf 7852597337))) (node (node (lf 12147925125) (lf 1008923973939626070) (lf 12147925125) (lf 12147925125)) (node (lf 105565532881048) (lf 1044920334828765192) (lf 105565532881048) (lf 105565532881048)) (node (lf 2089183) (lf 972852292208869384) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 101160439038008) (lf 3178761) (lf 3178761))) (node (node (lf 532505) (lf 783720896249823260) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 137998642053140) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 828740402130911246) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 100066498052150) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155279) (lf 112163608428616) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395977) (lf 1130537658700693552) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 8560262110191096102934) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112709673787525) (lf 1080962877555081268) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 8265060179407863906358) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 1062968269717995608) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 9076770951952484466724) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963870386017198226) (lf 112160387203096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1400987) (lf 1130493675819008012) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 1153052358839484472) (lf 3293461) (lf 3293461))) (node (node (lf 10773348927598900822020) (lf 864790088797028380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736542807803314182) (lf 1130522263792844822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 8559964871516177481748) (lf 1925227) (lf 1925227)) (lf 3211601))) (node (node (node (lf 4765048839) (lf 1080953530968047640) (lf 4765048839) (lf 4765048839)) (node (lf 1369155862660497452) (lf 139653010145376) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564352197) (lf 1130537659237564472) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056519836713138) (lf 9076545771971115532324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 783709907710230552) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 9298167931624653324364) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1099008061853302892) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 91264834388006) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825410069) (lf 7379508360984463310872) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 1062934733606715404) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 9076536751577721241612) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 1080969471201902620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 137999715794980) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 8707745989688981749780) (lf 130307900154029) (lf 130307900154029)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 109962706092076) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 137999850012710) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 7969732112650693017622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 110511187370117) (lf 12215148598) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170899) (lf 8855446056262632734764) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 118757658394694) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365782) (lf 882795691616272420) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15944596496403) (lf 11678122030) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543157) (lf 1130494775062216712) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 747672310303211528) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 9076843016143592292400) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 972878684850667668) (lf 11543085084) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197728433) (lf 140754333843470) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 738668408912248846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 1062968266563715152) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 138550545711156) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 96767425691696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 8707745990788493377558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24740957888523) (lf 17046986878) (lf 24740957888523) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 8264961099116549947444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 138004279394384) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 140748494782500) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5838675991) (lf 810731499300290584) (lf 5838675991) (lf 5838675991)) (node (lf 1564861) (lf 1071941932593037320) (lf 1564861) (lf 1564861)) (node (lf 6510288977) (lf 972852292208951304) (lf 6510288977) (lf 6510288977)) (node (lf 3293449) (lf 1098979471933358136) (lf 3293449) (lf 3293449))) (node (node (lf 6509797401) (lf 1008900880973791260) (lf 6509797401) (lf 6509797401)) (node (lf 97926681079912863791333380) (lf 1062934734143586324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8560172033800502018062) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1153056760375722092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 131952335257712) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 138551887888456) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078755400) (lf 882806692436803640) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347121) (lf 9076861016248450646038) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 918813498284261508) (lf 918841539252813888) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 9372026953419035902006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 1130538760896692312) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852565098911132447113276) (lf 9003056033251550101540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1130500272888872972) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 675616914617319436) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 1044942872669372484) (lf 3490077) (lf 3490077))) (node (node (lf 1026915284114751620) (lf 1080962874132037660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1130538756467507222) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 6789140490831622602772) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 98966985670684) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 7527055302971760164908) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482329) (lf 138001863196740) (lf 16443482329) (lf 16443482329)) (node (lf 16443662517) (lf 792723699068698660) (lf 16443662517) (lf 16443662517))) (node (node (lf 97316511015053) (lf 918817896531591192) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107859607) (lf 9298167937122211463254) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 140754334613612) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 8560118009296671146032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410057) (lf 9371756720948718764056) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 1098963530625744908) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 882782497476739084) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 118753162035270) (lf 3309863) (lf 3309863))) (node (node (lf 11611234443) (lf 1008916274136809500) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 1062939682415673380) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091565) (lf 1044916484390387732) (lf 139104396091565) (lf 139104396091565)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1062940781927301158) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 9002749780780306956310) (lf 17114718443) (lf 17114718443))) (node (node (lf 900799099506311300) (lf 13423370312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 9372080991117006307372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 129752774836294) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050110474928310) (lf 8707745998485074772004) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10182836929063844724740) (lf 13691387980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 882790748243132424) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604055) (lf 8560117987306438590472) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1153052358302613552) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 12885426204) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 792718756500865044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 8707601871202370748430) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 1099005860212703312) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 89620399390744) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 972874286937866288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129454063665) (lf 1062931982679851030) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652997285959254020) (lf 918841537910636588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025331) (lf 8265042163909842763828) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973286937) (lf 134150821412944) (lf 5973286937) (lf 5973286937)) (node (lf 1693417238545760312) (lf 1071946878650286116) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 100615582834835) (lf 963853888912588824) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 1107970729612066824) (lf 2056381) (lf 2056381)) (node (lf 123709958095064) (lf 1107960283043332104) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 1062950674377605176) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 864786790262095900) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 140754333892628) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960349040712) (lf 1098956382189174798) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 107212584484888) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 131955086458956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271053890756680) (lf 138001057972280) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1153054011731837104) (lf 7231871364596804927524) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 918828891648401540) (lf 918844288233209928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 8855446067257749012544) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 1071984265065775208) (lf 1007699) (lf 1007699)) (node (lf 9445872513900345000124) (lf 9076861023945032040484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945346069) (lf 7527046284777389129752) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 1130511268005314572) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 6789140486433576091660) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 972885277557784644) (lf 3490079) (lf 3490079))) (node (node (lf 10847144907794593103878) (lf 918834384642424860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 792723704772952100) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478797) (lf 7969732111551181389844) (lf 68726792478797) (lf 68726792478797)) (lf 3277145))) (node (node (node (lf 1122313) (lf 112163272884252) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 8264952087519248678956) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443449493) (lf 1044942876092203076) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 79724123619464) (lf 1179676) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 9372081019704308629600) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 1130538762775740532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002337) (lf 882802288686039088) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 140747891376140) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1044912086343876620) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 134148203872326) (lf 3457325) (lf 3457325))) (node (node (lf 1417261) (lf 1080976068271767580) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1130537657895387172) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167116) (lf 8707836061681529323540) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1080987063388209180) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746287240) (lf 1130500274633703462) (lf 118760746287240) (lf 118760746287240)) (node (lf 9298240007367613317292) (lf 1153055654958497812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1188989885655097350) (lf 131954482479132) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1080969475564880044) (lf 7527172396562072010796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269854691476) (lf 1098986071620747332) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 109960827043868) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1130480481410842632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 6789068426640514777096) (lf 6241755165) (lf 6241755165)) (node (lf 141304224686273) (lf 1062946276331012144) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 119309428007063) (lf 9298077831044803428376) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325167) (lf 1130504671069667342) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 666610815545278478) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 1098997064119550022) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 123156980039726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 1107976778201088038) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017710) (lf 9076590800270807924758) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1006739467) (lf 14362894422) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 8265060175009817395246) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 135250333057094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 90165322760228) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516071190661) (lf 1008900884195442732) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 137997836746760) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114603743) (lf 8560172030501967134728) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 237593) (lf 16107044892) (lf 237593) (lf 237593)) (node (lf 581699) (lf 85222083837972) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 747675608838094862) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 8707908156658962727000) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 1597584) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155303) (lf 123158187999296) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783528078) (lf 1130533260654116912) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107241) (lf 1062931982679932950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112709673787531) (lf 1135014320024813612) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025317) (lf 8265006136212335362102) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 17181925456) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 8707836070477622345764) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 1130484879725854732) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 9076861008551869251592) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 9076861034940148318264) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 1080959575597105180) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 137998776188950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 9076861011850404134926) (lf 128108541542600) (lf 128108541542600)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 139652339056726) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 1062950677531951160) (lf 1728659) (lf 1728659)) (node (lf 16577880275) (lf 8707610890496253411364) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 1135039060579942512) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 8855446071655795523656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 828753596270444582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346057) (lf 7895990173451506008088) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123837) (lf 972862741059141644) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 8560027917512914272268) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1107993268392165444) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981531652258) (lf 918839882200645660) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 90170355925028) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 8707691946493453205524) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1144052852273938460) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296242312) (lf 91269867552806) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503521126143666995246) (lf 7231862349700968775702) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110511187370119) (lf 13087637548) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 8855355984270085161004) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 140754334285892) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 8560118002699601379364) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 138548129792028) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 738675560167014408) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 8707538817509052563464) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124345024) (lf 8560262124484747264048) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 119309428007049) (lf 9371954879332323426328) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744825) (lf 137998239318030) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 6493992582353198022670) (lf 16443547845) (lf 16443547845)) (node (lf 3326257) (lf 1108013059601662022) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1130504673351368752) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946225) (lf 882787995034877974) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 9371954891426951331886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 118757658394704) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 1071946878650204196) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 1080987065535823968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 1130531058946473992) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 1044909887320539144) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 972878680487936056) (lf 3211529) (lf 3211529))) (node (node (lf 794649) (lf 810742494416699420) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 1130522263658627092) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 8560117990604973473806) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 105564056191040) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 117661166649416) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 1107982275759226928) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 8707836062781040951318) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112711552868493) (lf 1135006073083625524) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936804533563976614036) (lf 8265105215404137693238) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 1130533263338471512) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 1153040262869221412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 1153055657374416952) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 900818886352863260) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1044920335768289302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939)) (lf 3244369))) (node (node (node (lf 9597689991) (lf 1335324) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333678124) (lf 138554572243056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443449555) (lf 1130538758749208632) (lf 16443449555) (lf 16443449555)) (node (lf 2007157) (lf 1153012775078117412) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 810731505474502680) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 9371954907919625748556) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (node (lf 141304358953183) (lf 1071947978161913894) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5972893717) (lf 8264952076524132401176) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 1130533258238197772) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 7231916387398939181068) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 9003056050843736145988) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 1135012667535654940) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1130522264732368932) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823949) (lf 1044916484390305812) (lf 132507057823949) (lf 132507057823949)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 1130522264866586662) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 8560027923010472411158) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187435657) (lf 12886237248) (lf 110511187435657) (lf 110511187435657)) (node (lf 16308936883) (lf 9298167914032467279916) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 138003205521478) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280365750) (lf 882795692287361060) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 29139004497941) (lf 12214992950) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 792718755695558664) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 792708306576998408) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 8781713125362212110384) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 11677319196) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197695665) (lf 738675560972320788) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 738668409583337486) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 1108004263508508752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 139650057355316) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 138000521019440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 82468741365782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42333143932939) (lf 17047249022) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 7379562419573154644020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401625) (lf 129752774836304) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862825528) (lf 972867685371740196) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832447000599) (lf 864774695634042904) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1130534357481406472) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1044909887320621064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 1107986671322316856) (lf 3326217) (lf 3326217))) (node (node (lf 6510092313) (lf 1080958476085461020) (lf 6510092313) (lf 6510092313)) (node (lf 11953940559313576148996) (lf 1130533258775068692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365787996326) (lf 78070694854670) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260741) (lf 1153056760509939822) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 131954482741360) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 139651399532616) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791060552) (lf 1130511270958104632) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419314353) (lf 1153052356557783062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7527046280383705464964) (lf 1008911880586788928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 8265042170506912530496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 140754334449752) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 9076843009546522525732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910037) (lf 139648178307096) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 828747552983023628) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 675616915288408076) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1062957271447289924) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1135006070465789980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 140754333909014) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 7231862348601457147924) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 100066497314844) (lf 11208351879) (lf 11208351879)) (node (lf 97318524526737) (lf 7895990184446622285868) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832836757) (lf 107762542051396) (lf 14832836757) (lf 14832836757)) (node (lf 16980549861) (lf 792723699739787300) (lf 16980549861) (lf 16980549861))) (node (node (lf 97316511015049) (lf 963853892805378072) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802102669479) (lf 9371954913417183887446) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1108016360619688046) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 8707691961886615994416) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893705) (lf 8264961083723387158552) (lf 5972893705) (lf 5972893705)) (node (lf 516143) (lf 1130537656284774412) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 882782498147827724) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 127550328799302) (lf 3326247) (lf 3326247))) (node (node (lf 11745452171) (lf 1080973869248479260) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 1130533259848810532) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057627309) (lf 1062930883168305172) (lf 132507057627309) (lf 132507057627309)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1130533259983028262) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 9076536757075279380502) (lf 16040943791) (lf 16040943791))) (node (node (lf 900803497552822404) (lf 13690830883) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 138004547862598) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372058511608756486326) (lf 8781532974780047196196) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10182836931263069331460) (lf 14362476630) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107974297) (lf 1130511267736879112) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 8707691939896383438856) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 1153055656837546032) (lf 3260675) (lf 3260675))) (node (node (lf 1946329101) (lf 13422362652) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151792) (lf 1130500273425743892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 8781388847497343172622) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 1108013059601662032) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 107212585435160) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 123157516910646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 1130522265537675312) (lf 16040681615) (lf 16040681615)) (node (lf 13577312605488510992464) (lf 1098960780235685910) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797112474035109892) (lf 1008900885470511148) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916265447589) (lf 8265060178308352278580) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438467608) (lf 138005084799056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 1098968476817162276) (lf 1024123) (lf 1024123))) (node (node (lf 118207768879251) (lf 1008889885857382424) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1130538755527983112) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 8560262102494514708488) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326221) (lf 1098979471933440056) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 900815587817930780) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 747682760361295894) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 972855590743834638) (lf 132506789404873) (lf 132506789404873)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 138552156323916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078755400) (lf 972878684984377400) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011597586608) (lf 747687702794911780) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1171471) (lf 1080976073842098252) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 9298167925027583557696) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844770111562) (lf 1130534363923857512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9445872513899808129212) (lf 9076897052742051069988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910025) (lf 8264916047727113371672) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 85221546967052) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891)) (node (lf 3244321) (lf 1044942872669454404) (lf 3244321) (lf 3244321))) (node (node (lf 10847144912192639614982) (lf 963870381587218460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1130500274499485732) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 8560027921910960783380) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))) (node (node (node (lf 1188963496369373188) (lf 117660831105052) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132504104607917) (lf 9297969755648862617644) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482261) (lf 1130531062973005892) (lf 16443482261) (lf 16443482261)) (node (lf 8523800691) (lf 8781442902787499622436) (lf 8523800691) (lf 8523800691))) (node (node (lf 792713258540826760) (lf 94567664025628) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7010591510958326464662) (lf 9372081028500401651824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 140754334679156) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 882802289357127728) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 101715094462613) (lf 8855301930079440338968) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 140754333827084) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1062926485121794060) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 135247849717830) (lf 3506477) (lf 3506477))) (node (node (lf 24741897609229) (lf 1135019264605519900) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 1130538757407031332) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007368016167084) (lf 8707908119275567382548) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651620) (lf 1144037459110920220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556839309448) (lf 1130504672680280102) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 1188989885655097348) (lf 138551552344092) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1080961229026328720) (lf 8855337969871575646252) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098997070428668052) (lf 1130537660042870852) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69826975260727) (lf 828752496087728164) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 112159850332188) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 698136016694919176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 666607517010395144) (lf 8389369885) (lf 8389369885)) (node (lf 141304224555201) (lf 1044931877553176624) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094446217) (lf 8265105198911463276568) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019871287656622) (lf 882790748645785614) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443613413) (lf 8559955861018387841038) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 1108004263508508742) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 138550143057966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1130538757541249062) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 828744799506333718) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 8855355985369596788782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270019068054) (lf 138005219033158) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986815033) (lf 972867685371658276) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268876933) (lf 1008911879311720512) (lf 10268876933) (lf 10268876933)) (node (lf 101717040857240) (lf 972862740790706184) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827031) (lf 8707745983091911983112) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 8707746009480191049784) (lf 3482023) (lf 3482023))) (node (node (lf 532509) (lf 16912449564) (lf 532509) (lf 532509)) (node (lf 1614019) (lf 137998641971220) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 792711605111881742) (lf 6912794663) (lf 6912794663)) (node (lf 3473723) (lf 9076843038133824847960) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 95668451541038) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 131954281152576) (lf 97318524477583) (lf 97318524477583)) (node (lf 15973728398) (lf 1130534360165761072) (lf 15973728398) (lf 15973728398)) (node (lf 141303419363565) (lf 1098960780235767830) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552835723) (lf 819754099167117364) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 8855337975369133785142) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 1044953871208480856) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056427) (lf 8781623046772594769956) (lf 2056427) (lf 2056427))) (node (node (lf 819738705199775878) (lf 105563317338136) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466523) (lf 698140415009931276) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 1153051256106614792) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 1153051259327840312) (lf 3195157) (lf 3195157))) (node (node (lf 10773132750418740527108) (lf 1135002771930857500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504451858498) (lf 85222218137622) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131957033582792) (lf 1153052356020912142) (lf 131957033582792) (lf 131957033582792)) (lf 3490125))) (node (node (node (lf 2617434119) (lf 918841536568459288) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446959) (lf 131956428636256) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 1130533261190987832) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 8781397866791225835556) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 83572547616792) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 8265105227498765598796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 140754334580840) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 9002839861568947552294) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48932092846103) (lf 8855220865286147522584) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 140750642348100) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583015338118) (lf 963875879145439260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 137999715713060) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873101) (lf 882786895523250196) (lf 132507057873101) (lf 132507057873101)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 137999849930790) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541540398) (lf 738672806958759958) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84122371432581) (lf 11678277678) (lf 84122371432581) (lf 84122371432581)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 10402529350) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 8707691955289546227748) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7748434236364146507923) (lf 139647641436188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1130493675550572552) (lf 4362543159) (lf 4362543159)) (node (lf 1810637) (lf 6493992579054663139336) (lf 1810637) (lf 1810637)) (node (lf 1157564759124213952) (lf 8707908134668730171440) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 828746454143238280) (lf 9298239960631389061144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744817) (lf 1044920335231418382) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 1108015258624950342) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 109963242962996) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886822541) (lf 882802294390292528) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 882787995705966614) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9298239972726016966702) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 138003205521488) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 1098968476817080356) (lf 7852466233) (lf 7852466233))) (node (node (lf 1237015) (lf 10200776728) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1062934733338279944) (lf 417835) (lf 417835)) (node (lf 6510321753) (lf 1062924286098456584) (lf 6510321753) (lf 6510321753)) (node (lf 3227913) (lf 1044936275599605816) (lf 3227913) (lf 3227913))) (node (node (lf 794689) (lf 864785690750451740) (lf 794689) (lf 794689)) (node (lf 11953940561512800755778) (lf 1044920335634071572) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577847527) (lf 882783596988366862) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 112163273441356) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 123158724870216) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 140749300785200) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 8707908120375079010326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112711552835717) (lf 1008906383028650038) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 8855401025763917086774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564270233) (lf 1130537661385048152) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050675216444) (lf 8707908128071660404772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870386017198214) (lf 123155503644696) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056347) (lf 1130494775330652172) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 6051207673089068548108) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 107757508804676) (lf 3277079) (lf 3277079))) (node (node (lf 810742502000967812) (lf 963869282075574300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 1062934734277804054) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 6125057704176870785044) (lf 16040960235) (lf 16040960235)) (lf 3293521))) (node (node (node (lf 10134560903) (lf 1597468) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154990) (lf 139654083887216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16443400389) (lf 140754334187576) (lf 16443400389) (lf 16443400389)) (node (lf 8389566517) (lf 6789194542823244169252) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 864774701003046936) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091735) (lf 9372026965513663807564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 1108015261108060268) (lf 1826971) (lf 1826971)) (node (lf 141304358887647) (lf 9076861025044543668262) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31337759285257) (lf 8855247886883911794712) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1071941932861472780) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 792710504929165324) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 9076843027138708570180) (lf 3227943) (lf 3227943))) (node (node (lf 3154485291) (lf 1144019866924613660) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 1044925283906158628) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 1062930883168223252) (lf 132507057823917) (lf 132507057823917)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 123156845821996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663115) (lf 1044926383417786406) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 8707601875600417259542) (lf 17114734831) (lf 17114734831))) (node (node (lf 684626317392527492) (lf 13087801408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388627) (lf 9371954890327439704108) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 127553751547974) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280234678) (lf 7969876235535350530084) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 83417800140907063963435012) (lf 12886081600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543129) (lf 1130500272620437512) (lf 4362543129) (lf 4362543129)) (node (lf 8523620447) (lf 828737103596027912) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 9003074054247129382960) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 12080021532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 869299194305118384) (lf 1130493676355878932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 7969732108252646506510) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1062977062656868432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 96767425773616) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695729) (lf 972859988790263830) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217674763) (lf 810742501865848876) (lf 42334217674763) (lf 42334217674763)) (node (lf 93091568025196665124454420) (lf 8265006135112823734324) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288969) (lf 138004547862608) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 1044925280483409956) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5838921751) (lf 900803493189877784) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 1098963530357309448) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 1062924286098538504) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178765) (lf 972878680488017976) (lf 3178765) (lf 3178765))) (node (node (lf 1297089473536032792) (lf 810743593928343580) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940561512599404548) (lf 1130537656821645332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 972855590743752718) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 1105927) (lf 139648916652158) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 117661435084876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 101165472202808) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1153054011731837160) (lf 6494001601647080685604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828891648401546) (lf 1008913531800387648) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1062977065811017832) (lf 761939) (lf 761939)) (node (lf 141304224653533) (lf 1153049058962374692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 6420241640352802766872) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 1130504670935449612) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 6125057699778824273932) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1098986069003124804) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 747687708499165220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 738671707447132180) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 105564055535644) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783057) (lf 8855220876281263800364) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443449541) (lf 138001863278660) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 7969786163542802956324) (lf 16980549813) (lf 16980549813))) (node (node (lf 97316510998665) (lf 1008889889079164952) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669463) (lf 9372026971011221946454) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130538762373087342) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 9002839867066505691184) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5973155865) (lf 8855256894083166552088) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 1107970729880502284) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 8707745985290935238668) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 129749620490310) (lf 3375405) (lf 3375405))) (node (node (lf 15772016811) (lf 963882476215304220) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 1130534359360454692) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307497500845) (lf 1107966880113098772) (lf 130307497500845) (lf 130307497500845)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 100067235512366) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 1071947981182058534) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 1153011674626949142) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803498022609030) (lf 13691543628) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339638579237) (lf 8264961095818015064110) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 130852286480454) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 9002893903664964468772) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516071190675) (lf 15033565280) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 85221278531592) (lf 106115288719513) (lf 106115288719513)) (node (lf 1040479) (lf 882780298453483528) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 1153056756349190192) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038557708) (lf 13690830876) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1153027620231119024) (lf 1130504671472320532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927751) (lf 9002749776382260445198) (lf 7449927751) (lf 7449927751)) (node (lf 3211577) (lf 140753058463824) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 10939924508) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 15973728458) (lf 1044931880975925296) (lf 15973728458) (lf 15973728458)) (node (lf 13577312605488510992432) (lf 1107967979624644630) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797121270128132100) (lf 1080958479508570156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 8265105214304626065460) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272279) (lf 135250333057104) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 1107975676206120996) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834823) (lf 1080947480969052184) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 140747891343368) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 8707836055084459556872) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162383) (lf 1107986671322398776) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 918829986595848220) (lf 1368227) (lf 1368227)) (node (lf 13490495621) (lf 792718756635082774) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461640) (lf 1044913185855504398) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 139651667968076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130522266074546232) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 747687703466000420) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 1135019269370642508) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508503) (lf 9371954901322555981888) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1099005862830047336) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1153055656032239652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825410071) (lf 8855211858086892765208) (lf 3825410071) (lf 3825410071)) (node (lf 8389107741) (lf 137998105100300) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 738667309400621068) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1062957271447371844) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1008906378532012060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1130504672546062372) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 828743700665794580) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 123156241842204) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132503030833297) (lf 9371756731943835041836) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443285653) (lf 1062957274601717828) (lf 16443285653) (lf 16443285653)) (node (lf 8523800663) (lf 9002803831672416895012) (lf 8523800663) (lf 8523800663))) (node (node (lf 96766755192972) (lf 95667175669788) (lf 96766755192972) (lf 96766755192972)) (node (lf 9076653869361651925158) (lf 96767426125872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 140753998405750) (lf 8389402717) (lf 8389402717)) (node (lf 141304358904033) (lf 8707746005082144538672) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 119307280507029) (lf 9298023787849274884120) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114341567) (lf 698140415144149006) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 9076861010750892507148) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 17180524614) (lf 3359023) (lf 3359023))) (node (node (lf 26941055082509) (lf 1144026463994478620) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 140748495478820) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 9076843000750429503508) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 1135039055815114780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 882796796832153638) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 6493992586751244533782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122371432583) (lf 139651063988252) (lf 84122371432583) (lf 84122371432583)) (node (lf 1080969475564880016) (lf 7896125292435443646508) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1098999269451923604) (lf 1130538759554515012) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 65428660084791) (lf 828752496758816804) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10134659219) (lf 123154966773788) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 698139315229851656) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 7969660047360073564168) (lf 1843421) (lf 1843421)) (node (lf 141303419248833) (lf 1062946276331094064) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280490633) (lf 8855401009271242670104) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1130511268139532302) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 6051207674188580175886) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 1062977062656868422) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 139649654702126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 140754334040102) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 828744800177422358) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 8265105211006091182126) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568621101206) (lf 17181139014) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7986683961) (lf 1044925280483328036) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147957909) (lf 1008916277358231624) (lf 12147957909) (lf 12147957909)) (node (lf 105565532897432) (lf 1130522262853320712) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587351) (lf 74772159971336) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 9076680890955053170744) (lf 3514795) (lf 3514795))) (node (node (lf 794653) (lf 17046683676) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 85222083919892) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 828740401459822606) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 9076861052532334362712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 107214061830190) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 138551351017536) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783528078) (lf 1098975076504469552) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363561) (lf 1107967979624726550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743109) (lf 1008905283517022260) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 7896125297933001785398) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441666201) (lf 1130531064315183192) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 9002983975657512042532) (lf 2072701) (lf 2072701))) (node (node (lf 963853893275631750) (lf 109961363914776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056371) (lf 738675560435449868) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 6051171644292049518604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 9003083065844430651448) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 1144009971319816220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664485213765386246) (lf 137998776270870) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131957033566408) (lf 6051207677487115059220) (lf 131957033566408) (lf 131957033566408)) (lf 3178833))) (node (node (node (lf 4764917767) (lf 1008913529116033048) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430828) (lf 138553498501216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309182611) (lf 1130534360702631992) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 9002758795676143108132) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 10201727000) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 8855446073854818779212) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 882796791798988838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 1677893641) (lf 1677893641)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 8781388846397831544844) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8560262135479863541828) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981061849222) (lf 1008911876090232860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 90170356006948) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 8560172037099036901396) (lf 132507057873069) (lf 132507057873069)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 98967589650476) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 91269867634726) (lf 1679563) (lf 1679563)) (node (lf 16175194347) (lf 738672807629848598) (lf 16175194347) (lf 16175194347))) (node (node (lf 110510650499205) (lf 12080930868) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282405043) (lf 8265105209906579554348) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 16844980294) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 9076626836764408348708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 11543904300) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 747682759421771784) (lf 3825655833) (lf 3825655833)) (node (lf 2072797) (lf 738665111048454152) (lf 2072797) (lf 2072797)) (node (lf 1157564758318907584) (lf 8781695110963702595632) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 972861642219094152) (lf 9372026936926361485336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 1062934733740933134) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 7231862345302922264590) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 1044953867785797712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 123157382692916) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1130511270421233712) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913457) (lf 8560172038198548529174) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9372026949020989390894) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 127553751547984) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 1107975676206039076) (lf 7047159865) (lf 7047159865))) (node (node (lf 3691192343) (lf 774702701744455704) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751533025017898) (lf 1130533257969762312) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321745) (lf 1107960283043250184) (lf 6510321745) (lf 6510321745)) (node (lf 3260681) (lf 1062950674377523256) (lf 3260681) (lf 3260681))) (node (node (lf 4362313753) (lf 918828887084204060) (lf 4362313753) (lf 4362313753)) (node (lf 11953832472922519257092) (lf 1130531059751780372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 882783597659455502) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 9076897092324469669996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 123156242235488) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 131954818023496) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 140754334122032) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 9076843001849941131286) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 774698310208405636) (lf 1135007172595253302) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 9371954895824997842998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622395033) (lf 1108004265991782488) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020088513050138345532) (lf 8781695104366632828964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870385950048390) (lf 131951596797976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 792718755963994124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 7231799293808627335180) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 972885277557702724) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682631049378) (lf 1008905279020367900) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 1107970730551590934) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 6493992585651732906004) (lf 15906726091) (lf 15906726091)) (lf 3342673))) (node (node (node (lf 11208302727) (lf 107213926793244) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154988) (lf 139654889193596) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14832836805) (lf 107762541969476) (lf 14832836805) (lf 14832836805)) (node (lf 16980549875) (lf 7231916400593078714404) (lf 16980549875) (lf 16980549875))) (node (node (lf 79724190736521) (lf 900803498022076440) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505339063) (lf 9372081008709192351820) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 1130538762238869612) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 828759093828583472) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48929945329673) (lf 9297969744653746339864) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 1130534357749841932) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 792710505600253964) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 9076861041537218084932) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 918844280247222300) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130531060825522212) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 1107966880113016852) (lf 139104396091597) (lf 139104396091597)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 8781388851895389683734) (lf 16175194287) (lf 16175194287))) (node (node (lf 7379382255801213173892) (lf 13423108168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16308920467) (lf 9372026947921477763116) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 138004279394374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 8560172045895129923620) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182728842672787832836) (lf 13422952520) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511056563710617616408) (lf 1130504670667014152) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794719) (lf 7969822176946659196936) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 9076861030542101807152) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 12214255644) (lf 1269907) (lf 1269907)) (node (lf 9445602264933595545776) (lf 1130494775867523092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986815079) (lf 8560027918612425900046) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 1071984262045827152) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 109963377180726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 138000521101360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722499121) (lf 1044917583901933590) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 42334217805837) (lf 918828892922937388) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 7527172400960118521908) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 138004682096720) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338057388088) (lf 1062939679261327396) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 84023517546404981246148614) (lf 918817891967795224) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 1130537656016338952) (lf 1548443) (lf 1548443)) (node (lf 141302345474265) (lf 1071931485487497224) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 1044936275599687736) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 819750793317302300) (lf 303139) (lf 303139)) (node (lf 13758963909) (lf 1130538756333289492) (lf 13758963909) (lf 13758963909)) (node (lf 7584161865) (lf 1044913185855422478) (lf 7584161865) (lf 7584161865)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 89620398440472) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 123158993305676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756684) (lf 138001057890360) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1085498367919587504) (lf 6789149506826970382372) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 918828891447050372) (lf 918844286085726280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1130533264412213352) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 9003074047650059616292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301653) (lf 6641602569237720039448) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107765) (lf 882790748511567884) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 6493992581253686394892) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 1107993268392083524) (lf 3440927) (lf 3440927))) (node (node (lf 30239724199943) (lf 864791188308672540) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 1130494776941264932) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 738671708118220820) (lf 68727060930667) (lf 68727060930667)) (lf 3178841))) (node (node (node (lf 747680011046158471) (lf 107215269134364) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 132504104607919) (lf 7527082324569524437036) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564237461) (lf 1130522266879852612) (lf 14564237461) (lf 14564237461)) (node (lf 1135041812513980596) (lf 8560081973902582349860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 792713258540826760) (lf 1134990678645768216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135801968418983) (lf 9298240000213807661152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 140754334629998) (lf 1663131) (lf 1663131)) (node (lf 141304359002353) (lf 9076626843361478115376) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 48932092846089) (lf 7896071238244798824472) (lf 48932092846089) (lf 48932092846089)) (node (lf 1040447) (lf 1130538755796418572) (lf 1040447) (lf 1040447)) (node (lf 7852564549) (lf 1062926485121712140) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 130849266335814) (lf 3391789) (lf 3391789))) (node (node (lf 8633859947400709554314) (lf 1008918473160097820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1098968479434702884) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 8560262109091584475156) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 112161863598126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 9076545764274534137878) (lf 16040911023) (lf 16040911023))) (node (node (lf 900803498022609028) (lf 13691805772) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339638579221) (lf 7379562416274619760686) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568621101266) (lf 138004682096710) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986913369) (lf 9076680879959936892964) (lf 7986913369) (lf 7986913369))) (node (node (lf 10268876947) (lf 16107307120) (lf 10268876947) (lf 10268876947)) (node (lf 106115288703129) (lf 137997836664840) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 882780299124572168) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 882806686732550200) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 14362001436) (lf 188431) (lf 188431)) (node (lf 1153027620096901296) (lf 882790749048438804) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927719) (lf 9076536752677232869390) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 1071986461069115472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 13087408156) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510351) (lf 109964048269376) (lf 97318524510351) (lf 97318524510351)) (node (lf 14899822734) (lf 1130531061630828592) (lf 14899822734) (lf 14899822734)) (node (lf 13577312605488510795824) (lf 972859988790345750) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121271134789636) (lf 1080971124496269356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702859493557) (lf 8855446060660679245876) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564384969) (lf 138005219033168) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 140748494864420) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 140754333794312) (lf 1564827) (lf 1564827)) (node (lf 140752589668568) (lf 8707908112678497615880) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211535) (lf 8560262128882793775160) (lf 3211535) (lf 3211535))) (node (node (lf 1400995) (lf 963865983540641820) (lf 1400995) (lf 1400995)) (node (lf 15369609413) (lf 1130511268676403222) (lf 15369609413) (lf 15369609413)) (node (lf 131957033582820) (lf 1071934784022380558) (lf 131957033582820) (lf 131957033582820)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 819744752580083736) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 123159664394326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761491) (lf 1044936279022436408) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 7969741127546529169444) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215997189164187654) (lf 1080987066810892384) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 8855355999663247949896) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1153056755543883812) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 6641611576436974796824) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 85221547048972) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 738667310071709708) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1071964470836330564) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 1080963973643681820) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 882795697320525860) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 7969822183543728963604) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 1188989884648439812) (lf 123158389325852) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 132504104607889) (lf 8264961094718503436332) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269854691524) (lf 1130533261996294212) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800631) (lf 9076590807967389319204) (lf 8523800631) (lf 8523800631))) (node (node (lf 96766755192968) (lf 100065222246428) (lf 96766755192968) (lf 96766755192968)) (node (lf 9076653869361651925142) (lf 129752774959212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 140754334695542) (lf 6510321693) (lf 6510321693)) (node (lf 141304358904001) (lf 8781532981377116962864) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 101715094462601) (lf 7896125281440327368728) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1153052355886694412) (lf 16443580645) (lf 16443580645)) (node (lf 3408175) (lf 1044953867785797702) (lf 3408175) (lf 3408175))) (node (node (lf 59926672416805) (lf 1080981565829988380) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 140754334023716) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368015970476) (lf 9076861015148939018260) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161432286d30bf217ec062842d0852316c37686e90dde1b0421185c7066e0d241a2871111de412c1ca8213199d23be2db86770ac60edc1e088ef04f2245a477c3370692074c10f45c78332065c214842d074a1b4c2c2864520a219dc2b183b7078211f423a85c700522eb44778539198a2d946708caf03361c4429886a71276317c4838393010e0402828c6d30c8a4144829904f0e21414e1b283490b0a19148258395042641345f6505186ca0d241a281c3209e1c448258ccf88fa0b2a495c5850c8a1b4c2fc80c5085217ec4958ccf0e161bb4827c4750a7141161fc85bc999f1c0462dc475208924ae21686d30b0a1914388870906fa0d8436086e908460d2423a892b072a087c82581bb00a6074a495c39304f2413479a892b0a62333c62d86a5198941362d385bea0970d841618393043d411e238900ea08300343ae88190e254046416879e818b161432286d30bf20314823481390461ad4391c72310251b2627e86c892270e841d843c587460f12474c75d0e4320643dc46cb89ca13dc21946618e421eda2b0c2db146d10be0db81c6884f1aec36540eb80da025a066c1a511d9031607586ed0d8219842c286450da617e42fd80cb042e033410d8427018a10bc107821d0ac211ac27c45618dde1ba4376819711d215542b08563005216fc4898bc580d610fa489d011080a244c038843e92270d141828bc519c230544898bca8d931aec364501180e610fa477cbad02ce054c594806d179523a61a2867708f20b2c47788e8997b169c2de48ef89960c7c38848e9868a1bbc37488ef06321c4425e84c911d20c140de85af0aca007c31081e491d3171404e819705e2051c038825711d123be374861d11dd23a65e28c3d175a2ca460a8b8d02ce23a25e2ccbd18e6414459048e9845e23a2477cbc5032e16fc8088565003a23ba808c197003e23be04a8145080a23ba075c6610c8a161436985fb0bf21c2c38483610a6a14dc808819703320cfc27b84330196085c066839501d619dc23c84cb06324102075c5550ac2158c311802901d610fa820c197097a13240a4869511de2f160de85af0aca007c0f348ef8b8a02745e28c79195e2eb44778b28978b2f1465ed049209a30b25e2ccbd178a303c489c2df1225404636986450e1214dc29a870b20220d842c280cb042e109c10790410cee11ac27c834120960e52820c6c32081412e15c8fdd058a0d3c264809d0b8a412c8278c75164641461f78916a09f4124617904d87ce245a825ccb1165631ec5d788ef82ce0fa447746618c8a161436985f90cc21c2428490448cc3161432286d30bf217ec37686e90dde19840cb833709ca13cc27b853908661c440658217019a0e5482686770aaa120409581850b7e102c825904f195e14c448e504f8d4632f429883f11499413619b839509e613941628480a09732ac61c8cc5209318e448f46618dde1bb436086450b0a1b4c2fd85f92092085c213842f041e087429c84f9069e1c443308395057219da824c5850c8a1b4c2fc90478a1a403a236c3a10ada0f9c1d844238da61914211842908ea4114376846d09f1411638490438a4214e2820c66109f140fe154856f0076072206cc6750db1035606a801101b119ce28683b7086519be339866f0ac940f61ad85e10d9d40e62919038a07714042ed8fbaa0731b04380903786fa1bca36dc5110db50e7e35f86d90db6197c2c28564873b06ec022858d0586074a04fc39f06620e7204ec09f001e027281ac06d01391c6600687190e2d40ce7db87dea06309c47ef502f87061bd2816c56f038d40ae0de82f103cd04563b281150e931c743a444a388be128a814c1bd0b560792813c653204b15fc2df50238cbe0bd434b4f938a1a10d279acf931e6a3cdc3518f3c9f273e4c7c786a71f353e4e35786a51f2540863d783b2a03f041c0a546f58d821bd280ec3a50376014c014501b8a1a13e280cc7eb0ff720643fd50178b1e014c1e150158fba1ed2809c81b0ebd1d9e32f869684871c843b340ad833202b211ec243047a0d3a7fdcffb07651f663ff87d8a0231424807c40f086540362d881e683d306f40f4500b820e0512804c11f024a00a2803c55b0ced40162868480a0071b0429486210de5400622f84869fff1ec439cc80d0e713ff61b1839a9ff704647fcc7b31fef1ffc3a347f7901a1fda7fac6bf0db53fce40d87ae8fa320b43e8477790421dda3eac7e50fa91f4e39187d28f2f1f543f287969fe31ed43ee87649fdf0d847ec4fed8f5e206c3f64feb8cda0d5c3664fe98b9a17ea31fc8070c7d3f9e0f782588b8f15fc33b85550b7917162e285490b8d20ae3938826900f20ac41688028e4b1c944034fd386b23f4a7f2cfb710393f8e4178fe1903e3f5a7efc36107293f5e1aa8fd69fbb0c7c7da4fdb837e07041a74fd983de08927e5c6bb1f953f5e35d85050cda1b323a7c8210e9d1e36410878c87530e9c1d484f89fab17741034fd38a0a17743674fd1851e3f3e0f78365069d3f3614682e29f9714143664fc9824e06527e3c75d1f8b20643b447e78e2a1f9c2a34fc19f821b927e1c13d03253f06419878190121e023bec82d0ef93efe08380289f7b117c2414fbb8c7e1b3c402881f9042207a3a9c82d0ea53ee641a87598fca1d627dbc82d10553ed61af83948ea30d9411047278e4e1d42209c4130879) (ReplayFast.packedGroup 6 0x6f42d581e70f16383c17c8ebd23220ffc8c75191a19e463e3538eb28f1716ac0de81e50456019c8c683ff1d66123c3568ebf1d7615fc2df912f1ce60e241d1862504da1e2c3d487c30796167488cd1191d71463648b918b81de46260cf8d92a30f16ac89ac3fd22691d2e01e8105076604dc3d688190e95461616c81daa30713bc24f442b874a0134215515988ee11e48ac8e92a3030af4194517f893a0bd40a4423f847e0d3a8bed10321de41fa8bdc40f088541fe0dc907ea2f3172c2f151779fa20a227fccff9076545d62df85c50b02100a8b9c5810b7d45c62458694a2df0a6c15e8dd7020a04628b6d14d0b8945ae1229028a2d30e8c16f90d322cf44ac877d0ef0f8110ae21683c2884b10ac21284f8a2cb02040178dd6a2c712740a551618b4a0e8c16b82f52256383c3b9848f0f521f0c1e5510d81021cac40d87af2219457e8808eb922bb16748385137a26e3ada8adc141032545662bb8ebaa2af017488151558a86413a8a9c17301054546871905900f9453e23a8ebaa29b194c75f50f1a1e20c9a8a5c7af103645128a4c2c5228f059c6eb51458f7641ca884d10900f9450e2be85bea28306e402d907f8b4641fa042c6a71d79020e0418001010944fe17981e6a27b122c2478e0f203f05ec80f513b8c9a16fa89cc5a5209d44de3268ebea26b16042e151338c921712890c0e901fd416682c87aea21b00cc1d951059d6a3a8c8828eb500ba446c03f87310fba1dc489082d7225639742d587330f521f0c1d1910d1c1e434c75e91330b3a3ae475f86e90c8e16fc2a683c709161a42899d11b209d44c61c48316a24711d4891510d80ba446c03f87310fba1dc489082d72256397488e8ebd0b42413a2a3c5470c8e4432897c5ab0ca616fa895c1b90b4a076a890c05d223601fc39987a90f864484895512d8b5640aa895d0731cb944a675c91278dd23afa892c47722470ecc74951218b56447e0de81e6a23b16ac0de82f903cd446e019802f1bae444e23b8e92a0d306e40b082d920d2020a882cea300ba3acc8828e87222639740de85ab2056079c70782f302c63af40418fbb2205444e75991131d4544663238ebea22b08bc0ec510580ba0e8c0bb86a70d5a020c75f8ebd1d761ccc39885a90cbe1ea43ee87c30ee2445472e911705f24414707511787461a5c845848b1d7216741e55115874606e42d281db07960b5c2458696a22701740b9910aa2231ba42d281b90746422c34a855b0916188c1e5822b221f1f0487781d8a21b172c75c510b8106442639991078f521f0c8395105891e0f1a881c3a30b4212341e55101848e40a287fc18b013943f687090ea842b0b5c193420b842a082c1a750fb8ece3aea87ccff30f7543de11a8eb8a1eb0774870d0e10ee543ce3d487c2a1e30e4c75f50ef8fba1dc2876c7150f5943ae0dc81db21b2076416b8ebd045616b4374908b21d3156c311449b80ea397475185a500da343c1f0805502e6420224cc49b093213e2003c7210fd5001603a8e5d1d4616940388d9300020014003822f03b21dcc3d487c30796122c246814921cf0bd475e50e584620762871c3a10aee0eca870c7a90f8641c2253c2ad0231129625284e7094d128e26084a2a1bf197c2c58564a1bb0e8403383d5092a436e86990d5026d436616f90bca1af1abc3548e87058a3aea86ad0b90f7d434e2d08495079543463ee8730a19f0604181c06d01350c06180833b0605433602080ef2129432e22f8484a19315fc2e1503f836e40fa85ec1b92179411e36990470bf1431e3b690c5901a1d02861c013001e0512860c00f028d42fe8338080a17b166c03281daa17706e4082815705b2076c09b876f21731ffc3a642d587fe0272168c2d506660b4285bc5070a3e14e285ac5210a79400e1c19002829b010404a801901a505260a6801b029142ce0dd804b039942c6207843ea15f041c09550ad8a0e180e26485388bff180c2a585fea157081c404c8250ef320243bc50a9814a033a853c65f0ced429632f90a38b1619da850c5070a71427e0838146a13b15242a586229f8308ec35e8fc08fe71ea43f941c7836e00dc10181c6a137197c8455099814a03b284bc52509f1425605280d2a1271b0435f870c8d2b1a542aa8698a1233c1c78486271e09404619790111039423e26e84e10879150628390428a7f150426e853e906f20dc3d3c32f0f561e9a846c2e310621e5640a8794a11716b43748692a1131a4c34882f90941421e05280d0a10b06640685083837e07c40145081a0e23eec041504f80ba413a83fc2db03b541f607380fea0f70174018904ea0f31ca438ac71520ef1ee4838507588c219a2839c5a520e30e8c1e4506f80a2120a836c3a300d20f2a835c1bd0b5e159238ec7710e3a1f041e6506983b6419e7e28728999f0f7466750658336059c472506387fa16f2830c521087d417e2d7806f03c9417604d809d00d603f282dc07f0ebf1d7c82cc81b0e551e1e4068786a0af16e40ec90559f8a1faa3e6c7dd0f99414e40c8782999f108c667807ea0a31c843e3504f87460f24825c07f1f771ee4667c8190e51317e0d388f898b732ec34e8cbe976b0fd41ed8b1e925707bc12b48ef98d20aa45da45c78d763eea214c62101da10fa211c3a303721da43dc81db0d060f2a062c6450b0a1b4c2fc80c50852316c376904f1256)) (q (ReplayFast.packedGroup 6 0x1ca40a88082a1f305443c5d11b22111d2e8c48e0e84d73a8c135806f1cba1694743806d1c1e0e8c02a878b00de01b41ff8e5d1d0e1d2c707478b9d66123c3c5426b9d0e3a8c02a8d0f220a09ac75991071cba43e4707849b1d6543e624790f8a20f01d48a58e0e84d73a1c02a826b00ea397488d8171221109ae88d8e8700aa383c883826b1cb9441e0b0910684d73a1c707816122360e8c02a807d0e5609ac40d87af2249458e2be85cd0c8617f2892d159224909ae1d180550e561ccc40d87a90f5e1f0c13583f91d260ecc885c54320e10f1e1d183c684d716ac864826aa20b3a8c02a910500ea39746878151221543e61d190f8a1b7125416e90daa20b3a8c02a8e871a1e383c8828e5d229701cc8c451078102419c87351058b4a41a287cc5a50f171e2c873c2d92255432e0c38043012d23c603488f1225525a60bc809a8e970b643a5448980860252242c48509be1222479c06922f923c6883877284d7375c7438ebb05a20ab44b4400b9d4644146878eb504d6002c0a888f11c1e44b472e88f307fe0ff47598e9321960254021816b1bad432e2d2806902a20e8c047816b1bae041c87383cb0f76206c3d790cb1abe00e48718ebb058a42ba865c06901ea03bc7398d93045e43cc0a248f391e2383c0a8912d1cba026c00985a500d20e8c47983cb0f821f743b8893505ae430a49ac069225523ce245814691e323c41ff815f1d6523c60a8809b00861d1e0a98dd680173ad48828d0f04d63a8c00583ff07fa3acc7498747126a05fc04a8013008601046af90e711e6432c22f857f09021374286849f11e216a420f91370b7d439e245848d21ce052a49aceb3220a343c75183a31c1e019c2478935037216941e587bb10361ebc38b874521f2025401580430082375c6af8105001a045c05983aea1f3123c1d1806707961ee440c87d70f76206c3a281851bae041401e918b022d24d67518eb31c1e123c0338eb5220a343c1d18e5d22c606f42d581e7030a0b5c1798dd71d7a041486d47479d6a44146878ea304d6002c1fe8e9307fe3acc04989351abe00e48d1912d1cba16943a38e7301e6457c75c85a70c9216fc2bf8ebb2296438a3a3d12d1cba16940348d5f00720e8c8d4832505361d1c162913d1d760f2c87c90e28e8f16940348d5f00720e8c6eb819b02361d1c3ff87bf0796122c0a451a980d20bd48798ebd0462440c75c87bb10361ebc8718ebb1d7e469e2bf91a58c8e41328d1ceb5220a343c751826b00160ff474989351abe00e4047809307fe3acc1d18e0f00ce123c8b185a507961eec3df881b0ffe1ebc3a2874d21c63aec8ce8dd7058a0c9416b91a1826e040c095519d807204140cd8116a2c73a8c7598e0f091e3ad472e81bd0b56079c17984a5129524d6751826b0016024c1fe8e9307fe3acc07a80ef1ce6364c03189351cba1694117819f1c1e452c87983250536458c8058dd6a2c7018c1d1803d21c63aec8b183cb0f761ee440d88190e8a1f5c08d918b834e12ea8b1c48b091a3af42d48766a1e716940dc82d705ea077475e877321e6440a8a5cd9300c6452a49acd930b5640ac2a3c19f1c1d002e0058099008601046eb8d5f0336240a005c00b1c1e05fc04d804300821fa2005c00b1cba1694034918b1abe151c04d80430fd3375c6af819b1269151e1d1818b030a3acc6eb848f020a00d40cd83cb0f76206c3a28116801717141d181bd0b5640ac0f385c32192383c16b82f30ace15f475d80671d7a3adc32e85a1092a434c3dd87bf10361ffc3f4874d026e002c2a38ebe84d73a1c13591632339467e3218eb6a33b054404d8043233705a46eb516387fe05d4759478ba1de0f2a2e4d12b20fe0b5c8b18ebc84d73a1c13585670b920ffc1fe8eb31d2615cc3c58eb6a2bf01a407a80f31abe364c051823520e2037c86287bc8f171a9c75f8ebd0c9a44ba2e4ce870b8616ac2d48e5d1d7a0b6c8af874a84d73a1c75183a30f1609ac707915f07fe0ff47598e93233a466c6af85c902f2375c0cd88f8a33b3a8c8af83fd1d260ffc7598d5f0746024c2e4919b9ce6466635686a71d7e3aec75e91918ca6459e2bf912f8b5216fa2e4c85d10b61ab43538ebf1d763af42bf865f0b5244bc2df85650f6a189432685c90fba3adc3fc8201083e178a8afd191122e02344a3514d8d423aea897c039076509ae7438ea3074604b4033826b1cba169416c874b07fe3acc2479167079502162d480848e9717148a68e871ce60e24308ca37231e28fa23dc34304ad09ae75180670f16357c74383a3037a16ac8c381e703ca3a4c16b826b07fe3acc247874b08f6375a0fac5bf0aca07d4308825c88f70ffc75991871d2616ac6af86ad1d763afc2bf847b0b7e44bc3268e731d6e10e4100841f142607bc111426ba30e3a4c01c85ab037a079411583a30b8a170c312857d1d6e107c1d887b50f5a1f7440c87890f72457c7398201071209aa3c5c78b1d4545163d7881b00d245128c6c6a11d791e2e0208e870f1639740dc80690b4a4634707919107fe3acc35386ad1d7a3afc75d85a90afe16fc31286530c8e39cc75c83890462465e0ec826d20a7414c3b45191a19e46447598ebd0d5a16a48648ebaa32b05043485193866a095a8c6ce5d0b4a01a474383a305b244ac3b987a90f860f2c2478eb307fe46328c7c37905f60ccc1ca478b8082) (ReplayFast.packedGroup 6 0x1a42d2809b0b5205440bf81851d7a383c6eb848d020a0b7c09b874d0ffe1efc1e640b18e2e02c239ec0df10321cf238bceb5000a0f3c8b645e3901a1ff2058c3a3000a0f3c75a8e730162062c2e28741013618946eb8013008e01047498d5f0bc6164c2d585a70b52397475c8ebd037208c438b80691c1e1e7c0ee876b10361fd489b87b5840215cc20f91788f3f0b5c0a247178372019c08282df092a07743b787ff0e9a054c09b45e3800a0f3c75a85c50c4a170c2b3857d1d6e080420f87170f6a1f743fc85e30b964462058ce73000a3ad4687805d07ae446c74984771bae02c42c985ab0b4e397475c81b90ed308c40ec876910321ca43cdc16700f502c60588d0e85ef414c1344085830645fa005cea31d6a3a1c0058eb323323a1c7598eb5010a00141e78eb51d660f4c74985810b7a0bdc72e85a500d23a1c73983890c4a1e0c11891188f0706e48cb400b9d4600141e78eb522da002a3a0c1870b93010c04d44a78c161dcc3d4880088e73a8c058ceb5000a0f5c74985810f3d002e17b8e5d0b4a01a40dc8e8707463ad473984a71a1e002c058854f0aa215f475b84731b2608bc0ec876b0ed21db440d8819101a1ebc3c187410b921c5c6eb8107008600a405080de8e2f16047498567007a0ed22e4c38904ce177c13644739d6a02c42be8eb70b023a4c2a8854f05ee129c687800b030239747438e73000a0f3c23981070086432c2e4802901de1dac0508d5f103600e4100841f0e6e02f2239ceb5016215fc75d85810016129c6878e87000a0f3c8c68181093a1344283848708c6051a058c2f7094e343c00581811cba3a1c73985a500d206e41d18005079e3ad40588d93045e07643b987690f5220643e187830e2e16f42d483cd091605240a3810905fa0de41bf838912c2427c8cd40b185ee129c687800b030239747438e73000a0f3c75a8be917ce02c40838043219617243b488190f0643c42de85570ab200a4055909f08e612622e4c0690b9102c617b84a71a1e002c0c08e5d1d0e39cc0348005079e3ad46eb80b121e63af416d907f0ee61da43d488190f861e0c3cd90f521e216f41c481690aaa169c18b8eb90d420a6c1188ebf1d7619dc13686d30c563ada87ac0970026169403483a3028e122c1e650f3830216a424e85bd09a2141c879865f0cc6121a879c6910e8b1bf40abc5230a7902c66eb8e87008e11d404b8ebb05a203bc1568d5f02d2066c498400b85ee129c6878e5d1d0e01a41d18005079e3ad470790e70ed6206c3d787450162159c2c0857d1d263adc0058dd7219646240778d5f0072107c1da400b8afe3aec2c08e9302ae00f400540b185ee39740348e871c1e439c3b987a90f8616941d180b121773af424a83cc81630bdc72e80691d0e39cc70790e70ed220643c18005079e3ad42d485bd0162364c11787178c4a045e1c4826c816300141e78eb50b5216f417b8e5d00d23a1c7398e0f21ce1da440c879b0f060b642538d0f21e2432c6eb815701623a4c23a8ebb055a44c2058ce0f1d0e0bdc2538d0f000a0f3c75a8e5d1ce601a4873876910321e0c2d485bd21e2432c6eb8157020a18943b5881b0e8a1c5c0dc83a3217600f40088041001a357c0768117045602c413450f18c4a03bc6af838904da09bc1188201233e3ae285dceb50b520bdc72e80691d0e383c873876b10361d1438b85a503720e8c6eb90bb007a0414245800d0142383c0828e8702ae2fa45f38119055a3aec32f84710d2e1a441c082fb03820a5401485290751129e00283cf1d6a0f5c74985810b8616a42538ebc85ef00141e78eb5037a16ac2a38eb305ee017403380631a1e383c6c9818103ca42fe074809c8a8f001475a83e107a6343c8c38e9285ef3ad400283cf22da3a1c75a85470e963ad474382f70a8f151c75e90bf0afe453285fceb50b5600143cfc3cf0b851e2e416879f065d129e2538e868a8f447475a42f79d6a16ac7438005079e0bdc75e90c92299129e23a914c85ef39cc75a85ab037a3a1c00283cf094e461c2e181e503ce4324749857d049a0bdc75d8eb70a8e010c0208dd705a2357c11182ad083e080453b84398a1a10e22a3c54f000a0f3c5f38099013603840c3802908c60432253ce0f1d0e001468783d722360584749807b0e56206c3a2847708ea375c75d800b820a129a002c00b000a01ac6c9806d0a8d09ae1be86ff0735001675a800b04d6343c8838e5d1d46169487c9125000a39cc3c5807100aa003c00d81671bae43c416b82ed05ce42fc18c812aa17f16940dc90f51b262fa45f3822b046a3ae432482870506082c07c400580e2364c02a91150ed22064394807f22360014759478ba24a01c46c990f91d46441c72e85a51a1e09ac02a878b1d6642fc739914b0f7220643948eb31a1e3a8c03e80331d26160475f83930ca60c9c82690f721e5452e7598ea32206457475e8eb90b5219248ba50bf80e2364c02a8005217e44523c5c78b1d4544560dc9114a24b343c707815b220e383c7518e5d0b4a0e8c02a91251d66123c1e587b910321ca4893c0831a1d4496687911b220e3a8c72e80552211441632f8690a1f305447518d0f04d6015487c8183027e04f40bd8eb31bae00bc03e87330f521f0c881915d1d7a3ae48938694a1f33a8c8838e5d1a1e015470790f91a1e3a8c2d283a31d66123c1e587b91032))) (q (q (ReplayFast.packedGroup 6 0xfec867502f8b9a104a687c0050b324382126c3b3000a060c03783c91d7a343c0c183b3031601bc1e48ebd037a375c0028ea317d22f9c34e8ebb08ea3a4c8178e0f020a437416b81e1064a0c9c1af82b906f60d3c1269188a05f00140c1806f07923af434e8ebb031606f45f48be705e207840f38325064e16bc1af82b906f640361a7824d01610ece1d990e48ccb00142cc907687673a1c0028ea307660f548178e9287673a1c0028ea30b320ecc70786651cba06e43528ebd21c2076c16b849d030606040a4466583060ecc707800500da3a1c2358664841703d4105814c88d706f417c900c87673a1c6eb8ea30306041486d8ebd07663974037846b0b62449286dc3a321b544960de81e5048a4622235c46b128e24b40d384c9129911ae6eb8e87076639742668e871ce613042354007800e16e21d9c005074609b4355876b1d76206c23a87af1d2615b401e83b2a23b13bc254511985e20522887c1bd05e616c40f14d0f8d463aca3cfc40f08791c760de81e703ca0b9411e43c9837a1c720c1cd0f000a060c1f18ea283070f2424581831d66343c002879f1d450f2688781831d66343c00286a30d523af475d8ebf0cbe445c72e859b00b6446470782f521163ae4751910d0746364c038901f0791446600286a31d7a1aa475d91171cba016c0b1911921ce02046eb8033223711f47495119800a445c72e859b0e661ea43e18ea321e30e8c87851178b620bcc3b3510f830643968728eb2a1f743a434850f988ea3a4a3dcc3a107650c8e0dc81da84db06e42cd91848307343c751805d21f200142cc83a30306122c1e587b910321ca488787c10fba1dc41368e7321f612748938ebd0d3a3aec75f8393223239740dc81db05ae4524191510f82a206248b241839d4643e488b8e0f0306443c75e8d0f00ba00142cc826d1ce61a7475f8ebb0726446472e842310321ca4893816708f2375a88cc2f1064d445e8878ebd1d4643e4687805d0746434c24a87b910321ca40ad8081129600bc0c48dd6a21f3a8c87d808521f144360dc915d046a443a87dcea31c1e343c0ad90faa0f3166483c50fb9a1e017487987a90e6643ea883c6e90d2143ee88d8080a1f33a1c687805d21e61ea43998171010543de36f8694a1eb001435590faa1e71f0c002849b8b3241c2136cd0f04da126c24590f31d4543968728004a1e700141fb879f8746166402e83cb02e61e7a873c02f02de020224dc0051a1e09b41fb84ab0b6a3a8c20483a30b32017487383c9000a0fdc525848d1d7a123c70782f5093644f21e4cdd702de0f22878c48f0795439e002826d21cb1abc74350cb8372439285dc3a10ada0eca38bc7171d7941fe2cd91148ccb1a9475e44718ada165431785b884db3acc2388e8704da39747518d0f0cca383c85d91470cca383c2388e8704da39747518d0f00ba00141f1847720fe3a4c019807ea17700141f1808320ff017400283e30b321ca440c842320a7021475e46659d46343c0ad905288e3343c7518471000a16d43328405000a40be355914e8ccb00141f18171128d09b675184711a1e017400283e30b320e8c0de907f1d0e199424583cb0f821f743c4902f1c1e01d417881e7064e07842d7838704563ae4317826ca05f001475185990746343c1f1805d0cca122c1e5815b0f3d1c762d8913e8ccb41fc7438ea31a1e19948178e0e8ccb343c0ad907f1d0e3a8c2388d0f00ba00141f183a30f3e434c75e85b105e60c9419387670d2e0d7c332871d05a541fe7518d0f20fe383c0b8805d000a0f8c3cf86ab0d4a3aec75e8ebf0cbe16c417c9116a0ff017400283e30b320e8c0b083c888e3343c02e800507c616641d18151079111ae0de8261000a16d45f48be711321aac3528ebb1d7a3afc32f85b10d221bac3748eb90c5e293c32b85850aca11ac23885cf09f140be82982f1030601d4817505380ba00141f1859907460f263cf83c8a05f052c08391469d6b1fc4398c7dd0e6201fa4b0c5850b9a1b4c2fc47f38e661fcc2dc47fd8fe61cca3fac621205d1e7e00283e30f72206439480828ed318d42dc471d800a0f8c1d1847722b23a4c019910c8e2f1a742e4c4791d75151e0828159026d129e0c285c888e71434241400b8c921702002c00b00aa3a8c1d18eb508e6343c036806f00d6383c72e8d930372169400285a70b523ae475e8235092a0b7c2a34005800a0f3c75a84731a1e1c742e28ea3226a3a4c1e98eb303160b5438b8e73094e09fc10a471788e6343c75a80051d460f3c2e1857d1d6e1714005806b1b2601bc72e806d1c1e015488c822f0b4a06e41d187170ffa20343de876d079a04d40ee471d9d46002c2398d0f00de39742d2806d1c1e01541d18eb51d0e439c3b987a90f861c742d490ba8e3b002c02a8ea308e6343c0368e0f00de397474382d9094e39cc87387730f5220040358d93045e169438e44a79d46002c2398d0f00de39742d281b900d6364c02a8005079e3ad42e286250c92193c75c8eb7046a172c25381dc8e3b00141e78eb50b8a170c2be8eb722321c5e2e5862b0c1511ce00580551d46001475a83e107ae3acc749911b08ee375c23985930b56169c72e8eb903721c5c3b48e728a8f1c740ee4445881e13e2220d10101631104274844480173a8c1d18005079e3ad400580b11d660f841e985471a1e3a4c72e8047226a) (ReplayFast.packedGroup 6 0x6fc0fb46d78d821bc234cc6c10de507960de81e483c706f40f141d38376074a0e7c1bb039d07460dd81d083c306f40f046618d7e1b622e4c6bf0dad0a660e08298839b06ec0e6446f8d7e1b72235c35d1f950f0e1d283c2884701d423543b38a521fd2124c075225908fe039916a83070e9480b414380c601a46c4408586860cf417e400588463a8c04280691cba06f40318d930306092403683b3000a025407180e903ca07842ab814300510016002823f0766060c2da8047097e10021d9c4231d4602140348e5d0492052417883b2847f108c751808500d239740c1824900da08fc74382f12186026a211cea3010a01a472e8249030605fc1d9c23f1d0d0ec607a809485df026c173c013028d0ae60bf9034849b1614823422980de06f412281e48447088c19a82288493021470780671d4509060798094841703cc07641e787d642ea099c0f321fd02ae01e90ba810b00147518133010a0f7c1ea8eb31d2611d475d86ab0d3a414c7434085826602ac0a88ea3030600141248e87010a3acc35186a91d7a3aec75f866505ea197c2378e5c810b09247438133015605440028ea30b320e8c0c18be917ce09341d98dd7057239cc83b8e93007a021475e869d03ce3afc75d8e5d07260c9c19482ed05ce0afc1a782ef01ea03cc8af8d5f1b263ae40cd80a30c9609042e98283018a07e475b80b904161cec33083b085df092474380ab02a204cc15c8e7303063afc1c98329064e0b9c17683b31bae41dc749824d1d460e8c5f48be70fd2192c75c915d20421eea15cc13304923a1c1d98dd7049a0014751859907460bbc75e869d1d7e3aec23a8e93007a079c72e8d0f08463ae440c87ad0fd60ec43b485b9082e3adc312896083cf04cc1248e870306001434e8ebb1d7e01b4055815117d22f9c0de82f1064e0c940f081e707160e3c15c85af20190bbe12682491d0e04cc0028ea30b32060c332849d05ea397434a8d0f2251092609980ab000a3a8c2cc830f047e3974870912a847f0014357823f1d6504ce0558e0f0e8e02ac0a88ea3000a04cc73982ef1d661d2c12442ef800a1abc86b8e870b923afa124c1331ce6060c0218e0f015605440028ea30b322fa45f386991cba092474391691d7a3afc1c9874d064e0ca414782ef069e1c5c8af8eb90b5a192c37485d30482188a38bc18317d22f9c04a87e900d6192c0584699826639cc0c180431c1e02ac0a8806f0e2e0252099cea3000a04cc1ef83d522263aca099ce0f000a200472e81330ad615b488d8eba82673a8c00280ab0b320e8c87987a90ee644ac09983cb0f821f743f886991d7d20060c1800510023a1c3328ebd0d3a1a8c75d84791d65200600286af04923aca3ffc4dd09c3138421f442b8b0e10aa3f4c2871f9e0a223b7c37f1fa1076e03781bd20be16bc127825303b51d361c79180849b00142b5856d21f23aea055cea303060014055824d1d660f7c35786a30d523a1c75e8ebb1d7e0614332865f1cba4584237424d81563a8c002824d0e970f54889466580de0f22126c0ab22b2060c0c380051d4616641268e5d04923a1c1d98e0f22d23af475f866510321fac34c8e7307260c9c19482ef000a2fa45f385b90c4a1d2c8bb82868e97383c0c1871781e6462234cc0050b32343c2dc8eb90c4a43f2304c7a90ee517261c983288767060c002806d08f23aec34e8ebd05ea127480f424d830602ac002806f049a3a1c1e48716849b02ac124c0050d56172211fc6a51d7a16c424e82f921e9076e0f382e5069d02ae0028ea303062fa45f38dd70766093472e80ab07be1a8c3548ebd1d763afc32f8609211611bc75c817f03b6383c739819f0726364c190806b01e60afc15c8699049208fa34cc0ed0502426414380a90ca2089a304c00507be16641d182d705ea383c247854721aa0f2a237c00521163ae40ed8e7305d30e4c19341db837216641d1862f0462343c0ec85450ee61ea43e1880107963fe43044137833602ea055c24d1cba0ecc7518183000a3acc0ed83cf07aa3a4c2db80ab1ce643fc07990770e9502ae002818308ea3aec75f869d1d7a011c1d2818b1bae2fa45f380851c1e041434c82d705d242f43b787ff0e9a04dc24584d108de11a429a84f9021a067c6c9806b015600a42b1855910d21bf434846999bae04140c1818b000a166434c87e90ee61ea43e180050b320e8c09a83cc9ff3122c87b47e98306011c1d281b9000a0764118822f1d72364c875908b0c8a01ac2a68097078603bc23787af881e10d234cd0bd12ea1dbc3ff874d026e122c34a86fd09a1076e0c183b31d66062c1268e5d1bae001475185990746076c70787af1d7615ac34e8ebd1d7e1fa47398d0f128e415c75c82d70b5a1ba425f86988fd33aec0c1818b1bae0e4c193832905d20b4c7fc8e9307f6027407a87e89ff300142b5803d1ff245ba82bc0050ad6060c4a390bd07f61dac7499021903600f481047af800a11d4749803d0ada16641d190710f76206c3d791228417060c5f48be7082e107c1058d5e9ff716b48834d0f8372415a0edcdd703063acc83b8e93007a00142cc83a303b60f2c3dd881b030641dc74980050ada0e8c81041db83063acc83b8e93007a00142b6806d03160e8c24581db05ae0c940a5829b02063fea0edc1b9000a166468781daa0af08c43179056a1b741542dc5077808e)) (q (ReplayFast.packedGroup 6 0x381287ec00509c243f40cf8e0ca26343848958e0d80c23834896cfcb1c0d44ae86f90e105b243ac870859b00c20c8c3b887a50de6449e0cf8e0ca1eb0b6447850dda1be4374870501f8c2e1712743c00521ea3a1c0c39127203d444e32385bca1eb001488990f5208944a60378098a24b16a48825113a1ea43be0058005033e43ba81ac1bd0b5e447c0148295021927c6005800513e240d40c391252226351c6c78d810836066c3ff900f13dd449e05887ff1fd6169c8648486a22700144f890350016061c892819f1a9a38347059113014600e420d806301761cd439c87210f62434a892d0bd033e448e70683d11c1540d64f89035000a3a1c891510b89d214e2876c0392042166487650fb80de3a8a87ccd4d1c263834705859900c600e48769020a06b40d40c2800513e23a1c00580b109c2442c87d808701fa3a8c87c90fca06b27c485b4e938f461ec24f8d03513e2351c8928187031611d46c08d8d1b3a0b440cd8e92a24b27c481a91239b2a002c6c38d91091e2b86002853109c22b8288dcd9100ce123c2cc8e0987961efc3ec8531097527c681a800b13e2061c0c58475033e0b446e38e091c32444c74951078786162c24149f1a20e061427089f0a21b35740cd8dd493e340d40058005221a44442988ae113e2123c889cd4d0336371a888c19f1c2144366ae902d1baa066c4f8510ba216249a883d035220e01bc8868eb301f944360058be997d20014885c19f0a623842883c4e1206a002c00290fd21f243ee7048e8521f63a2287cd0f905b23af470850fd9c0a396c72f90fb8a62123c57050f9949a23c4816c5311d494036806902ca1ef194c2e250f58162169c89a5035a06a011c2c083c30a1a02c42d385bd0c861eba823ce1107b2383281ac005208e365c81a818b08ea36343558d9ca08f002c8238004a1e72f8c5f284f8a1df384c1ed8e0ca08f333c0c5904707b643ae0cf8e12a1cb1a946c65047999e3a9c82384750d563ab2870c19f1c09437e0cf8e08a1bb0b6416d8e1aa1af3fcc1d750d58836244a869d10b1225431e0368146a17b36441e88d8e801742f403682e7001542f600580470086060485bc7ff1fd61202845cd5508363962844cfed20a541fe82a90529ab33a0c20d8d58a03f407c75383e71d213ae6829856d007a1fb46e8cff30f71002e005806d000a374404d90cf02fe13847448e850a620f64570848d1d1e108c75c8e569ba3433c6e85075a0761bca839c06120fd417e2cd81d8a0af25e447850538ada16e2823ce8b07b63a12822cd9707b636426e8c00b00da00146678dd1013605fc6c68e891d163a1473680630a6240f62cc863920e240ee82884589ba313840028ccf001601b404c809b01ea05fc0bc8d591d1237440cd853113e140de0bf809aa06b36541f88d96a06318e43188ecea05b3a3c3518e8aa05743bc49a5021883611b280fc3db07a23a5a75fcebf0de5405e2c383c2a01b1a9c3578ed29ff318e431b8ecc9fd7139c277843e9fab17147e9c707013d3f46417881f0f953ade06f90c703b1333e6678ea507b63b02005c06d000a026404d90cf02f2002c07e8eb7037a108c05884e10b5e079488f822b02723f447438ebd1b2a3a9476480630b4241c43de90c501be028444c80289fa31ffc1d28029018610541e1843f0b16139c2414eb7800a02c42708eb71d7a365472f8ea51cea3f3e0318fcb8de616941178ebf8f8618240ec4ebd8a62293275dc6470b893ae637987bd0f46116431285c49d6f3a1c2158eb71b2a397c7528e751d86018c2d28389045e18dc3c14eb78a62333c1ec85a70b0239c472d8d910b8208bc30b8a229d6702c4751c2471ce716bc0f2400b80da026407a809b02f2433c00280b109c239cc00585810afe1212749c2ad13953a1e7438ea507a23a52743c3e507b23a42739ce731bb235847608ea503360f6c4cd4e738a62333c5264e5d9b9a066c6aa4e0f8d4a39fa6ebc03d0f71364e73886391d4d357e29090b092f30b5c0a4400d9fee003249dc979034a24ea687c57d0b79333e1f883d91d4d2fa649384e1a08614842704be78b5a44422d1c5a3199d25862d8908890d31aec81d482d8b36343a3b4c5690ed120862d690fa90371674886481982d64672062c5cd018920561ad8fd4876301041d8424180d60902005c5a700151ed631587b4901b016c88a4801874a437a3fac06922d11f961d190d28fc706dc81647dd8d7640f206cc6bf01b11f6e2c090448da31aec36841c5836e07120e4c1b703910eb61d083ac875f0e841d743b587420ed20eec1b903b90f2e1d183ca83b306e40ec46e18d7a1b82373c6bd0dcd1b8e35e86e28f971aec7e947c58d763faa366c6bb0d990f361d183cc8d9f1aec36746e58d7a1b923d5c3eb01551e663d587988f831f943f147a98fca1f1238fc7a90e3d1cee3d4873a8e671ea439947a58fba1f023c7c8150f1d1c6e410871a89b720b426d4791905a1e423d1c80d0f951d6e406875a8e6f206c39b471390321c4a26dc7db09b50cbe3d1832e8f431e94197471b8f420cba006c71b00191c4e389800c8e3f1c7c00647e98ab617ea3b9c06322b91d3625e90b685ab062c16a474b87c2455a3a3c1bd20bd1c5e3619074838f15d40e346f380d241ca36dc6bf0db51bc61bd90308dbb1b0481b46d980ea40aa086c197021919a6361866883ef) (ReplayFast.packedGroup 6 0x1eec39b8653042a3a546ec80f51ac2028c01c841b0176069c6ed42158ca6002c1e780050e3203741fe913d01ea14c437987c30c121ef43d190c50b4a01846ed8459082e18944948d49083610646b2857d209a16fc6b38553046a17f40ee8279042935260308d5b0146107406f8e99046a15f48268e9a925335346ac841b08323522329c00b079e001438c86f30f7a43143dd87371fe6018406e83fd07fe024c04890ef1d2a194c88844e189c224a26a6ce830a621ab435384591d3a3a7c31291669a933594353857d225e35a238cc00b01ba0ff41ff83cf000a3a446a68719011203d46ae80a30836352484f91268e33374c38c4d4d80160ffc7528d4d1d0a05fc8934d4d8d5a1a9c7568eaf23223ac225bc7bb1fe60eb2187ce191c35040e75386af1d0903760058005096e03747498dc721c24444875800b07f60f3c00286f30f763fcc7658903020603d40cf8d4c8207002c1e780050de61eec7f980630f7a43141fd8ecb061e437c0cf90f90206000c06f822b046a385c6b18e1c8207040c823c41908d90c3e478830f11cd371e8708093079e169437987bb0e423fcc3f5911107f6061c0c584cf1d9643ac8958dc7007a11b448e844d20a53b2e0cf8e0a9d27037489347cf9d823a2416c90568e3f3a4c22a40dd896e002c1e7800500da3b141d887cf00c63b2c06e8e6121da355206ec00b0756018c00283a300da0ec41e781b90b4a1bcc3dd87c30c12037438f4ecb9d96397c1fd8e589d97018c1d1806d07620f3c0dc85a50de61eec3e186090e3e411c1fd80dc8f9f396c7638ec500da06e403087cf1d4d3b1e8998ea49d8b0f3c0c0817f1d82397c74486ab00c21a947638ecb1d921fec762881b1d4944f60028531226312ac2a0891c896f43bc2559131096e12cc2708a5ea26300142558531227d4436255913d0a620012877c0050956002c0498531227942f675386a30d5244c475742e985ea0ba26edc6f320a2114a6eccdd900da44426ecc3b1012a35840218ddb1bb1194e0bc8dd9007a376c6b08ecb0ca60ebc20c90bd1d86028410b80df205b08ac1424ddb807a028c20d813685cf01b41734dd39ba60ec238ccd5d0836028c8168d490e32010c04a8dd380da449a38ccd5d083600e438c4d499aba00e488680bb1ffe0eba38ccd5d01461cec8868179224d051e8778d46820703d47058e1508da085c20b814c81bb3fcc03081b9028e052484f810305ae077406e87191ba6356c01e8d489ba7240c01a8dd29ac70e4c32582868f9f1f3c6ae471f80da0ec46b180a3028e427c0818ddb006a1c7a22dc7a308b5386670b8e1d0ff638628a3c06d213d44fe270894ca27b138448e513580ca09b2162c2c508fd1f3e1d080a3120600e489a87ac85cf0b9c04a473b88a602ec39d87cea26b1c4c0818146a25b14848565123a24639aa87ec06121fa3a947e58e74a1fb446c7e78e850d5a1a9c756912d21f9446e7388e6d11e61ab488d90fca2670fec74851319d5a44b675891238ff602c288dc0611ce239f4740881b0ff639ea87ec0611d5e3f2c73f507fa0e618e483f4007a0e218b400350efa28a240a86ec7eb1bab1c8437946638cc61a5a055c76b0ee23fcc3d286f31d2202ac6ea50bd882e106406982171d85415e3528ec90b360c8c3558fc51d8e3b2c3f5865f20a63fec3168ec4a08f3a9482b8e5ea08b17344005021a0a21152743c1210219240e01c90208ff7197c7fd461180c63f2c87a8e6c89233fb41d6400b8c22002c22bc9470346266a220c4550b72105c89e43cd9cea124473f400b8c220014220800b1b1201bc74390bc8017002c2208d87120618440028065208a364485e85a50b02407c20b89f109a217146cf852b0c4a12541e6905108ad110630887fb21de01bc04d8041013a110407e4e87808e026a3fdc61121de240c005800509a214ac743819f0ff5407e0238eb78b020f0a3fdc0630b8a18948918e05008e160489a85a5078627c42d384171c36385c22b82350f8e3f1439087fb03ba0f34344860c9d0f002c8934be78c2e02c2570c59b0b4a3a9a55cc22f1d6d240e00289031b2a0f646c84ab380de026a4f8c5a90b85240e002800b033e411a308c00b000a27c47438ae1030e062c4818d811b1a2f9c07a8d8b0712184480f8d970b5643241688d9d055a2acc7ea8ab9034e272a80fcd8d1b160e2431c8a3f149e3f4c5f4ca4d034e266a308cd8d1b160e246c38d8905b218425f3cae11206002c74389f1008244a46c38d891b22062c571d0f51b19240e5708e8713e20104005890315c6021c07a9127203e44b2571d129033e449c88d91330161240e020890300de44a407a819f000a384c70380b10c7216bc52789278c2e0792481c18b224e240c07a9130920744ac03180051c0a1bcc05887ff0f7a23c43d182d721ba240c49384590a4214f43128be69207069c4814ae195c636440058d871b2a123c7438ae095c72b8c743800b17d2021c87e901f8b56079480f80b0a25b067c88dc063225a3812571ce8702a2002c0028ae31b0e365c88d8d94a27b159c1e14e099c22123470d4ae39c12002c743806f17d227c407a8005016213842d781e50c2e067c7088e131c0e14c431c8ae29c133a1c0a8800b000a43f46c38d971b1236546c8859b00d2123c704513787961efc3ec84baa1fb3a1c4f8800b17d203d487e4e0d9c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x447c16b85471b02010c15e815f234118360628d910c16361c10a8d95091e178c6c681651295085600580ab018a178c5c08b7f07fe365c10a8d8d0cca367c34e8d9d0c1a368210ac0c5001602c41ff82151b2d182e2f180c51b2202ac037800b000a108c6cf860b1b2a0ffc6cb80b10b5e447c17890e48c17108c6cf83cf0c16365c12486a71b19182e2118d9f091a14c42d0806f0c1616bc88f82f11b1a05d44a5460b9b3618b481d83c48bc7002c06290ef1b2a0ffc0c58d971b1a08540584545863a0e52270c4170bf112de01c841b08b711543e487c71fe61c8486943b18c7218b473d430f851e0b2a174c5b103c907d623e82cc8207043401440c581560314332810300c60014037800b079e07d41ff8249016244041d882e90f7a41c41e386811c12123c76442e984921e8c25b82e883eb02ac06286650206018c037800b079e07d41fd80b10b5e1d1c88f822b05e20c3c83883c70b321a04769430f80c61eec3de8ff3218a067c06f8e131c16000c85d41f5818a02ac0fa82e9833e384415fc17f223107d6174800501560314332810300c6002c1e785310c222fbc5f68ed303ea1a7c24681db1da2138476a82bf071e024c19441f583ea39da062c0ab001603141ff845b0cf2108c05886052222437c356819f061d116e00583cf0156040c06283ff07fa0b9c2d5800500c602c406e845b1d2a3b2473a8ec30b42106431b902120e1116e06e85310a8a3a3c7368e831d1a440c20c863708b61ef22a2c6ad0d4e3b6c76f857f0c8e16fa062c0ab0bc60ba42a28e8b1cee0314769842321d5031600583fb1d2e00140818063079e168435090711da23b543de87a3016203147fc8ecd083211522a2c2e9001602ac08185e307f600141e787190a8a182a38cc423033e1514703460b9c1e39b22f1c5e31d123b043528ec9084644422f1d00d084643ac35790de8a8b018c2cc863920e21ef439085e30fd6414c2dc8ea11d0615142b586a50c163a7474f87fb1d35184681e86108dfb4144838465389da13dc21f460b8466182a0facecf206240ec3b941038156002c1e780050ca6040c7638719075615b42da8be317ca10040fa818b0cca3abc34e8ead1d62183605881db057e0e3c19441f58c723a1435286ab1d5e3ab475885b10cbe1fec3488eab0dbe1654119860d203216e2081c0ab0206194c00285311d4e16ac037911f03ca0dfc13081bd0e7e1cec35686a71d5a3ac4757857f224a197c2df86ff03ea1bf446a473f87121cee7428249224d040e05585b502061a8c3328eae8e333a9c1ff8ea48ca70ba473846118d5e1a8c73686651cfd0ba605582e780de3aca0a1c90308361c7a05dc6af1cd902ae0558d89000a002c05d81431b2a36441e78d8b07fe365c31c83fb1b1e16940a3d0dd20a5050e002800b079e02ac6c480bb1b1636440a1853120e9050e31c86370c62365c6cc80dd1b3502ae0a38063000a02ac05d800b079e050c72a82e71cc20ffc1fe8e5f1cb214c417484590f921f1c7f9872120e21dcc2a18e6501ba0eb420c8e6285d3001431b86311cc6037473242e780c60f3c2cc863920e21eec3de8ff30f4611642988e5f07f639642b687b9007a37348a390e08287001405d814700c602ac00583cf0b4a1bcc3e1860905ce0ffc1fe82e9045e050c88880630de61f0c30485a5045e1ef40a187a3096f12dc2988458896f18dc31884b7033e037470a44b7833e385a174c6f30f86182473a8e6f0a62376c20c8e7905d20ec60cf8e0685d316940318143046a037473d42e780160f3c0a38fcf00160f3c0a380bb015639dc1738e7507f639bc0cf8e0d00da15b437987bb1fe6375c84f8dce85cf02ec73b800b079e051c00286f30f7a1e8c25585310802376c22c84170c4a18cc3168e791cf63a042c385cd0bf21b4c3548e7c842f15cc0518039040202f47ff891283bb08bc03080a30072106c06f873f1fe6244c2a18ab8828f396c893800b0156051c1ff83fd00da427c85b41478176002c1e78005217a3b1c7538e711b262b84829905520e5050e4bc81dc8157002c04980050156050c1ff8e5f1cb614c4270848f091a3814734817f1cae1ab48918e66828700140058093028644347628dc6828702ac72d40dd8b4e15f432185be815702ac0bf818b21de4442055c0bb00160f3c05583ff21f902ae03083cf015618447e58e0d22363b12055c061000a024c1e780dd1d8e3b140a183ab030e39c45708ea7015644520a1c7cf1c21037648d84af226102ee05d8d8900160f3c00280dd1b2a0ffc1fd8d971b22363c0a18147042e15b425b86f2842f03d420b8419029a085c6cc42158d4a1aac6cf8d9d0ff636820a1c18103162b8c6c340dd817636240058005095614c46c8814301ba363410a82e71b0e123c0af89850a7e0e4c4bb81a512710b9e29883cf00da0ec46a382e71b2e0ff46c7841b1bb50b9e06e8d8d0d46367c1748da0842b16941e7815102fe361c247913681bb1abc35686a71b2e36746cf91911b4102ee002800b01ba02ec1fe8e5907fe397c1e78531042a0b9c04480f52116355405180390e76397484f90e085cf0854002800b01ba0ffc05d8e5f0a62396c17384e1091e381210ac005001603741ff80bb1cbe14c472d809309c2123c2468e051cd205fc2d48e570d5a399c8138e6a8177002c06e83fd07fe0f3c00287190de6) (ReplayFast.packedGroup 6 0x3f5439d4115848239441148035062e03bc08a43179ede070c78b8d7d044610e40fe841b12b109067b782291f4e00d478b806d04821d8c6be80ef1b863e841f2876f1e860e240ba87c70f3a252c6ff8179062d252e01f857b0f720aa440cc7b70486072218bd0af20160a6c16b83168f8f00fc2bd8dd08edf05fc7b78fa71f420f94036876f1dda0924200809a8edf00d478b8fcf1f191d8e01a8f17007e15ec0fe842f0eca40543dc80b51f4d09060e182291f4e00d478b8043008202346ff8d7d044607f40b5893e84533e9c01a8f171f1a1dbc76c82290056011c0208f6f1afa0f4c0fe824084533e9c7c682290c170f647d042299f4e08a43b7860b1f563b643b1857b10311d8e3058fab1db201b43e38f6f007e1a043db8243039202540bc817f0ec520667b787c780da1f1a3b1cf43055237fa305ced90c1600d478b802b008e01047b78d7d03fa1d8a3e7c6390f6743742dc476f84523e9c022876f1f56182e357860b1e851dbe02282291f1a01b47d380351e2e33bc67681b50b0602643058eed079e3d0c7d08389057a14c47d6891d122a169c29f87070b7d1d8e1f582408eb701b404c42198432073239fc46302190b9e24783d907950a262d3911284db011411142418af610bc7f887b884533e347d382291ca106d62d585830237447c0f281d30ede074205cc58f03a501961b08395067a089201ac065006a0b9c776403580ca370c136811b1f4203d46be873f1f4e09046ff816b033614c401a8f8d0146018437987bb0f7a41d439b90c50eb6189405c80df036a07e411583870505046e13682411bfe0a247d5811b00da1f1c7b7803d1f423e3437987bb1fe61ee41d785670af6106c76c8d7d008a1c6610881d08237046c728460b80da05fc04a42898e7e3e9c38c80651b8609046ff826d0e7e0a2476c860b1f4d0a262cd8fa700c200ec2b78763207e1f8c7a181f905121fac7e281d9045608d41428fad0c963ec2144c5b90c4a1d1c14447638b361d748098fc50fda07642dc822b0c4a1abc1438f430e8f0e4c7d8473f84da09046ff873f07f60ffc7b78f8d1f5600f42b680d28e7f09b41208dff0e8e03d47d08d7d0e7e3d0c0c5894702a6394483b8f6f08721d2620d8a488e7f09046ff816904da01946e1873f128d1d1e03287439b86027439fc1810c210ae63dc8f6e84db3e841e7826d1f5643dc7d8426d87b63e32120cf8d04823e9c02180651b8609b407a8fa11afa1cfc3a18eed21f60ae43b98fac8e8709047d3826d1f421cfc0328dc301ea35f402182b90de51cfe1e8848885731eec7f9819f1ca2433c83b83ff1ede240c7d5426d84823e9c0c3804305723bb4136809c891311dc7b742b980de0252136c2411f4e0ffc7d580651b86018c2cc83cf20e21f0c30482b900da39441368f4300c6166483887c30c12076440d822b1f5a358c7d842b984823e9c0c384888483010c08d8e5100da05e404a80651b86046c7288f8d00c601b407a8fa11afa14c41ec80a304823bb487d8fad0ee61ef486287a301be1164115862d20523eaa120c3d900c6041c0bc806d0b4a1bcc3e18609028a0b5c191411b80ca04560cf8dc281a745143dc4011802203b205ac3e51f410196079806b00ca02d47b7804707f6026205ac06501e6090401580450086010476c8dff1afa15ec05a83cf07fe3e347d58fa10b321cfa05ac09d21fe05440c08f431ca20aa40cd8105022a0722032c0f300d63e9c3a38dff01a63eac11f8eed0f8e3dbc01e8241008a010476c8d7d0af61f3c04e815100ca3d0c15481c90ec63fdc0cd811a80cb15ec01e83a103720ae4728810500ca20643a187491fee1c4c3b287b3085e02d41da47cf879e1ee48a28f8c848303cc0358099079e09023e3c04707fa0262069cfa701e61f1c7a180d31ca23e34114c4a5091e246a069c7471bfe034c6be8035045203cc03582b902fe0f3c04a8047008a3dbc76c856d0f563ae43db862504863ec4217839303f20a223a3c0f300d6010c04c8095079e06141208f431ede0ff439dc6af1f550906079806b04821d1c7d5823f1dda02641ff8f8d1f4e1cec6ea87ad0f9e37fc0bc8e51094a123c4a5830706020b6451c47cf807a0ebc3dc84170af643341088ed88e773e841d5873a8e8f1d1c114c5930b3608a4776474781a61d1c7d047c78d5e3e9a1dcc6ab1f5d034e7d087c7014a0104079806b01320f3c0698ed90ade3e342cc85b90fd63754776824501d9034e035804101e602641e78fa1014a084406981d10a920ee41148f6f0f9e3bb24a5c1851e851f1e31c8f1700d61f1a494c0ef21311f3e2cd87470f9e414c31c87c71e2d1f3e3f58dd51f191f1e077862d1f5a092c84c4747875635f421c841b018a18e478b80f312311cfe022804300823b646ff8d7d120603143db862d0c72090c7d68fb11e2e40fc12580f31ac63d0a39dcd7d0872106c48c47198d5e3d0a340c03f0f7118460cf8e508c1b166c83f460b873a1aa47d745e38e561ca48098fc5039210bc0ec832306a60a8c0f6836d0e36151e3c982e288831c44384838b0de90af62d2806904623afa10ac59907b641c43de87210f461fac22041e984aa16bc0f441db84aa39ca062d089120502ae03390f080170314055800b079e36442f1860b1b0e019c10a8d95091e18343328d9f0fca1efc85c80b117022dfc03785af03b6)) (q (ReplayFast.packedGroup 6 0x3dbc7d68f8d0b3a00d46a1800319de33b403981b520f63b620dac05303691d0e7d68f8d0b3a00d46a18033209d122601a8d4307e60fa42448fa68c23167c8654003816a3c5c7d680351a86370c0018f430e863f144068eed049218423a1c0031e861d0c01a8d4300ae1ca44bc807e8e8700d46a1802b006200bc76c8dff0e7b160c08bc2c103a5000e01a8d43016a3c5c7d68117000600cc0178f6f1bfe11dc7d381770e7a1ca43a180828e7b00d46a1823300ae1cf2406c59f101935961558d64822f02d478b8fad046600d46a180571ad21cb43c381170c623e826b4c0351a8601fc03d817702da3e9c6ff84770e69359e2bd89129acb15e40e44d638af6435205ac979016a35f47d680351a863e346acc59d1a9b00b48274301851e0bfa0e2c3cf0b89037e01a81711a8502d67d08fad006a350c05a8f4301be3bb411f8dc3038a35347d381770602020a6a6c0351a8608fc6e180570b563eb41408f6f006601fc180c7290e421dcc7c642818b020fe42e141c5806a0a046a140df9e863eb401a8d4300b6167c0e28dc3046a07643b68771218a434406f80031ab201ec1f483f302da3dbc7d384771bfd07167d6859f01e23d0c01a8d4302e20714140c3dd1f19071605280351a86016c7a190690106394439480711f8a076411580ec816b1d1c4bc8fad006a350c14082111db200c40e28eed047e09246e18e511f1a08f405a41c5806a350c4bc828104223b6401881f91f5a016c2cf807f006a350c02d80310e561ca48098fc5038a0c8c14d82d706410a066a68d6306020a047764d63806a350c015803103a23b62140cfad0b3e00d46a1805b1ab2370c078828104563552398c7310ee135364bc80351a86160c6a64d618b023dba6a6ced9006235326acc59f00b608d46aac07f20ce07626a6cd471f1935264c280809a8f3eb401a8d431703167482749859ba21caa4bcc0351a861e7622d8f8c8e870fcc7d047359ede0fa47d0471d806a350c22dc3dd1f4102d602b80b486030924728823f1f5a3e3411e8dc3006a350c02b8fa107ba02d211ec03502b6350a10cc05f0422074485985490a960adc38e823d0032078c0fb82eb069d02d63b98fbb00f9017e15d8218806b3e3402f8041016a0c047a1818b006a16642d28fab1dda0ffc559403580be010405a83011e8600d47d583ff05aa03bc86783178c22370a01ac0351e2e1e7418b806f00d63bb46e190731f8a1fac0ee8fa0862f017c02080b506023d0c0c5809b0f3a02d401a8f17079e0fec7d08f6f03ba261457087ea83bb18e41ed85b880bf3e8401a80b506023d0c0c5805f008e0fec82e405f806a3c5c6be87431ca23dbc1d080390836116c18b8dc30146017c39a806f1f1a3bb41e881dc8e6b1d0c7288d7d016a0c047a1818b006a3c5c253809b1bfe01140828ed9036e07f4389873501790c5e05a83011e86062c3a18e51006a01ac253809b1bfe01140a983171db1116e05a80351e2e0f3c1ff8f8d1f56019c31c845a8e8735f405a80351e2e41dc7b78743079e0ffc7d08fab0836240c31c871e8e8735f405a90771ede00d478b90cf008a3b6411181fd1f421cee20d8439142503ae0c080ea86031cec4bc80b507fe0c046e1803501fa010486786108e7725e405a83ff0e860c0605a897907fe01ac180804101de0262180cd7d00d602d44bc83ff006a3c5c3a08dff0602066c76c822303fa2642180cd7d1bfe066c4bc8307016a33bc676873b0f8e3bb4728830105b2265a4bccfab12f23e82571c9131fda16e2570cdd51dd926161f380351e2e18e40628d7d0082414c3f58721016a01bc838806700c639446e1818101de02524bcc0351e2e02d43558faf08ea3dbc4bc83e70c7203146be804120a61fbc3c389851db216340e881f9071209ba4c2c979006a3c5c05a86ab1f5e11d47b783e70c72414c3f69013207e11e46ff497992f23eac2cc8f8c92f33e844c289791dd9261605a83ff0b260c1c6778ced00de461c39d8f6f0e82432476c8dff05a20aa451683d11f1925e62d28f8c92ef00dc0fe842e929700f415481c88f8f0ffc02290ce8f3b02d42b6856b1ede11d47d7476f8b1a074a305c1271f79045609d810c816b04547c68fa70c1602d47d040d380da40da05acced19de02d476c873b1dda160c0698f8d1f4e00d478b853120ea189431885c10b4e3eb239dc04500de06d2114c58303a1034e7d08f8d0e763dbc114809301120f3c05a8ed9008a3e9c01a8f1719de33b420081b50b063bb40e980d31e863f3c6e180ef1afa10e40ba841b1291034e39d8f6f079e02d476c839d05823ebc6ff8577007a034a39dc3fd022b3eac05a8ed91f4e1aa47d786af073a3d0a05ac2291f4e00d478b80b5022a03bc7d08d7d006e07f47c683d90e760ff47d5856f0c721f8c2cc8763a0261fb42dc473b9f4e08a408a8fa101de00d40e182231e2e35f40fe8f8d07b2284208acfa11b8602d47d38531022a018c7c64115822a1d8c39d8faa8ec73e9c01a8f1707e240f47c6473b9f4e407c28690431f1a0f64526416588be425a08ac0351e2e0f3c1fe8f8d207a3eaa05acf6f1f4e02d47d38165045204540498fa109ce3af20b2c115030a0592273c507090209062738538822b09047288fa71f42057c08a41659f4209047288fa71e8605947b78229006a3c5c1f2811501260e242988a3f149a) (ReplayFast.packedGroup 6 0x15161bc85449c3303a412b4e178a2a1e7270ac27b04d5384e28485389c1b031c7064e1183de09cc074862107060972707c6070dc9383606080289c17038c05644e989d210d2704c7530341381628e879c900f201c31d4dff8a461be429d475786de146c09a868303420b8c3ca87569bb7078c30e80b09bb316bc0f14dd78a3a1e5a6cac50b1b29374e0ef80e504ad373633e86e28ecf40e41be85230dae16b43b3492786c209c44934be988be128222bc45717d1371e0938dc38cd60b3a6e0c4cb0a7d368628590b488af365c22b4d9f89be410a6cecfdd024e0cec1674d9ba21610d26ccc4c52085365e2838d958996410a6c8c5210a0e14f26c6c22d05c1361e41387c10a6535f62f980cb044918fe31f86e49ad317743e58809040935861b1894a9a9b20bc40f87c49a930b4c1a182209a8f02bc0ce4d4386fa1c041cd4cef8cfe3eca676c5e1140d2b867f286cc92f31ad43918830929709d4493c37b073520361bd825c8f431a24371479d86e21e5e33f86e2856b07ec15a475f851a1e2a28fc51f097a14ea3a3c04501351cf64d181a3129d1cd66e0819f1c911c761bc83191f69170602781cc839f160c0e7454386f20c741cc44899f760f2a1dcc57b12ed0c8e2c1804503a10b1e0b6894b0ebe020a129c0711f7d08f62d281d88477416c4bb41e980e607a20edc56f00621cac39490131f8a1f8c0e4905f06a607b40ed41e78062416c3a141db8b36016c82f8323051a0db406fc23b0f021e8202fc59b0ade18e42dc40359f1a037c76c800300be06d477685a512f200d483d8d4281bf00d46a1879d01be3e32083c02f21ce41640f340df806a350c06f8dff005e000c02f81b522723bb206fc23d1f56000c0ed80351a86017c0da8eed00b6013c39e8f4304a6041c1dc872901be0b1c04043b98006017c0da8ae0847b00d46a1800300be06d4776805b047a0ee42a18dff009e0b241608faf03a615ac2444543847a000c02f81b51dda00d46a1805b0b810ee611e800300be06d477680351a86016c7a1871d05920ee2163c033005a3dbc6be80a5203908f601a8d43047a05c47a1423d806a350c11e82c102ce37fa11ec151047a3944163880d1bfd0b1e0ed81bb00be013c08382c703a607342a780292106029411287470651076e01a8d4300be01c4728815b00be01c47c680351a86076c7d583e304a6000c0da8eed0a8600d46a183e300b60b0438ecdff0b8300bc8844543806a350c02f8f8d03b63eac1f1800f000606d4776805b03a6159c244c58f1ede00cc6a442538006017c0da8eed1ca243d47a141db8b06000c129904c836b01cc0ed405f806a350c2448dc300ae017c7b7803300fe1cac7f990e31f5e1ee402f8f6f036a15ec1648ed8891300d46a1873500bf06d402f84771f4d07163c58775040d017e0da8fa10912017c01a91531a85017e3948721036a017c7768fa10912071222dc58f00a6074218bc04b03a107163798f8c836b37fc0e28fab006a350c02f8eed036a166c4938f8c85731e5c24b41c5806a350c017805f1dda370c02b8f8d0b4a071478b91150ee2434422d807e838b00d46a18f8d005e370c02b871d00fe000c32481c5000619243958ff3006a350c01785c10ace160415c4219809e1cf202fc2191f56017c7a18249062d017e01a8d4302e208647d580351a8633b476c80311b86015c6b4872b202635947d7857f1fe6017c00185af0a860aa46ff85bd079e11f47b7857b0d0133b610c8fab00be33bc0014543806a350c018805700f61cac8098d651f5e15fc39487210392150c2de80351a86015c6764cef8b064132676c3cf1b0d086610c805f006a3c5c7d080ff209126162c7805302350b1e02782c7215d0b26027858d0592074a493c02f209d1d0e2b789768577261403f42b786f23f7202fcdc30006017c7d582538c8e3ec202fc0030b5e017c49380351a86015c03a8f8d1ca20f8c2cc81612101017e01a8d430c4a000c2d7805719de33b47a182bb03c6447c129824f1f1a006c00782e51db2017c1a782b7053215340e942bb9e861894001861705750bae3c3826880bf00d46a1805705ca3b6402f8d471af90b962cc83e30e850aee17282eb000616bc01a8d4300ae079400c800f1f1a0f8c2cc82bb1db21d0e018856f0fe50aee6778ced0576351c6be805f0e85351e2cc80351a860f8c6a642bb839a074415d854b03ee0d3a2e9c5d303ed170682680028433000c12385af1b86351c7d5864903c63e342e082190e56404c82680030c9200d46a185670a96160c2bf86231db23ebc2948381006210bc0e482ab0dae07e47a183930505170601a8d43079e0f5c6b085c09a8f370c01a8d431b22351c10cc0351a86015c6c68d7d04323b64018807e8433000c12385af006a350c6778ced0422012c0f281d1043201d42c78f431ca23dbc0b08d93806602026c8c0351a86370c02b80351a861ca43908f8d07c6126a6c7c56f0b2a18bc3b189769b1b00b402b807e9b130b0c0e94d87a0e23e326c0c02d0b2a18b43f9c7f300fd06d601a8d471a85000e0018fab006a350c0da8d4787ea3e82406c03502ce350a3a1c20d069d06d67c68fa1006a350c02e8fad00063eac0038d470ada15ac0178f6f1f5e11f46ff40078b2a001a05ac57b122610bc20b81f92129000e7c6871d1f5a3e3405a8f1700060af477640038e86))) (q (q (ReplayFast.packedGroup 6 0x30f431681bb17b206f46008b4f006e2bf44d58b1300b6210403f80fb01b6076a4d5c3fb08ad25de61a8b4f09ee1394616843307ce031431285fc924330d45a784f709ca0e94616843311a7106c44f417780ba05dc04047db834a234a3cdc2d7126902ce028873b0afa02cc2df473b89ee13b42d3843c8bd70f4422b43b980fe071e86b872a826f0fcc22b40b38c9a3132028c337069208940e380b318822d3c09b8c2d0772014c0288b4f18822f641018b99066e0d2411284f709ca0d1421a8c35083a11d462382d3055e29da1dcc047162630e41dc83f318690ee60298bd904060ef4508413781662d3c62081c70ae6107c1dc8203026e2f6221bc58d090d04de0228b13026e0f5c6184137809e2e640228b130056244c3d887b70e721ccc21b807d001204da21bc04f173201140b38b128773139427b83ab086e02cc5a78c41066e0d241128eae816702cc0e383b9165a011419b8349044a1e6c63e8b690bd61cec65943b981660cdc1a48225038e1e6c63e8b6900560ee466a8c9907de3aca1dccc7d0fb631f41dc8bf10b0625dc3948721124232643798c190b5616fc31284b7196525de03f892180ba32621dcc3b90eca40543ed8d6319651f6e1f48cb28f3700ac029804700a217ac5f88b2d17620ef43ed802b193201743cd407b80b2055403d47db8e56404c217857919d211d46648c9907c22842389c0a3017902ce19b8349044a071c75680b30e26080427b84e50fb610d4590816f883a05ba3edc7130402011c02187db173e1fce0cd89908fb7139427b8047086e3b0a389c02b1602011c022804316ae17ac5a3871316ca169c76487db07fe43223edc4e509e61202389c7e30eca40548238b5e876b1c7c48940b381662d6c05981c7076a0f745af43b58056017403f872b1fe6404c3898b470aea0ed2389c02b032e066480e8ec0876b17ac2178b468223017431a856907c616643f940b381661f6c27b84e5086a080403c8337069208940b740b389ee139421a80b3040201e40e3833706920894088816f82022482088c05d083a3ac465780530c6a0b9400240b384023ab40e3802b066e0d2411284f709ca0d145fe81c3036e15d44bb875d0eca43440b78435076a0e8c02e823b00f60f5c1ee8c73197201441698ba7055e26ac53b80b302221c4a1dac16f0b4e00ac64883b50c8e329a648c57512ee1d8439c82010476002405e87db883a32321dac57512ee1d9480a802b19221f6c1da8c6e992313942798c9107da41bc637416f8aea25dc3b08739040200ac0b780bd001208ec1e7857f051233041ee8ca682df3ac4028841d0aea25dc3b290d108ea2e9c655816f01060f846464ec989ca13cc2434bfd84023ab419b8349044a3b245fe8647142e18dc0024ec99d5a0cdc1a4822509ee065c2728199203a160c21b82011426469420f8c88842f107c10b47f98ff240544894ec7a0261e12762c2f121853b0e1008eae9d832d5c2b98eb112253af61198268876b107c1da4eaf883e284a506c2311419071e0e38ead89ee13b421e45eb8bd63ab45b445eb83fa08045f841c7866e0d2411284f7032e13940cc81c718822d3c2f58bd904063abc76284369d5f2f64101819703323af420f8ec5185917ae19b8349044a065c0cc8ec0838f17ac19b8349044a3abc27b84e5086a065c0cc8ec304023af4758841d074a40746078c8d005200142d280690aa2071c1e1875d0e2b0f3c38a4ec3832e06647618b4703fe3af47588ec5874a22240144ec3832e06640dd901d00523ac444f4ec183a206ec2a780289d7b065c0cc88b7117200a2758ceb1083a10645ab4eb196be107c63945eb866e0d24112819703322da42f5802903762fc40fe88888bd70cdc1a4822516d213dc27283a5086e31f42f58bf103fa22e420d8cb29d5f065c0cc81bd0052153c7578b691d6207445f84eb38b32413a758c1fd11153abe27284f7074a10dc75781ff0aea22e47588b5716b600fc7598b650c6a16641ea87638ec61f8a759c4e509ee0e9421b81ff11723ac42a791a516f13ac61d2841f083a31ca757c54f074a3abc10088b9083e07445ef4eaf83a22d1a756c1ff168d17ae2a781d081b3143c1b380d88bcb17942f585649d5706fc0de82569d4f0e941d38430888f149488e844684bf3d6c69983d71ee5096e12f833d04b51f7627d8d870fb93a4e2f784308d1f1a3c7494e858a16148c37c853c8eaf0a343ab4dff8a163a120f1c5b103c51d9e27e87c4850b0dec14244c58e020d8c28586611bfe3a9426287669d4b0d8c38285429d430d8c7fa4e9f86be0c7c1cc4e9d80e6078274dc26303da177c74bc0b7040d3a563038e8e9d27050417f4e8f86ee14743724e8d86fa1bec1cc4e8b86f609d41ca463f889a18fa744c58903a1395e1bd8e569d0b1c147fa4e838b8a3e52739c55521d139ae28086ce838b07b40e24e698d7a19fc14688370dc5077e0ef83249ccf142c38290b49ccb1c046c84e63902611aa730c6e71f7206820abc70102ad39263c58775040920ae3ca832e85470a8c0ce451f9c9220ac0ce44d78a0e147a210c42109ae14ca72fc6070dc13976146830b0565396e3bd8727033939661bd82770735395e13a8fdc9ca307b413182069c93178428086d09c3b14043ee4e0b881e10c22f6c4151c15179e345868d0bda179c2b24e1b811a04026e6c5191b99) (ReplayFast.packedGroup 6 0x15455c473b834620e239bc3eb08ad12de2a7855100510bae1ed83e718dd017e02f823b9d5a06d432941478e86050e17587608167106c11d405f80be3ab2047c1a31281017e02880b3028612dc3f983370692087c02f814709ee13b427284f316b643cc64a81fd0e8618e43b29015120631bc653808f0c8a22f20e3cbd5045e2dfa047c19703320e94023802880bf13dc276843f109a0cdc1a487f3043e12dc0a180b300a213dc272805f1d5a051c0e38433011e0f6c30bc3d118f1023e30b8457011e23e448c80b7121d185e0cb81990c2e00a20e3c1970332011c01481c70c2f115c30b81fd0e6d185e0cc8bed0c721cec076861710a11cee04986cb90b60b4e0d1886a838f0cdc1a283db07b22fb4662847508ee07f466e8bad05a60abc45a414780a20cdc1a487f3043e050c2be873b22c6190c83186ca80bf13dc2768b4b168e051c365805f16ca0ff40e3843c80bf0f6c86e805e828f065c0cc814716ae161c02383c300520f3c2af82bd0bfa2db43228b78828f16941e882bd16da458c5b28639028d213619b83490fe6087c25b80b300a213dc27283a50a9e157421985fd0c4a21345ab8b4b07a2169415e8b6d22c6051c5b2484d866e0d243f9821f00a213dc27283a5086612dc2ae854f0bfa0e9427b84ed087a19144698c888fe713dc276843f096e06640cb901d09ee139421981bb0286011401487f3016601444268b5716960f444328457012621b40d1885c90cf219c0d1887e90cb1694034819901da08ac75f484d8332065c0dd8045005240742c4884d008a13942798865073a074c160848690cb0cdc19f839518a20e2444a484d88360f44426887911b2024c0d188648fe7050c19b833f16b631bc20d88790336068c0d28ba310ca23440c28394896f050c0288197067e066425b81bb0b12011401481d310da068c0d2885d1fba225225bcb5f028602cc1a48337043e00140fe84b70e6f065c0cc8889111600a225bc0430fe62e9a1dcc3d508ad08ee1e8803908aa12dc3e48009017b1cdc05e41c78afa190c65e41438166050c0e38051039713dc27680dd0879071e0cb819916ca2ca46578c95005a0f7402e8b99038e07f45f6901d077231e20e3cb65165232bc64a8b9900ba0f7401684f7032e13940cc823b17da06ec80e8433080a31e44f78a8311b200a402781cb175a2adc08981c6847701741ee802d04752e6602e83dd005a065c0cc841b18f240745f6823ba2aa08ea0e3c1c700f92bf610f85fe950b01fc83386108313065c02782c1031204aa4bbc02d00662d5a490ca81034e26b243dd0070bf51eae2d585be8bc700c40168b4684870174825874a8287050c1218b2107b62c72121c2430285122617283ef07ea31ca172cb2107ce2c62121c3f507c632320a1c0b302860b945af863904850b962da819703320b9480e8407880a115a172c0b302860b9427b84ed09ca13cc87981e71b1e016c02b8c9d181606d45c443bb98de05645ef4243832e06645ad82430b32017480e8b5700663ad482942e5805a3aca121cb4716b6056602e82e48287090c59880b30c5e056458c8b0102862c82162c0691059090e0288b3d0c8a056458c8b010b6a02cc27b84e5164210cc31c841b080a2b7a0accb01016601441a48197066e066480e821f161607f46c78b310b9a05640b1c645167905662c383a5032e06642fe8b210c722a1445e83bb005104a609485af0b5a308a094ccf30b623072083c05b00fd02ce0598c3d0486041c3578c28820f090c0598c3d169e065c0cc8159020e1eac0948c4b02c62ef41628407030a2e640cd886b005221ec2478c30880f02cc61e8243020e1eac22b84ab032e0664203802902022102203c3a5080d0b165a780b3187a056412187ab0252312c0b184ab09da13cc250416382a2065c0bf82f51626053c016848b1862166402e848900f904a63518c3c820f056412180b3187a01440838c01079225da083cc91005605441838afd0b3604a45de817f02f62c4c5cc83f700b6020c0838c2d00a61a8c2f18bd882b3090c0598c3d032e05640a282f512ed0566121816302b212ac27284f30902065c27284f3058a04aa0accbbd016630f41218163032e06641d2802910b605645cc847d0d52311a3d5c3f11869058e12180b3124104a609483f707d62c4c0238c2c8253166c64884ab06920cdc27284f30d46312c0b185b90c4a1aa46238c4d0b0a197c369867702520b0c240821f078217fa0b1c7ed0fe23fcc86887ab1626058c04149778d46312a490cc3100562ef461e859907be02ac03387bb0f863fcc39987ab1626058c03e47ab808e010c61687ab1731090e0598c3d1242090c4bb8b1307ea30d24bbc047185a0f9c61a4243816630f44908c91005630e45a784f709ca25dc0238045008630b45ec8b99186a10cc481841b0f6e090c0e4903f1852062c4a48113133925de0598c3d124232440158c39162625dc5fe807e992315b42b78c2d00a62f625fec72b20263fcc01587b9185a014c6488bd893571ee4616497780ba30c2490cc39016630f45a780510692065c19b8199186a248401481bb037a15442af821f17b2300401b856f0b3625dc4d58bfd0b721fb48098c91839211dc23a8b99055e311a5fec3db186126ae02880b3187a06640cb8921005215442af8337069206ec10f81bd1802166c4bb85b7186a)) (q (ReplayFast.packedGroup 6 0x12c23682c7082e03241dd8ff3156e31bc2708bdf0e6318e40ac446d8096003c27b84ed09ca13cc0fc80c70776404c3f18eb321e50eee1dd872b00fd0eee0cc805d00b6015c6058b8904aa03b2163c04b009201341dd872b00fe020c02e805b00b205446378ba317c6302c5e0856d058e3b1462a43bb8006404c2368b9f07762f7c312856f039217f41578585190511b67f990ba88ab000c0cc8c3100ba115403f872b1fe6404c398846d01ae013464889aa88db105c2168c3508da30b2398c00303f2086c3f18bd888ab066422a45e38fc623a483844e1885a31ca22ac02b006600c46168bd9085a086c06b418988ae10b420240ab80be194c03980ab11b206245a58c0b1ab230720c4c05f0ca601cc05588d9031211544bb802d005e2d3c5ad8b6d16820b142b5847d16e111562cd805f00aa01fc3948fc520be1154118904f186111562cd904f1939062602f8055187a2d9460a8cd9005a2a12055c05f0ca601cc46c80ab192a2d9460a802d227102ae32988d900be01c402a81890ee243443d2807f12ee00b40178b5b168a2d0423b859901562d8a0c4c6530312236439880030b9a017c038807300aa007400f833709ca22f42cc904f20e225dc01687bd0b0e2d3c5af85e30f4618e42d68a1d073e138422a48bd8ca6062446c87310006017c038807318162f0486c8ca30b5a2874653473180be01c40398055045603943988c95181622f482f473180be01543988b65182a00b42d28d548e63017c02a8731117a417c8248c00917b017c02a877121a201fc041802d11791cc65af8c0f005a1cc482f45e396ca2d145a58b7507c61fd20c4c0030c8a017c329807100e6015403c8ca7121e00b401785e316ca2d145a58b4107c616648348b530312102422b490f80be194c03980030c8a329c55c890f2272305255cc59907c6413a55bc56d122528762e686e90c8a188a4f7d04519b9236646c83e3121f0f7465748d9992a0fd4646488b8096222a46ac57d2275234e029820a91a3013c24248bd82b62d1225bc4b7195d22d60a081908c9f193c2d58d0e9117162410d81d090ff222c0d281ad10fd222e43b81a711a9219621f884d81de03cc02f461781e610fa25bc61719290f26022820a819b033447242d5832e066425b423f89ee13b45e2423b89ee13b45e2805e8417084c7444003800632ca0edc3d720e105be1eb8456800713dc2768003087d055602480d680a3416c217400380a22da40018c4101e205bc0398c191932000c620805116d203c40b7806b165a0f740aa8bf1006244e20b7c4f709da066445e80ec800705545f8805116d20d2419b82610442079c0778b2d006205bc0cb819919320f7422b81db00ba01fc60c8729037a01cc3908029009a012463e8405176215ec1638c6304922f340da83c90fca000a0edc05116d20d240aa833704c208840ed81e789ee13940cc80d5019e013421841db82aa2fc40288b6901de2cb401883dd227105be2728199002e3a9c06b415580a22da427b819709ca0664025823b1832076c0aa901d18fa10c48428c990ca603bc5968033227105560288b69009605542c781e7179a05bc38c8c4083cf13dc276843f00d62cb40ed81e702b6020a0f3c23b1832076c445415580a22da402584f709ca066421880d7042231040b78155179905be64c81db047630640388fcf171d05560288b690096139427b8431210a31f402a81db047604b44268b8f01de2cb40b78457080a160c0aa81d283b721941e7805116d2012c19b834519320f6c1e883d919aa31f466485830452407c23b847503a6032c16a82ce82ab00cc10c82c3176233a40aa915080a302bc4268b8f11a6076c0288c1883b7076c0dd820b165a21345c784f709ca02bc21a81970332079c80e8c7d0836227c4ce8029009e22d20f3c02d00b601fc39487211f8a01c464c8bcd0b4a24d409a83ca83b7082c596802d109a2bfc5f8823f19aa0fd42b788d11832016c6c0807f03ce076a468c84d171e02bc028c07300a201cc7518eac847f21345c780af11a2306411f807300bd234646888d3841621964328b2c91a3082c596805b005a222c03f420b909a2e3c27b80af09da01ac1058051117b092c21e40c587ce031245ac19b176122566c481d30582120a445c7290e421bcc64c486587ba3262105c19900d6082c02848618ad216e242eca43034a26823f9c50506ba1b3a3e7c1350d122f3a3b6c1a310c1184647c8611034e2472308c64509da139429e42f789ee13b422141cb87ba35620b7cc19179a32646318cb30b4a0f7483440a380be2c4c0518b0500e605bc19b8349039608945968b0104020bdc3088b01165a080427b84e5164210d431b841d151518463238b3c85ef2c3c5898349067e2cc412c8a0c8397072c0b7426784620bdc308416f80be028c5828b1d00e62c3c2d2807116122c04589801d1652099c1188b31164218e41ed87f5018a2ce458c85ad02de17344008b350ad61f3a0b7cb2116262c0427b8349066e13941128b2d086a08040b74267960a2c4c5948073161e015458e85a503b21db43c3885d165a003c3f9826710ca03940d288f890cb06944c9411985b22872006c00d0231028e0518b1c90bb080431a82688147017c0518075033e2c223f9c1f90fe5213606d86528147028c58747f383fa3a2458540a380be2c4c2d28b010146) (q (ReplayFast.packedGroup 6 0x11ba5a7cb4f0d9d2d061be8b4096af0df437f8e9e96a716dc3204b4f89a61b925a5c36d06ea2b3a5a3c37d0dfe0e5a5a2c4f109c612025a0c6ff0d312c862d38b20967b187c88f825695ff0db457f4b398e06036259ac709013d2cc633e8aca909b18841d985b110992cb61ea8d2696530a3c17d4b25903a3edc19f409580820252590c5a90de92c76292843c96330d0c10f4b138b521a4a587c3751b992c2e2d68e730d252c2612e82570b5e01bc88f4447825e0b8a03ac075088d2c1e14582ca960b185437a4b019c0a28ea57fc67f1cbd2ae619d83ba956f17cc1114a898b6e1ae218dc31b051e0eea4d5c50f06ce26aa542c6751059287614583ba8d33185434c46db8bde1b6a4f7c6f701b126ae33a846e89d31374274497780d60262499c5dd03da081234cc5290d311d6e3ad819092233a746ed48438a1a210a487c12705a1238616682cf009e074246fc8df11c21592474c5dd15112366280850513ed206e14880288d1b1a3440d486588ba125a430c50d0861213612c884d04b9214e1db840483cf139427b81e708692136039911e8bcf185429483810bce1bd2423c3a70879210e1db843083ef02a40fb482d876e1334242481b8d16159238cc04b0e311fd627784308fcb176c735475183de1d42307c60f0c2615923e1c35d1ad11e961fa8d80800f0f6c003460d8b3621820bbc3e102ed090e1f0824283bb16640ee457987ce183225bc3751c1d058e2bc8162858f0b1c25b41db80ba076a347c3810d1d01ee017807a8f4309f46be42e780ce0b9a39ec0612229101e28e8406867f0dc419f4611807e359a304c5ad1439178e1b18e8c8a63019c3f2448986c637fa236c3fd203d11560c1842b043d101e1bb86e287770d9c0938675059d0cfe28c87a085ef09e41cd423f8e063ff211ec5f70db5086e8498cc283b3016c82f41c78a1a103c0b24189832e06640c44163855e0722003c069000d04a67f98ab6815700fc6e840a3a1b6076202fc05f0ca501c62b683eb1059017e055805f01462c740b18b2500e22c240398b0f0b4a0154589800316420f6415e82e70fea2cc43e18b390c1216b411e822b143a2cf2051c1630156017c59280a309da139459085390a6204a458c83e50806115a094c19703320e9402688a50051017e02f865300d6213202fc46d032e06641dd805f037a210c014405f88da06641dd805f019e07e40019085085a105c10d823f079e071c84c822b0bc60bac09441c78776017c2368003043608fc1e79085085a101c0cc8349032e0cfc12b82f7038e2114423802885ef08fc1e7800308da0eec02f9085085a0bda1ddc23f02c613b4279806f011601ac03684a1067e0d2412b891111ce246c0988bbd177608bc5be42f78332033c0fc9085082e000c10d840705d61cf211fc46d047e0262175c57b07750b9606585f884770f9c22b41638156000c0b1823b05d6028c21582e508ad0bae11d8163000608fc02f842b08ae0b1e1758c8d07aa31ca11dc48901562ca40b1800309ee13b45e2805f085612dc22b4163891213dc27683cf02c60bdc1fd846d047630f464a8611058e305421f84f709da213422a843c858f18440cc80691f9e2e3442682c701d91846037806b182a3f3c5c6446d801e010402f423b8c2211b411d421b8332086a236c08908da017a11dc003033208ec10dc21b019d184611d83cf09ee13b42368407178a184239ecc6f180e3f3c5c246118332034420b80cf03f2065c30880290f4a15b41dd873d00091e96639873d8c72214a308c1bd0ca6426411585e30ade0eec094cc6f0252301a2f1c4f709da139427990f317aa04a60348128877700fc1dd440797b230b401f840689c301a440d446d89ee13b42f142f782c612240558b1316522c8431c84cd0e79058e27080ab05ee2c3c58e8b13079e000c15e816316610bde236800300be0224035861105ed11b600184f709da010423685e381de10fa270c00309ee13b4270806f00be0104432846c89c3122405580a316522c742cc81bd079e000c0cb8199080a0e94026842d0052035c02a847703f2086c5838b0b0076178a244c00309ee13b424486430879122605584e107fe0fe458987a50912169c8a18002917b12fc7fd47a5800615f43d544e189c217123b9c03f0af610ba270c0030c863ab2244cb1d16422cc458c8b0f07a20af2236c199019e17cc06844558332095403980ec880f000c0cc80d1019e105c0fc821b17b215ec1ddc9131fe210ba163c22b025102ae0558eac8577069c49940ab8006037405541298b4a3afa055c079000602ac09483cf0856122409480ab00060f3c2158c7907d232ba0c4c1bb009600a2094c189015604a41dd41e980660aea094c003032e06641d2804d085a10ac06b81f904362fb401881e9182a06f40148c9500aa01cc03a807f171a2f2c395872920261c8421787730fca15e466c8ce1025227ba0f4c03100f2016c03f872b202610bc2bc8cdd08ea10220c4c0ab00f2000c756845503d200ac0198031005e06240cc80d704362f7c5c9842b08ee10220f4c1e91d6632320f4c2c7080e1cac03f808300ba016c02b80591712302c5e081e905e205c462a4407a0260eec03c800309ee13b427284f3033210b421580d7081211d40fc821b0fc643cc5fb805d0b3215ac03f87fd03b90eee03c8406858f000c2e6800f009a) (ReplayFast.packedGroup 6 0x32ae16b8fc51269329e108845a8ff3169483647b5883e00e43fc87b4994720bc40f87f2993b177c50c4c998a0e12f47de4c9586c61c141cd4c91863e3f74646c09f06fa1c2236dc3630e061b6a644c4ff11f1187630e85290879320e1bb8dcc906f1af40f68837096d01ce039902898fb0ddc0d04a85824e2a120bbc03102ed18661b7861896ff03d45bf48d989fa23620b1c03b02c519a614b866898f30d2402f85d5066e0892639c0310009093623a824c816b00fc05a4c6f86e239a22d1c0690b45318e2a785c298ab069c0d588588d931b24626481b8a4a206a628cd2107ce34ea626c1a7035624b2625c35b0d99311e295887e952306b45484a0b8032003c06b4115823a0452364c915063e3f241af8c5f04fe0c7c1ca833b01fe036c1b5871d0e062d4c625840f024e1304623818d059e1754096866b0a2e069c0d087550eb2207c41a86c9189a1b8c5054c4d834e27843418a009897317c13f80ff06be0c7c1ca833b0e0612ac06d836b024e13340c682cf025a19ac28b84570e2e312c299844918a23134704881c98a3069c4fd4c4d88d62672625ce090fbd07d60fa82ca988f049c4308c4188ea0b3a61ec4eb09ea110a61cc647016130d629284a097832f042434c238376308a618c4cd081130b627584f5087919c66f8819b1af10a46231829085270a4c3384c2987de3d622cfc2310b3d308e0df8220983b16243004c198baa017a60ac4b513750c0674e82e90601301e25a899a97e307fc0fe8d7a8f0715fc2c182cc8b3f167c3c143b5883215cc1da411588c604525e0c18305a10326064802885230a447434b718aa2157c3004115852204525a9c6ff12292c060d381ad095e279238bc4fd09fe13ec4fd46718ce21c5a488c073122124560d689149523069c43a49339ee23e3c1f18d30922314a448882e907021bd2493c1ad034e278a48ac1a7133123b61b28d489037460c21e42bb835a06ac15d4185830a05fc08147dd9fb6206c1a74697835a2452345c5170fb919be0d581ad11d9186628d813503410cbe20780cb1f250bde2258b52845b2f0472840df945e08b41be891d05ee1a2c532822d200614a436e86190c3a18141be86d70cf2229c4528a151446098c06f83630cdd037e4d08a3b142a288c533828d06da07b419780de8d1708b448e837d05ee08b480185290dba186430e837d0dae1a2c53288a7114a268450a8a2306e615941aa826303da301c18e85e31266299a17bc36105ed0e6634b87c484a32dc4419422d945e29a44d0835514ca09441cc8a3b17da14741468a91013e249c1838a231602181c33f822c9523247428e839917da28ec1aa8a15172639a453381ed06c6252c511425194d224741cc827904ea299412886bd142a288c51d828d17c620bc57f4399945e24741cc830717e2150c04f836306c2098413a8a6514d228545338a2306ee1474548882f096d2fc65f883998732302c607c31d013d256e0d1895a8cdf143c3378660873329a448e827904ea302c18e854306c60e645324c0b980e26825e0cbc10ee9301e0d1894c873328545118a670bba0e625bcc9cf034625aa197c3550d7614142ee878b1c9220741558b7881bf098c0f6835506da0a3435d832f01be1e540cf82e292671aec33685050f961774603882516b61de40fd8932980f19b42ee8f4b0b0a3d12600c4b71fca1f92585c98b03462812116ce6910621e54170822d16152ff67f286ce97ef0a345f14bf1945e0c4c4a64bbb8b6e115a5d1c58d0ced00460358011012d0cfe09a833e87332e8c57b8f44850b0a141cc41fb86a607ec155829d1775109e2ee842697db0dbc1bb8ace97c707b41a9871a888f14043e244278cda109a184c28d0612111a5bcc3570da10a9640f84270eee1c6c152820495ef3fa42e68bce952307b41ad86bb0eee1c6c14e893291d323a45748a930bbe2bda474ca910bb623a2548cb79152108f61b4823c97ab117c5ea475f8b1217e2076c023003a03b2333c3810a52199c30c86f4846f0cb41458b63046d1a361b6875e8ccf14a42b2868d0c3a1bd214cc66708ca0a622e4c5f10ede17225e5cbe317962ad25f1c31106162b0a158c10f056119a62338668955717c43818aaa97bf117c26084a097ab13042414bbd865a0a2c5de4bcf8a92188a5e6c29505fd2c2e78c8b0b1e392bce28d8af2856719ac1594bcb861a2ac25e0cfb7096d2aae2878ea084a32d2c54e8371155502a612880a890f73bd443d8ef2977b0bf40ea8238867f0dc4344908d067d2eee3d38829084d21ee2c2887a974f16245d34bb180962eb62c181d2974f01140e94ba38c0e3d22159c1c305652e7e7eb8fe51b99128e0a08525094504ae021812a9733152433b4b938a0a2e3e6a68e048173014c05c4b8d8afe19da5c4c1eb0f151dbe112822100961dba068c023002a03425c2c67517092cc65c48b31159d2e2633f868315e52e161b388e108dd2dfe020912896fb2da402282ca96f31784573469789aa125a2adc55b0aa61a5a5bac3b72009205e2c285fa8f331e6440b4b718e4a18f25b6c809084d149e29386f496d30b2c5af81d084132024104461b8c36187c2b24b3d967a09722e9c40f0ce502a605485d296cb117c2438483097e10aa5b1c1d505f50c5e5af831705952d7e165858d059d2d6e1ad820710121b42470c2cd0b1223822f7c50f0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8640598b7684331b0c36091251d621a4461f8c170b5a3a1a0f4c6c119ae449401a41dd8d8a1afc36085991d72189431685f919e2319467387090d4a1d343fd8034829b241c01084f509d6138c35f86c109e21244164847f0436053401c841b1492227c52e83af097e13243d68ff314aa3f143f6867d0aee1da410c840503d2166406281dd0c4a1c2448c8617189d1da636286c30d7e06ec2c185650b5216ec2fc80348aef00843b48a4703d31b046718eb10d2a1e6c60b414d8436124416484f109c611fc48380210d861afc36081e9043215dc2ea8419149229741d68405097e13242668ff314aa1fb433e876916ce3394671814d0e123fec32b47698b3218cc8294577859207a410c80210aee045c16085890b822dac66b821118862efc0ee4577859215dc0f487c711161da45aa47c798ca1aac66b457799d6222c5b942198ada15dc66f41e98592013c5d68127148e08645a181e9111615dc67542198432160c01084eb06821b041a384f107fe1f1c529894713e212a417f8a4b146e04c43448bd083d300845a1888b03d22cba523c58300421b1436186bf0d8206ec20c8a49113e297425f84c90aca29542d485bb0cfa1c2467f421b89220b2427884e308fe241c01081bb197615dc10d8cb10b06086475f8cb51d8a107c5b08719186e291c59181e980ba07a2762c6c50d861afc3608a49113e13242b28cc3176f16ec384421b89220b2465d84f109c611fc4838021176e32d47628c3704362d846a481870299086e20f8a490992086c66186ab072631620a6c21101ea0532762cbb7196a16641648cbb0aee008431a85b9177f1fb43f58ff30e422efa75fc5830d8a1afc5d485f89a93241c01086bf0e3208442c1840514a229242f08a1081ab03d406a4a47976e0b240108a4719620ffc22b4a4798b2098465a833906821afc2cc8d490c6a1fbc3c38a41872a0e245238a410bc209ba6edc0391bb52ede1648cbb0d8a1afc2c485f9022e31645d486ab19612ea63268cc297370af46734b438b06008436286bf16062dac01985f90c862e045b747698d562d9a248cba91686241c01084e309e2121c5a2858d0ed212445d74b438832106c5d9888b16851da63608a4914ba12fc52a91250cfa2eda248c6c50d7e16642488b43018a189431985f9176512462b6802111161c645d98b9b083212443b44d678b5239aa634c6a90d5e31a20b6c16d0101324e39086c50d8622642b285b10de630225dfc7b90002126a492c6c30d8216c417986928cdf138c27884868ac30bf42b04117809e045a1ebcce50d3a33ea010c3cf004219bc0c18925177e0f741eb8c74977f2c8c1e88b1a924b00841e7866f03062c7c63883e9191d19be33784eb120e35642d3879e920f13d42718433111610c2337c66f004223d65958c9707ba32c2337c021176906be33788f5124a06bc4834bb5976a2c8c1f18c8e804300845afc06b165313ac27a843e862f3b0c0c14021808a0f3c04d8021074a153c2ab81d3079e0ce41a38ecb1afa3afc8648301992e31ec1e88cb080430f3c022809b06720d1c0108c931d8a02e2010c3cf008a0264767802101360ce41a381bb1d961d040c583011c1a0c5c0e64301808a0f3c04d84f5069602647678ecb03161d048678d7d0d8a1b0c19c834109c61afc1a381bb015a10cc07980e1072a3b241808b2916fa2d7c0fc82250aca17e43128d67177e0f446068c5718662f0c16c838914692efe19c8341072a2d646048c2f1742314c5df819b07120b644eb4d67996230dc6088d670b4e099c65b4ecf808a0f3c1a384f1037600a47638c93879e011404c834b06723b2c22d81830f4217146498ecd191e0f7c6584ecd87e20f6464b4c939926331c1ed8cac9d973b2c7668c9307a232b2766c3e507a6323a765cc7118ea0f6463b4ec986960ce40e681d30b120892763d0cf0e820432762c4751d7d3b0e27a84e311a6329c21a4ec18d4a1a746298ba319092cde34e8b369d7f1d040c582ce9c07380c63486a918b935a62d88c571ad2325a75acc6118a62e743198eb89d67314c63d86ab1909310623b8c409d631b0c36085b10d213abe6088ba3184215ac1f1805d03ba1fc4868807f005e11dc5cb4ead96460fc45934ea3991e0fd42dc863918652e8e36186bf17451ff62dc87fd020d3a36394872122e21fe25d1c2c317453a1e15e8cda9ce718ac1334e6b8d861b04348869309160b5c72f4e698cfa33fa72fd02b0ff1383e24e86909c071abc3558ccc9bff00b40178b429bb7107c4894d9387de364a6e8cc8b07ae2cfa6c7c33906821afc3608cf9872a1c2a589c6c30d822c4a49dc93b18ee0f9c6564cf398ba0f7c62b4c6b99e631ac3558cf899e71a94679493b87d60fc463a42bb857624ec0d481a313cd362663686a519fd36066878cd09afb35f41ed83e718e135f664783d518e933466688c5c9ad31a946524d67982201a46474d638a72424a6acc6c50d8606ec1d2858f0ac915c62b88419075935263b486ab19d534862cc859b1819343e35786a318d533ce34e8c6899a31a946684ce98ada15ac642473d8b4a1cf47e3877299c301a40514cdd83fe10ba66cc061045e028a66acec704dd32662c58c988147166c0514cc98a1242d2662c40f2035330634b891c92d301b40218968997b18c41334cb983fe283a659c2a90556380a657c5f3065d) (ReplayFast.packedGroup 6 0x1540dcc079081105b600b858f00a6138c27888948167045c2414055802e1afc36080b307f205b402a8ca71d86132438481b90c6633920dcca59083a2dea02ac0550c66005c6ac8593004215a42dc87f121a205b40dc8a65010605446264055802e05b46ac8c2d0b5a16bc05983f900aa00843608c97187e305c671863714da298434488f083731324059416d802e30b42c783a50d8606ec30740d586960ce4112827d04f606ba059c01709ea17540c1845b09c610d40658021122d01560108457002e0edc25f8182807b166c31c87fc807308c41084017807201e41058907007a00846388017080a015464d888b0e922d7202ac03d18e2005c105803900f210144838021009f10645244017807200f463880330416241c01081bb0b06015464d85730832244c3d887f7002e07e40278c9f01661894826404f8c5245e200bc03d18e2082c02a8c9b083200e401980210ae6244c3d68fc50b060e8436286c30376073c11480170aca16a42d581b9194a303465091410586315a01cc20b120e00f40dd80390b0631c402780551936106461680b38d8a1b0c2d3856511b6191c6544055807a241c059864d1951013e01e804f1866082c48386250c6e02cc64d404f807200f458f832303f231c42c1820b120e008436284f509d61b040dd804f0e32326c5ae85730832376c3d887f701aa18943148055193d035636286c322f2327c2d3864911b6159201cc20b007a00846388b1f192e00e464d84190c6603545ae871f120503560b6890701a905b6105803d18e2325c01c8c9b008a241c0108c3303ca2d740b68c0d0af208645c5416d82da30b20f2c6330ada1ed410b82c9193e06d45c54039807a31c410589070042222c02780b303ca2d74619862503f200e420d89030f623fcc39c87ed0e262e2c16481b508e2327a164cd2101890b063a084868497062c04d421981de421a0dcc5930b4e16a42d58c9f194a30342e5865d03721f9a109c05b0145084602d8d54841700f464741e58d8a1afc60e416d89ea13ac24840d584220352059c6c50d7e1d7a02ac5a70c46092c21f404f8d8a1afc2c482130c0100f64838021007a31d410c8ba1059202cc63d859919d2013c5ac888b18fe18cc2dc87eb0fde1c843c3816d185e082c08b82c10a9217040fc826904561bcc24d8c0900aa0792105cc2f06720d0435f8a4118a5018e031849a82db00f40278b59111631fc483821101aa3522027c03d016631ec10c8ba1009e31d4483816d185e082c63f841d0c662964645864b185905b605780b3007a08645d082c9009e098476482c11d6502ce01e89070d8a1afc2c180b318fe05b42fc4219807a241c36286bf043231fc2c485f9185a19146454219821e00f463a890700421b1436186bf0d8206ec2ea80b318f616642b486330b721fac10c889914a2292452785e1083a28445ac82110cae14c4649906b190e107c604453189c613c421b4219807a02cc63d8599004231d420282190a9216342988c870aee39ac6044577990a31ec08786650d563ad2298c03d016631ec2b48599004231d431985b90fd6241c27a84eb0d7e1b0420f8c2d181212460da843e843302cc01e8c7b04323b04643441f8e423f141d181b9126a1fe434386890fce29bc2ec8a5c843300f40598c7b0ad231d436286c3037608642b285b10b5a30240038c80843302cc200803d18f631d431985d5120e1b0c44f88ab083a2d6438c865b117a195a059c03d120e008436286c30d7e06ec2c1821902da02cc64385a90aca22bc44f85db1155086636286c3113215940eec5a7185902ce0dd8021007a160c0b68c75120e1b04059841d16b21c64617863714da1eac33f867d1cbe30220b6cc8b029b191c61640b38cf21b1436184eb0d7e1b04278889f0432159424f84c3176e322a01ec9070746008436286c30d7e1b040dd814d007a02cc2b981dd0b0605b420c8a4914b6227c44d8a5d122615943d685930b4e16a42dd8a590c52175c67a867b0fcd05b60ee8583016615cc0a6803d021e008420f8b450f722e8c3d687b718b21c84399816d164601141ff90cf13e22f1c2988cbe82db01740b6441f821e19ba0eec14d021e138c2788437016615cc0a6803d120e0e8c01086c50d861afc36081bb03ba107c658841914b6227c44d8a5d122629642eb85650f5a18a42c98fc519b61f9c83585ad182e338c3428934883f07740598907083e10643198a58883f16640598573029a00f448383a300421b1436186bf0d8206ec2bb871909222d84313841f1bb632dc52d889f113629743d685d70aca1f9c2d6867b197d15de2cc80b3029a008461b86351d7107760a680210c4a077431280b30ae6053401e890700421b0c0dd8cb10832292444f8913080a1ec402287f703a207e48bc860f19b512462b985990b721fb47f990471bb62d82059c14d120e008436286bf016632d42c485f90c4a2ea465881dd8b323ae2059c14d021e2d140a6810f120e008427184f1090e16345d181dd037613ac36184f50d8a00842c680b3097e12f444c8a49149a15942268a4f0c2610f2059cba30b1a1b1427a86c309d60d043608347016619e424888a314c619fc51c82fd20d610f2248c6790d8a1b0c1a086c1068e19f434188b3147a0bf410dd06b1859086652e867d14a902ce2c680210d8a1afc0f4888b0bf2180431281f90426)) (q (ReplayFast.packedGroup 6 0xee1d181b700ce067c6c18da9007640fc0829040831336cc0cf8e3281ab06240bf80d4831307440c8400d8236045c04980f500820034867817f084606240ee83f11e561a947c241dd9efe3cb43538f8a83130f641ed83d11ece3c2c6fb8f3f085600ec1c48fa30c6e15d40ff8cd519b9003608d81170126054407780f500820624083818b035e0284060816d07460f440ee8067033e06dc6d58d85055200ec082800c83bb070c7108dc91c5238bc154847508560b4465c8e4c820f03bc083418981de0f6c1f38189020e11d40e7cdad033e38aa0c4c11701de06220d7c06f037a00a42318ec7206a0cec1a1829504ba07820c4c3f107b606240c886651f061a747c2418983160f6c0c48e25033e369a0c4c6ab1c76067c6dc411b822e01bc07780410312046c0d741898312045c0498041000a073c867817f03a3108c79a41cf8126074403781bd0082073c2c68485031607741ea8f210d563d820eecf290d563de20c4c09301de06240028dbd03a207740c0819f1c8107767ad8f8f07a63dca0c4c0ef031206ba0e8c1830196116a0e7c1d103a60a447064189808203bc03781170237062408d41b98892249a08dc01701621ffc7f585af0236261421b41af8016130466741178126115c0c380ef02f2041e06a8107022e0fc40b6ce37033e36da08bce35033e36d2083c3d907b61cd206ac0d5033e36f46dd83df1b6503567208e3307be38fa059c91510b901fe04f839506c61c22016c5cd179e17e2010ca650b6e293200bc021005a32b400b8d59017202cc62c82c319761aa434f807e81671a9c357807f997e16a4658407b98da1abc67240398d5631a466640218042005c05c8339068e3102010c02d002e356405c82c3004216c462d80171ab200842d58038804300b400b8d59004207746584021804200b400b8cbf01720b0c34e8cba807300b46584021802e02e416180211ab216a400b88d3194e00b422d86bf0d820c5c1fd8c31099203543848cc28043005c6ac85ad0b5200b40108c37191e32ec6088cb1196e15ac162402d802e02e422d805306720d1c016803907f611d423b8183062e0b3c0c5809b013a01ac06580fc8073005c6ac82290071015666586af18c900e601c80551a1e00e46688055805a005c2c784e309e201ea01cc02d002e163c27184f100720fec02a807b873a02ca02ac02d002e00e41fe805519ae234c61f83fb198e325c6ac858f074a008436286c318c201fc10d8c16807300b402a80171ab202e422d805300420d041a38183062e01ec01c8c9b192e30cc62b85f30b4e16a42d58c9f194a0bf4606863105b62b1201cc4f509d6041c0938038820f0ce4275834709e20b3c23a81070b52171424f85f303d231943538cca820f318461f8cc700fe305c2d886a719c501fe47982bd19c616b466d407b802e060c016858f00a613d427584f1073a045c239818b00732f1404d402d80aa005c2c7807f005a045c083807b002e35642c980211936325c5d288d30b4e16ac0178c33193e00e4606407b820e005c2c7802d022e02e4161807f00aa35642c9845b03f20e9401086c50d86326c6508ba511a615ac0178c330c7200f47518c0d0fde1fc4835878721a2327c1348ebd00f608ac5c58bc305e23a72083c07f163d00b603f8b1f00fe005c6ac802d0b5635a2016c10700fe005c22d81f91ab200b464b8c33181a169c02d8cbd193d00b6083807f00aa005c6ac85930042326c4458b5d1866315c606802d04221a941188ca50b5a327a083c07f00aa005c4698c9a80ff015400b807f11a62cbc02a8017194e234c5b5802d1ab2164c010904e80ff1b1400b83a50d86163c10d8055002e356403f810702da310c61f888b0b4e2d440e58c4482db008400b8d5900fe041c02a859302da169c2d68cd7111606bc827416d82da015400b8d5900420af46738cdb111616a40dc8cf5005a168a083c1dd165501fe010810700fe2c5458882bd166501fe2da80171ab216cc02a80210d8201740b681cf00fe00b40dc888b1736310a0e7c72919563a320dccb51057a2dba0b6c0551836307c44581cb1699041e2da8055002e35642d6816d020e306c6018c25111606bc1218c131d5e1a946024107802e35642d68055039e017401081b9020d073e2da80170b1e00bc0d7888b006a2ecc352811718c906e60109078835f005c2c7802d1bfe045c0f2416d802e35642d680b916761a9458b82c3166d015600b8d590b26008427a84eb00aa06bc0b68b2b0c6615a458f843d0b5e1ecc588416d802e116c2ea834b067205b41128c2d002e356427a84eb087e187c0358928835f005c0ee8d5882db005c6ac81dd002e0c5c27584e30c06005c02a8317035e073c0b68d590d7e1b043848c2d0b5a06e20e7c6bf0d820fec3848b3e835f005c18b845b04fa09ec0e784c9099a06ba0e7c01708b609ec2ea84f509d6138c0e784910415073e00b8d59039e08a62d68c2c843313ac2718d62839f005c6ac858f074a1b0c0dd860f0b6506e66c48ce480ab175400b8d5900f201540dc81cf062e16ec204420b9ac619520f2cb6716ee1a945aa41cf802e35640ee80170b1e0e9436181bb0c1e195a0dcc05500f2005c6ac81cf0372082c0ee840903c9085e02d8e72841718dc3148c3f0b4e31120dcc055002e0c5c6ac81dd0371073e31981cf03cb008452741cf8b6a) (ReplayFast.packedGroup 6 0x1b0c27583410d820d1c27883e30ade0b045e982ff01021cac80989610ac20722160c17705f236220bbc2d718da005c5ff80c5167e00c41a086c1068e309c17e82fb195224d43b58771202643446b2817719f6334c2b0849d039244942b78ce4823331b400b8bff018a0ce41a3857f0b021e0c67d8dd1055628b2062cc6d06960d041a380c5189e0b04035806f00da2e4412b8c2717a60bec117811885830e5c21b860109c613c413d8617230e0b0230bc6c306821b041a382fd05f616a4707427b802e1b0c19c86bf068e09ea300c437072e005c19c86c30d7e0d1c300827b84f62e32300cb1319fe31b43508cfa886f31b41cb8561086d165613d90a68ac3005c5ff82ab055233ec23c8bb8886f33941cb8ca9002e2ffc2b7856108ea322c01f83d5086d15866728c6d0d5633ea1cbc397184e334c654845707a7007c0de86c50d860f7c1e98ce5191616ac2c08564872f31b40628c4f19a6075419c8341072e0d2c65485950ac233dc12c823105ba0e2454f459599a631b43538cfe8ac316b473582dd87b2330a113c5490d21031616e856119ca362400f8cc30d8a1b0c3008c27037a2dfc87d85b10aca2dec1138cf70b0e165431680c51915180600b8bff0ade32a40038cf70b5a39aa2b0c2dd0c02309c6368ca90ac2359c67f456186820d1c33c85608c032dfc327822685bb330c16e8c8b07a232a216eccc30c020b7466983d919510b762c08c6d002e2ffc19c8341068e11dc23a907713e20b2c6598bd305fe33fc16e8a288c0333941ed8ca88bb30fa422b422799e2330c00b8bff069613d419c84e3086a2dec113841d04062a0a293c37d0a4d147e1ae80b70a3d051e0fe81468423084449081a51361174635f86c10e15032600f80c30191172e2de89450622250a2dec313062a28aa2d1c945034a24b22bcc013218108460d381ad135906be0d381ab125d007e00f81af0422229a2aec35d033912de28a84b68aaf0dec1388fe68a9f108c70b44298df61b72142c285013d107e1ba8836875303a412d427786f609dc1ca43a782de34d21d2c20303fa3c1a1d1c017000a07fc61b4317869617620b0c3db07ea34720abcfe51c39007e00f8157114e058410dc7071b2107463838da082c3055c453854109960e8a0abc42918aa055c2d1831702c214543028e8f106a1f04299821b0956074210dc5330436115a18bc3170892115c2148c55099a074218bc157034e21e2163c31f05b509ee23c82ca82c3007c0b088b2845315b401f8ae2836f42241d64157874e0e9443081a7003e17cc2ea841f02c21814443888510de13f41ad811b97fa3a3a012c6fb1ff9007e2e581b7003e0094283811a804b155c2a783a509ca055c1d184cf0b7a0b1c22b401f914e007c2ab854f074a08a413d8025089e16fc2bc8456803f172c0db801f0c0215741d4887f0aae153c1d285230ba20e8c26785bd08ae14f428483171eea3d741ea8f948ba3142c2e883371fe90ea62ae8601003e172c0db86ed075214dc287871087531b041d480031d4e0c5c37c887e8abb007c2ae854f0bf6180443f8e850b9518062e5801f0d8206dc2ae854f074e0e9430b86010e021bec2fd861f0752000c21883168c3f229c255850d0c3e21bc43c868b1109187e0d388a6862f0c5c47188c30bbe2372300c61f0a0e180230fc1af216a229a30bc5290b95007e00f8601914e06be0d3886c803f007c2e581b70c021b042ab854f074a0e8c26785bd08ae0b1c0d7460184f2180200fc01f0b9518061b08d428ba3142c08d45cb8aae157431181b70ba2172c21484cb114d172e1d380e9087e14844538c4706f609d42e5807e8ba30e9c2e880e9087e148413d45d19076068c41f41af835e17422ecc0170441175e04980fe8ba30e947b28f7d07aa3e722e5c18b01fd1706384894a858709c416142298852229a0dbc1b7045110a60d3883e804b069c441401f8a52007c1d38025085210f22ddc3e31a3d16e65a986988b6714342434161874e14a40b045a389fe13ec43c441f8a22107a2c7c1fd033916360f682630f8509ae13f826a8af3024c20245778cfa15ae7f184068a630d7c18f8e9f013e0cec13c8b688923024c0ca448586f20bea21bc8190d01108e819853283a30e940e8441f874e0e9474943a38746218c0d18876874706a40d2885887431424821432384e23fba18bc31711b6178445f43178bb6177445c42298452115a161c37b1255086e10d82c307a60fac1f28f7285b709fc04f422984520b6c10d82c285b708a41f283eb07a60f3c2ab854f0b863dca164c57519b90b0e1d282c31ea20fc47a642c387be0f647ad42bd83fe1cf213dcc5510cd08a61e785570a9e08a413d85c31efd09ee11483a51e9e0f9c7b84229879e155c2a785c30451090e1b08e1484530e941148f5907aa3e3a114c3db07a23d9a10dc3cf0aae318a0dbc54f0aae0e940db42118a42211a105c67d006907a61f78b2c83cb09d438e41dd84c219020e8c093080506de2df8400835f14dc29a83a882c3185421e411b8d82148c1d441178b9a174412e40d580de129a040c0590101014602e803100a102862b785b8810300c40b0808080770d6c2ee84fd0d9d0036006809308ad003608b809301de03d4020811b001a03540c0818b035e02840c4803b020b3904033c19f1b7900ee1ea803b1c4e38b423a86ab1c89))) (q (q (ReplayFast.packedGroup 6 0x2661f8c3707b630ca003c08100f61b1436184eb0682138c35f84f104c2001c0068011008e025c2c3842b202e17ec20b86250c8a115c004806f01aa026c0c58539090619dc7ee90928013026400b84f509d6138c27880ab001200145f783db21e5002601b81fd017e305c118826704d2002405e8784817f07f401b87430ec21ce4062802b08ee02fc0cd8b968157336c65b83db193d02665b38b6107b62d7204bc457002213d42758bc50102001c008804709ea138c06984a7013602640c58051020e10d2028c4e309e2441a015cc1107e2304a008c261000e0034040807b002e004404b8051000a3fe45f78bf3161a2f9402e811100560852028c051176a2842028ccb119ae2cac64b857507ba014204bc261001a1b1435f85870bf61914616401184c2003400b86c50d7e00442c3842b0bf618943228097000a2c345f28b4903962fd204bc1fd16ce2c0c0ac8b5c8023098400b8097015600445f98cd70e62326a008c0ab0022013400b81ff0c6e2fbc5f2805d042902ae00b8b0d03fe2cba04bc3a31969004600b801102322fca008c1ff03fa2daa006c01706960ce410f842b062d001e0408017000e2fbc6588c7b0af600340fc801116560fa40288c9680230d2c1308339002e087c0fc8bef0af600fc1608c17085e1d7464b83d11ba90036040800718f632c400b8bef029a098403d84f509c61afc360845707d20f945958cc70316003404b8c3d002203bc5b3843303fa106c4d781a312b1025e3228af6801b0d2c1a090bf04ba3aac32280970155001e0a6826100f6005c003800518ea15ec0c28cb71afa00320c2cc75002e001436286bf0d8219140c28b2307de09ec0fc85ff15ee205c20b822b197618443d68fc503b206da13dc3ef0c8a005c002803f0d8a1afc36082eb0fc6105c3ae802d0bf23f14115858503b232ec0dbc69d0501061605586c50d7e025c2a88fe90bf207e420b8d7d05d502ae00b834b09ea0ce427186bf08662bf204bcb5f1652007c020834709e203bc0528185012d001e03d8081029a08ec003400d815611c2003c639002e2f842b7800703f207f45ac800d181206dc58d83f5006200f20dbcc09002e2f842b780411afa33645c380ef2151003600f801717c2001c0fe8b5903662c6c020806f001a44a20d9c3f508ad001e00b8be10c72001c58d83f500621f8c3b087650f0e1e8c868826f010606cc22c40078696098419c8017036e087c5f0856f0c7209ec64082c11812001c63842c1803e01041a384f1037a0354037912901a60434706427b803e0d2c1308339002e087c02084f10c8a0b0413d85af0db203540379129018240d2160c4eb0d7e1b0401690b1019601ac84c427b9812005c5f0856f045631c46be8ce0836f35f4508414d8102053463d8d7d002e2f8463f81ff0696098419c82211421053627184f50862020400b814d036e164413d82c1058a00146be8162858b007c160863504c2005c36286c308320f9c56f816311ae195c5fc85650b5a1a745fd42c1802e0d2c130833904422fbc65881ff08322a0c1e88c9684f7007c27184f50862005c1a582610672088436286c30b26159413d8bef196207fc20c88b684f706f42cd8d7d1822106446b41b78102053427184f50862005c1a582610672088413d81b70b2e166c6be828108322a0c0ff8bfb124a2f5a140ccbf124a304213dc66b002e0d2c13083390442020418386c117de32c40ff84190c6e2a0c5458a8d07ca195c35c8605101e3edc74741b79afa06da0e4c041013506de31a8573002e058c0028419036d0036006809a82c718d42b9803f03fe1d8a0a6c017196a2fcc66b86390af60f9c0a685970b3600d44928c1a829b414c055c0ab0fd904661008b48810301ec0a685c480f70464654807b058a02046728ca902320b042c084eb0d8213c44f88cff03922f4c254849514c501ee08c808119ca32a403d84eb09e2058c2d48b1304f60bd414084a082c7046465484eb09e2058c24f84a90582072683b8b3f07ba330a0b1cca90102339408c81c919fe058c16e8cd306820d1c33f8a39060a16ac140c28105810b765e98cff06820d1c1e98c27060a0b7c51c4163823202046728ca900f60924613867f126a1dac8098163058b0b746694163823232a40b182c199160f446614163802e058c5ff41c981023394245827b039233fa0b1c47508ee33ec0b18bb884f71b0c36085a90d2107260408ce5195204642468cd3198630b41e885a70502322a08cc6c10232122c0e48c271d6239a452941c9803e020467281c919ee169c08c848b1952005c5ff86c50d861b0444b8a530aca159c2c08c8b01561dac49a82d70d121a6c67f41c98c0a30b208ccc2d003e292c0408ce5195201ec00b8bff0d8a1b0c27584f10b4e225c2b285670b02322c05587bb0ff2309c1248925095102060408ca902320f6c661411983922cfc03d8119124a309c00b8bff0ade32a473585ad19ee0b142708c4f02662e420e4cca902ef0f8c22b411999fe115c65485b507aa0464645414787b6115a08cc47507ad031611881468103334c22b83f1198501ee0408c6d00f62c4c67f86a10d4e33ec13d8cd280f731b400b86c306721afc360834719ca01ec3558d8919a633ec34985490b290206654801f02ee06f436286c3010233942d581190ac902060bb8c6d002e2ffc0628b3f0062) (ReplayFast.packedGroup 6 0x441bc889100220df445880f300220dec4468889111e14741ad802281e700441be88b100220dec44680f30d7a00441bc836b0222046473381068233399c46541118222231c0d38870822300441bc836b11221af41468be31111041e4608bf7119d03ce0088379105e03cc46588c51c2e2bfc46381d1119103ce008837906d603cc083811110be068c4394111905e375a083c01106f2041c417851d00220dac3cb4107919e1c146e040f3905e147407981a71c2e21ca079c8bb01e62332081c1ed202103ce0f680f186a631ba05fc4690849008e0f68c6e8023008c07885510ac61afc33b888906720e6c36080f30e12189400886bf017d004600383cf0d7e157c0de81bb17f2308462481fd03fe2dcc6758b710022105c2168cdf190a166c11440f38046001c27584e30c0503c60118339072a03cc2ac85510b7e008c18c80f081e7008c079871d0d8222c419c85590ac607040dd8693112219fc0788ce3059a0b2c23c8d8081e322442b186c10ab21a4c458867f063e216c67f870701e22292079c02306720e6c00384eb0d7e1b0485687088047008c0df81c106c60d3c02f85d50912035605e886a8047008c06a80f306be02fc2a88563037619dc4448f1b03fe3b72079c39b01ab008c43588ad1112069c2ee88a50e0e22a205ec1a71149008e02f8fdb06a20d7c05e838f0046035205ec35f06a21b2c447886b017a027c18e88ad11221414368881d0f22069c04888a509ae2282078c1b110d5035604f855f0aa206f40df8563111e22b433b866d1dca3bd47a085fb0c8a09647a382311119008e2af85590aa206f42b181c110d6223c45688890fe6209c39380d506260c2c2fd885b11221bfc011919505f903564568505111e15442b181bb0cda19dc78a8ed70552163a068ca910fb621f2067c0cf02d605cc0ba8d02819f033c68b81691a0d033e0b881671bbd03162848d9a804706f40e08484802b005401180cf047a034205fc88f017b19b445640b58cea182a055c5f70e11028e29290b0812304d4185868306de3f32014c0290dad022e048808b001102861ed845120a2126a024c0a50092007a014c5ad1fea173401440998a1214f204bc139027a032200fc01f04a5020600f87dc80f7007c3334071803e186a031c01f0c1d015600f85e680a3007c804404f803e179201cc01f1c1900de00f90828053007c1cf400d803e1592004c01f0051001e03d8007001a002401c8457068e0ce45da85b5006e11d41a086c100a20e5483b909305f6013c6354051868e2ed42da803708ea011c1a090cf05f631ac35f86c10d2a013c849870904fe130404e404f8e9a1a5201cc4570072001c0068009009e16d401b804700de0d041a3809b00de0604015404f976a003201cc00d009e2ed401c804f001a001c00b807b0012363c312833906820e548498a3f0996251c18a8bdd18ae056458b404f80f6001c004800d08ae16d401b804700de00e419c8341072a424c265809a8073091c1228c3c8063007c83b8047020500ae17482ff03c10026004800d000e1b0c27586c109e225846c04009801a00ac04c8009001a001c00b802b0d821afc03d833906820d1c6c08e03007200c467c403d9fca101a01cc47d05964292018c625002e00e43578b2718762fac609856f006200f465640399b02005c62e8bdd18562c5c6028c530ade084c2cd805b00e2058c1158c670c120152004c00d000e005c015807b00a2018c31286510c9601542b4803918ba2f7458b8c0518b2319c634800900b618343d2847d17061fb45aa8c531fe6404c0788049016900e602a84f509c600e4357847d195a31dc218804e80c701ec35f86c10e1213ac271853880a3001c00b80be8013166c05087eb0e4215bc0048063193d00ae051807b00561944003800d08ae24ec028847d0101014602384f509c6014421a80f50eb60272015c007001a115c015896906820ce41ca80ab012e33cc1c486af1875025e00b834706720b2c1a084e30d7e13c451a8a2b05fa02f404b40ab8672005c1a3800705960d041ca800d018a02ac51540c5861a33ca015c34106720e541a382fb018a33cc01582d917920fc45e340c589d6138c51a81ad0a7228ea05fc339068e0b2c51680ab817e025a051c00d000e005c19c84e30d7e0d1c27880a3015625a416580bd1b0102fe36184e30d7e13c433b858b090102f68528480815702ac36286bf017a31746098bc9226a1dac7f99013207e2eac23e8c77007e1dcc0fc88171996411c65640bd868e005c36183390d7e1abc05e82cb21462d1205ec47d0e6e314a055c01717ba1abc5f540a3800e380c0064081807233ca006c0810019025e00b809717ba2fe41568b94812f23bc15582af173900462be864d0bf500360038011001a31ec0518456801b005c6308339068e025c0fa800c812f005c5f782ab0552337c23e8bae801b30fc00b8bef001a283c0ff81fd012d0046055801108ad02ae2758457014631ec02384f5087e03cc4bb40a3875600da04bcb670856335a030c1af12b626c2004c23500c2028a003c45700f602040038097001230fc05e80ab002102f66588ecd198d0026003808100f6002405e8c3707e230ea05ec3930431002604b8009176a02ae27a84eb0266110a04bc0970726192c2e840999d5a0fd41fb8cac812f002422b40379afa0c02008cbb511e9)) (q (ReplayFast.packedGroup 6 0x25fc4ac8983190620bc40f87cb126d09164a685a31cce148422a8951215a115c2ff8245130e0aac22585b71d0509161bb8c8302ae20bc4ae892f103e091222ac94d0b4639944a9415782ae3732136c02704da040221ccc830cfa12c4418872304a510de22585b70c7510d6303811a886325ec0d2893c885f19fc1858427051a3632216c67d12c510ae33e8938885319f44c4442786aa31ba210c36908de26ac3b743ed9eb63e3c1f68d3284331a0c10c43ef8cf206ea1f5c50f17090f9e7f2803a842b207c10a43e3867a1722159c221056611ba187c319061d00a6294802887af1bec06c408981ce022407f43d581d22f9a1e9c0fd01fe010406b43a58bbe0e9217bc2f708ad0e9622683a50ef639421d2c4fb0f821ea421040a981520d3a1d1c35d180106ae0d589408153149405480b0873f112425a85328647177c67643178bc22bea135c36304d507de1ba86bd17ed02a6054841303ed08be1ae8316803b08bc00e8da50462368a117cf091dd608bc6df4271881e0c8a0d8c27103610b361b882cc84d312fc13440d182fe03420f0c63703c1035637b80d484531b0c114409580d602520dfc6bb037d0e5e1ee8b80871f036c058438d81fa0404073809a87130d6c1318868870714542a7434b952e176c54c434783061154110410d85ba0c4a055c5f3015500de1a1810d006d0d06292840908062c848b9432b836a24420b2c52502c90936126848686470b94421431786ae274214cc4f30531078e0f19090822f0dec0f7836106460c5c08b85f883c707847ca862f1f3d078631586351f2d01d674e8dd903c2078c03a4317844a162410f429989e20a641a7431589ea2c72189c4c718690c361fb83eb1a3d02d628780b48613137c3fa43018b521022175c4fd09fe27aa174c28f06090b962fa85e90019097e12f81d10b763d3216ec13f05b90b7e30286790a4d0b7609d800885a7385c33f830b12f10b3633f908d1c2d0b2657a867f159906c60f781b0858b15343f442c18f96202440a41b18c4206c42ab42ab8bb6177454342a98b6e1ada140c701199100961be802484f71c048014165898214340b2425d8a520972134c45f0146103c5ba80490ce5099e0f6801484b306143ca825884bb1b5c37a86150e2100a6287802884b320c420342538b6e1ac20ccc4b108ad0596207816508be06640cb8253027e2fa2129c04f00120f042404251899214ea123c09301f109162ed87f2847b14a458242158cd6312a0f4c50b08dd06e65f881e8829b06e422b4107838e11b2076c4fd1a9a385a06ac61504fa17c432c40d18296034a064c803100a3edc40f8b4e813314843cf409581de0252008c011042900a6008802880930044024408b8022022a04bc011012d00c6008803080f70044064401f8022007a038c01100f5018e008807080ab0044031405180220152027c01100a100e6008804e804f004401c402380222002006c011001900260088008802b0dd47e040118046210406a8015002203b41b0810705a61c1c6e0885a802b008c01382451082098413a8279002a22a444488ad111a0d6c0f68099113a1f944128779102a02dc435409999920352013c245047a00540a680d1004e026211ec023029a091442082610abe154413a827907220e344548889115a22342fd823d10d617741ad81ed0f5e1fcc05790aa829b09144208251004609d413c8391002a22a444e8889115a091c446835b0fca000c40e814d1f6e3a5445842519082157c2a885fd04f2008a123c8a9113a177c4444245908209fc011423d89c613947ed423795c2320a11ac45b11a1050e16481ff028508ce2908cc484531184662421989fa19b440987c48297004c007814a842b065c01c8c78817302e421c4213821e06720fdc5a303eb068c0d4899883d30e946b740b5898202d20ecc5030a3d07461f381e883970f942b8415984fa05620e0c51d18f9005e00b8bda837f080c0fd41bd865608da0ddc32b177906de2928bde83630e0c42641af86a6109a0c2c36f061105f632981c682eb0de411f402986c60df4014416388be12fc61a40298df600a4214414589fa13fc4d240ed81da0da40a2415981962ada0a6c1bf03821b041be834e820f157c2a881bf0376087c1728c2281db00540114099820e026205ec4cf0a7d02663b68874802b005438280d4802b0d8c00a86bf0abe15440df81c101da0d3c1cd84e509da09e475085fd10d6026405e40ed81da00546b0855f0ab20df431183790ac622c444688910c0e0532076c8810abe15642a88563034e368446f4015802a212c0d2883c802b20f400a81a7109d0056382801506c620f435f8559037e158c0e0816310aa068c41c8ea510921a4c33f8cfd069e0dec07681591089058e262873a82b308ac428855f0ab21b7c30386231afe37140cd81a3033e380429f883902fa394a0a6c69319dd05162f88c22827b130c8214023827a008c43a413d834a224a099c2511d1d046626590a08223112c22b4107834a008a013c4cb0741008e01181a910ad008e6cb81ad10f9007611a82331dc10046008837d1162158c008837d06f21564349810700460dec1b581bd003a009c088831f028a046428e888d10b619fc0978e1f045e08c4730411990b619fc0978e22822306ec00883310046070416581270d95041e0088379112103ce3218e7a8047) (ReplayFast.packedGroup 6 0x143c4d582d11d12234c11a8479090d0a8613182a084d3242448588fb07ce12da0b1c1c7000e09a40b14039838e00e418a42a18a2a181c2ef863e82b30d9c0ac40398c26103c114805500720efc43041598cea03642f7870e8173032c2f980b902b106fe1a98373037d081628286bb06a602dc1028e1d103a209c3c58727054509ce146836d17c6151a104c66d0d6a203c40887d1103e0e62102c5e1016e082470e41bd898222d20ddc0b3037609fc00a870901bd06ee51782a101660df413f827504f2098400a81bb01b6037c1c98a67142a268451186bb06ae0dcc0f685dd0f960814605881d0eaa1dfc3c5828b047206f4347812d14be146c0d041bb84e602cc150837d04fe09e41308015054a037c20785290726110c30286e914ce28544d086bb06ae0dcc0f685dd0f96081440e877f0f1606ec11c42a5816609d451142a1816609fc532429d865e08a4172420586ae1aec15241c582722f320dfc1ed0bba1aec102829d037e0712102c6bb1c920a845b6820484b709ac12d414f8026003c0a742959a36059c6f14273802a217413c827504fe09844748a67142a28bc52b8a230a0207b43368b5b016e2682135c26b061a0fb2135c3e507e20fcc69142659a6624cc1ef8d2684b731446984117865602c207ac1f1001100ae01582fa80cb290c1328a64802b131400a406381d2018c12d4015802a01942f880f5002a019413e8369022e02cc381817507c60e6a112c52505ba12a2032c01503ae005442e8279022e019404f831f01bd019642e811700ca0c7c00a807784f20a3a03ac11500ea021c01340758182045416e807500ee009a032c01506d2217408b81f704f20194109c1ef06f603a41618b3d00de03fa032c85d00ca045c139821314ca217400a8369022e07dc13c8273002a147411289c1153a2a6c21381eb0a1e1082112c3770d7a005474a882f147608e44d08a2f06aa0c2c28782b2842700541b481f704f21b543698a650baa02bc1128aa313822a7454d83eb0a0614741bb867f06aa0a34371833f105e2a9c3a7821316c90896303851d1d2a20c43ca82b10266008451d8a2f011202440138a5f0276058a032c01506d209ac42e8117052a005413c806504460da4112823f02020da40468087073a05fc253846f09be00da14ac5d50daa1b4c14a42b186ea268451d842f145d0a56532811710ba09cc00a8279047e0da40fb829513822a741f58a9b0a3a0ddc33f835518de0a3437181eb067e20bc10f8347154e1e340e182b120010a5600a8279047e181c74a88330e4a295c21b8a4c84e7217400a8279004a29a2135c0e904e508fe049810083ef09e42a240f5819603d20ebc0cb0bee03d20bac703058d00560ba885d167200520eacb7d031905d650a8a2f0a1e05d400a862501660e1c13f870306c60b6c36d823f1cb200947508545060e0dac4d08a6914761754511867f051a1af41a981ed03ee1e2c417879314ae1dd4170851d016e081c0eb859f0dcd061614a811f0e7d05d60308175002a0aec36d83630e0609ac5bc842d06a62c2c35e83711cb219fc26b81ed030905d600a82bb0db610b418c8015057609fc0ba4015802a29920c2c28d1056061200ac015142903c62d488d4802b217400a83631d160c1c13a8025181615141bd8e57147629a433f840710621e5451d8a6906e219fc11c82e103aa03c40f58e18851f0d8c55c8394802b285451181ed051e21746058015063e178c5a58a3b14d2268435e8aff06b220bc50e871a851f0a3c00aca151446217420f80251816005418e83ee883f217424f8015981621741b185e3002a151450a8a2307df07b453480f1945e28ec28e80f0802b2854511801509c226841ac851d083e08e6517828d1475005600a8a1481f3024c23840f58a221eba00aca2310ba302c1bc84e104c20fbc288826107de181c4d08359002a024c07a80210f5e1754099401583da181c1ba851d1d2a107c00a88330516036c3c080f90472025c5b143ef83da181c1ba89a106b20fbc3ba84a114ad138642e85e314d10fae54d830b15390c660d189dc851f217418c828f07d5135e0d189c0898b068c4d044c38faa202a250c3591d35071613181c487df1af47db877d0f160fbc370449f8726037a154c4b10551127628e8af28783038c073800900f60f04219449b870e02ca24ac52901d2125203ec3cf00f90c461888a2e892b18848bd447b88f60c12159c78d0e3607ac15944858cfa25e4587418f809e063a240c0e7001109ce13981ef1fb2087c5d380f688f31174255849688e313340ca4461810e0022159c369056501de073807688ab0474091800884cb099451141f183e217b2216c11711cd10ae3368357046d045e2d1811704362532214c50b0e0a14f21d1c10f1a8d04f6847813c848b0d6405b851d0459045e08b874d1299045e2d1894d08aa09144a481170746253a08bce670a4209e40748117058603fc063806f215a026a1d1ce670a4210a44a8842b215a115c22583a28857176c28086df0c0a208401a842b06ba046a214ce670dbe00b42ea8521215a115c2258429074710b428e8461074510b613c86df0e3a1a542db85c51f2e3e6c303842c885310a44b384070b6e181c40344618a3a14042308c0112be19b411b446186ae0d7449843a392720e8c4b142ab9f721862122c4550b46253473382451302)))) (q (q (q (ReplayFast.packedGroup 6 0xa4045899704f203841c1812d096a115c0a7899f08ca0c4a012c029122a09e401289a682eb00a40eb899c80a700a448a817503ae145c13c81ab0076267427d844d00a63a5441a87c10a6606e410882b1047e053c4e680c703bb119408641b9895e00e2029c029122a09e4012805313a905d6014891504f2022c109414f847e02240134125989a302a052c4ab04d501d6286807481170d840fb40778a2e127201cc29b007100ee06081f08053069c4c881a711f200ec01484cd122a09fc052403b91f2268c03b802902ea13f426685170076209c3e082b3011611344ce408b8a6612bc4cf407783720ae4154891500ee06e415c89d306a6281c01484cd01260acc294821914022714257814f13c20c7409c80f9024a022c0718247216202bc1d289fa837323e448a8029099a024c0ba82b3134e267410c89a309f60ddc22682a1056226fa0c6c1b9000900a662f81a708ae24540148b41096a245401481dd04d2269427e85170cda1d9c41387c10a6611244ce827f059a0632134c0771329077648a802904fe01dc1b187030a1e00942a286610cd609a425a818d934e0b4c4cb4029834e077448a8029034e06340eecc0704ed063648a8077034e171428789951346269c603899b0b6e113c0c6899f09823e3a0c6c44f0b6e0d8c641843902b220cc33589970e4a11bc2a285d503b902960c680a4859b04e4166408b81163f0c00442cd81520c6215cc02912290a1625a828482eb024c2668174846b08d474542b18a2e12bc15842778a2e09da154c1a71215029604985d70202029406b804d080508d619a8234850b16dc22786b105be18ea13bc9a3134a0c544cd4269834e265211ac0e91019086613a9120830b1774577414f826a053a0a6c14d027304e40c24211896a272a0acc0910f3205620c6c09302eb0edc201415986161a0c154414f86da0a34289830b095e1a0c13982e309b20ae20a2c1ed04090386185828d059902d6257830b043101de62680b5191202d427d80770e2e06344934077816a0a6c0ba8077007203840d6814f07ae05120a7c0b50a5a14bc27f84d509a614ac10882eb05b626ac18d8a8513d217544eb845704c616dc09a86830c82130c24b40e182ea02d40d6815906be0c7c0c6814f01c1063618f8127135619d418d83bb05a20cec0c68fdc82b314ac0ac4175816a395c24a852b035a05660ac82ea816b02d448a40d99026312a05acc4d18be03645ab80b50536395c01c831f034e145c4c8812701f2115c2568315134502d605a81a713490536056831901ca01ec70d800881b32454626835f016a069c14d852b063e036403b803901c205340a7c27f1fba151419d829b0072122c09381d5029e2da20a6c373121a242c47d86bd1b9a0d6c0f6882f0e3608dc1458dc681c30a6c29580d90072122c03b831f06be069c38482690a863a7c19d81270a62053c0ea40d9863e0d7c13b8e5701c20a1205ac0b501b2245203ac19708c601d206cc5e3063e313205ac175035a069c29582bb0d2e27b406c89ab0636056405a870f0c9a275c5808383029a024c6184175989a14ac18f823502ea19d44d5831b0776243c19d832a846b0d2c18f81a70a2e14ac4868c830cfa20c43e9831b07762ce411a88fe86970a6c01c8e57016a246a19fc13513ad0cae03f818d87920632165c34b1519038638680e10e110ade165911e831b02d409389ab0cea0634168814f1d1103861af8276818711d415b40ad83e6038420880c301590b2e2d884a4856f116c23b82d0851f0f747bf42158c6a285a07ac3ff0b8902a6286840f078101d63608529088900e601c81a7133d014e18f828e807324541af81ab0072313418f805300ea317a029cc4d063e14ac0d38c5f0152014c10a8c5f034e02a402980f48153105c626831f06be0df42f18fdd04f217fc4d289a30d8226442ed8003089a1aec1b981ed00760d6c1c4881d0c0a1e2c14580a881eb313418f835f0a561c241954075858e09fc15b8fdd067603d408a86c9011a021c03a40f581ea313210ac2cb18bd014e05a8c4c807324540d58c4d00a600e40d3899c80a7069c18f852b042a014c4fc89fd120a3a54417881f016a27ec01d82cb135d014e1af8c5f063e14ac0298709013e09e4195ce9f067603d2029c05318bd08560d3821513390c6607f80fd010e01ea134c26912190b2e13c8b3481eb1304093830c80a70d7c18f86bf00a5028e046846080a7103c08a85110146039c071807b00121154219808d00a606340ca82cb068a126203ac07501e9059605785d28073149401c834d02c904ce303813285c317741ad84348567117c292809308060ef4086841501c610fa10ac6c102c906ae03b81a7136901de0d5807705c20c7c1af84fd0d8e14ac15981a7042a07dc13c89b7013e3f7419e837d0e12271c3d089bd024e03e422b8c1508920e0a10ac2b3034e145c18f835f09fa049c4d480f908ae305418a89c304fe2d1c15b8fdd138e26dc19d8e05059e0854417431589fa00ec2278d86861b2df47e442fb8a1a2f5203bc1ab05c201dc0d389c480ef01dc0ba82b3834e23f203bc1a711fa0c7c03b81a70566069c18f85e3138e145c2958e170cfe20c43e980b5077626fc11ac33b026a08d403f42e1835a069c4dc42db93de0562159c31b136d0ac62118c82854b15545cc42a3881e210a11ac1270cea) (ReplayFast.packedGroup 6 0x3fc06d80e7061601dc028814f05320aac3ce405188aa096c120819100a2084203ac0150146096c12081910422094c08e805191b20d746e18236806307e477b8f3d04de1e243e682e3079e0d1c79383d11e65009e00a80270166022c18f8b410061009e013807501f60054055910f00a2022c05a8dd9011903ee00a8e110e1202d40d0823f056605d41428577038102ae03a833f015603560f780e90586095c1bf832081570c1c013833f00ea014404580aa819707840f186310c723ea2055c0ab0bae036c12d82530eae031a055c45704b607dc1298159018d02363848529088101d618f80b280cb41340584027836e04fc0bf813b004e0cfc0804037806e0ccc11040318322090412980c717260842012c4c10049008601d80cb067e31e403a80a300421b0c2338cc50146119c0438297002a13742928529201e04e408f803109060644120825b0422031c335850501a9008619f80cb00420b942748064804300ec03a80a3011a021c010833f019600542a481d30156403c08f846301f600c433b848281f70ccc58c40ab8076103c03a808d09be03ec26e80cb067e00842a481d3044632bc858861d01d2014405580b481f708942d68b1c80eb0cfc0d64065819631e414e4021867e032c080803b01460454065833f01fa02341978caf012603a407d813900ea02ac01085c501821a5429880651e2103561ae80d481f700ec091811d0146038407d433f84f202ca11cc3e90769045e4e881a3022d007600e823880cb007403241bb803a06ea00ac01d00290cae00e842c814300740504021803a008218dc01d17d90c5600e8aca862700742294311803a2ba2175c01d09750b8e00e845885bf00744ee42db803a2ac2169c01d15910b3600e8ace858f007454742b9803a2b92159c01d15ad0ac600e8af08553007453c42a1803a2aea14dc01d12d50a6600e8abc850b007455a427d803a2b0213bc01d12e509ce00e898a84e30074491426b803a29fa134c01d1525097600e894c84b7007452f4253803a28ba123c01d1445090e00e8a1484830074533423f803a279a114c01d1409087e00e89f6842700744e74211803a29a2102c01d14ad07de00e8a6483e3007422841dd803a2b9a0ebc01d1405070600e8adc8373007457541b1803a2be20d5c01d1529045e4b6801d1b2e2afa027c5070996013c08b4193835227a20bac01d02ea2b6c265897d034627aa0bac01d0a822b6a0a7c01d159e0c2c5604051803a06844f381ab00a22a04550801515b61aec56b8ab5029e2b0c5e58192829f00740d08aa113ce06ac0288a8103da0dcc00a8adb03762ad410282cd15a9014600e801515b62ad456b8051158602447f0879280a3007456b801d07022ad400a8adb0cda06ec12e86791fae208c391813900a22b640a78ad30962094a028c01d002a0e0412e86790376014430a86570b6a05d435941ad819604020d5c01d0342279c55a801515ae2a841b9801d15ba2e7c56d40c588e60e8c06241a7a08603a43ff41a19b2e126a0c9c683026a09ca0c8c01d1341063e046827d004e04020bec01d1b2a0052052c45704b602940be83ed07d23d9a0bec3f5185105d600e83111485045e1208472821b007448e40ed86ee146c35d86cd103a1d4c7db84db0382124c37140df803a290a06acb250d99031e00e8a3a8183007459840b581be0076626801d18bd02260b18197069a02a40be4053881e08a430e827080733f5c346881c805301b407f40258322064c043804e803b069c0148025003a090c0d68998803b0074014802504fa024c08080c70182053c0ee83d50196175c06d8039137a27f44fa83731b9a20d43ac89270c32022c4ec4039803a00a4012827d0126040406380c1029e077404483d50bae036c0d68053035600e405a8994807327b44f28b0f106a1d640e0812d007102d636482c680a713ec012801d012600a413e8101018e03040a781dd035a266404589a7133e0ddc6e6842b10621e540488aab13c100e6266818e803b00a40128053048632bc493845700520094657805301aa1c5c708824304fa112430a8117096a06b44dc89eb0a2e0dcc00e853301b61f7c3f08753103e06843b389c90b7200e41c0833e80a7115c0148025195e26744d3844909f600a401283d5035a014c1ba8515089213ec01484b5016a14cc3ef82b10ea63edc37286e30c0a19e407689db071e070409681b681db022c25189e4816b112427d84b50705014e4dc89c7182a022c1c189b6804b00a448a808b00a6277c012836104f2281c35d84fd01da0df47ee89d1045e0a3405a866d0ece27fc40e8823104e1e3c3e08e5d0a2e0dbc0e1878b03d60a6410f80cb018e03044fc810d073e27ca076ca070a561c24504809f01da0c7c4e840e180761202029c029122a022c4cb805301c224540ba866d0ece02d42ed80ed104620943918725134e0df44cf82851336024c263834082eb00944d2405380522454045899700a603840128029122a0d8413c828d06da269435d83570cda1d9c40e88230f1e39740e1899d01962e2410f405381c2014c0128029122a022c13c89c5136e26f433687670616032c411823f0e46305454489ba81c30094014891504f214ac070837d1fba2652070c709013e0c7c4ca4053804a00a448a808b06c214ac0d885c0804b268c48a805302ea13ec22680250562)) (q (ReplayFast.packedGroup 6 0x70c1274103845607340dd8125063e049c09d835f03ee00541218241018e0644127836d03862c1c081424f848609042c68190847f0d741ad899084731604144418b8f4607ba060c0c114c10246048818b0a8106960a383b91ec104565dd8115034a2eec5224235809e27c2048c09104530c74059417f80420aa47eb8990812302cc0868191002a0904282831f04a619b435d81bb010e00841218353003a031c0bf818b189620743c8836f01222e3c3c5825b042207ac0f682b706fa38641234227879e0c4a112c3cf05d5087e1e782e284330f3c1d64213879e0eba104c3cf1225081e1e783ca81070f3c0414205879e41c20f9c3cf078907c61e783c683df0f3c0f841e98972115a0f2c3e108ad078e1ee845683c30f6422b400187b60002029c52900a500f6818803c80af0f7402b41df806608e2008c13b002106fe13181be83bb054c0b48e268257006c095410386ba1aec08187ca83b33bbc77986331de10736141813b050d03166cf80c4838b269c08d89a483833f741af8127063e0cec186411383460b7c109811304b208a2065c6890a3a04d45e88865046500d606581e3006a078c31686331e2506de0d481a31201065603682ee8253011c09440cf832a033c195401b8026006c04d417d82fa005473381fa835f171409f414f810e41f2094d017029e0f0a000c1f101421f240008128827f101409f845682ab055424341ad88d20c220d3c4cb065505867338014829b068c4f240d181a21b6206acc990785034606885b10b5e206a068c249057e102422b824905e20f3c06880d480430084086412f86be0c3a089c2df0cfe08a2072c24101b3005408640b581b207bc05a40d9816a07cc13a80e91abe0f4a06ac1ad038206dc0b08d28816b00a41bd827501d22c2410c40ad825e04c4563407f82b63422014c14d04f600a2027c54d044d00f61d88e76805309d41bd814d00523f4c027803d192a1d3403f4085854a441203fc9a314c229b42bb8a6a805309d401481e505e6035418e8307029a013c01e827506f63254014867900fe2644072866d1cc612ac29f87070346257203fc1a7007a01fc336831d060e053402781e50656021408e80ad0169021601e807f0cda0c1c0a680290cf21c1c29f84ab1cc60364280899c80ff09d40a6831d06f63254072404f834e09d41bd814d009e32540428112809f069c027807f0299013e02781a7829a03a46af404f84ea00a40f2804f0de20bcc06a41139b2e0caa027c0290cf2013c01e40ad82260762027c40706ae20bc40f87e5035e284a01ec03d03ca265201ec03d063a07940d18942807b09d40a6837b192a00a433c81e50de20e5404f8fd306a20cd43808117040e00f40d38a7b14fa101c417881f0fca11ac53b866b015a013a0d3ca33022e19e42038fd1146100f60f2814d04ea3f4c08b809f0e021bc41bd8c95005219e40d1896f12e200f44ab414d829a0794129414d839a07140d380290cf209d40ef82291fae20747db81dd029a09ca0efc191005219e4203882f103e3f5c0d341cd838a069c0148679039a087c2b581b8839b069c0e6844683bb101c0d18228839b07140148679103a3edc203821083930aa470e82a0838b071413a8c0f0249071601482750dd2071417983a8838b00a413a86e9046900f601e87ca834f005412040298052069a072c951010b068c4d240359e1a18a47874029a25a00d418e827501d203f407f81c904ea03940148084834f00d418e8124816b2744504893d0e9a27fc09880b481ef073485980450201021601a831d03ca09d40ef80e503b900d613a823504ea027c13a8085040e0dfc7458333066e0ce417e82ff04aa00d405681a7024a025c0e280a301ed069e07e807b021608ca01ace8b06660d841bf82fd04aa069c01a41bd837a078464e8a5a83c317742ed8a12837b047450b85e114d5069e13a852101fa0f4c053843e80ff269c0d1832b0996069a01ac27506fe00d41d9807e806b3a2c1b1836103d2079437f81e1006a0904121819104a60814108866d03b219f4087811304b606f4195420786fe374a042c24f010907a632285fe83c3090412185e1040907761bf847a83af1af435d81b083a304ec7ef416183820f6c69d405780ae1bf40b041c1835a06dc1f883d91a5506de1fa83f3051d06b6132893307ee0f847b9416187ba0c4a09fc13f04be07440b041a18a3a300209dc13b04f207ea0c9c4570896063e0d18192830b13240c14159835205620bac2af022d05660d189e2829f162c0f4413f84be04fc1f483d11a5504fe69183dd1ea104ee09d84cb004104ee09d8507004104ee8218020822b04544f441238e9a27fa08ec9f9023a047e0d1832a823b365c0ee4115822a365c0eb4115835224f207dc263048503062db8a4a817f09a400a8270816b146433e84b3041102ae2838250811b023412340a586b2396c103408d84ea0432045c521215a0e842078f9310c2001c05f407580ea29d42f08aa480eb17742ed8a7080a30b2c02885df0309014618b8aec807726bc2ee89fa806326cc19189f8804f102c0524025852a05c40b48d08804302cc013803b002a09e41b0809f072a0df40108709004a04fc16e813b031d009601d8021004e0092010c08b018e0084013838704f20d841ca833d06fa022c0608695002a027c384862500620cec01d830b00ea) (ReplayFast.packedGroup 6 0x34375841280a7024c0864049800239d40cc8053011e00040248d0d02f20ff42734053800239d425983a1065500ce02b80011cea12cc0cc848b00b60cac1db850d00a616a40198e0700e239b415d86ad1cfa3a0489286ff22cd00ce02d80011cea12cc195841703320edc7378d0d0066084c3db873300b201f2038d02305ea198c23f4053800239d4259832b03322f6473f83cd0d0619f4353869f1c0e09dc1398e6d1d0239f4176857f0546014c038823d0da60b1202dc0491a19015e68680011cea12cc0cc848b1cee1a8c35486af1cfe39f473691171caa016c041832b00ae0edc737408f9c0e123c73840839cee000473a8e710046343404880ba80f304dc00240499ce2008e0008e7503ca05440008e750046381c247805d03e23eec041402382a2000473a804902f639b404180230d5a39f2024c005011e01740a880011cea373c017807d0e521cbc7e287d900f20124112848b0d2a3a0437483971cf501e602e81511b9e00bc03e87290e42000473a8e07091e07c2011c08f000201e418080951cde008c39487211f8a0174024855b091607c2024c2d705f20122047c1510002023c73a4095800201e41d58402811f39fc246874b00eb1efc032c7d90449015e019856d1b260cac395841700ad012649a8e54800301242648000802f0ec405040019ce201947378005002e04fc03a800b0002355c020809501de00848544001802e39dc20d808f036a0ec4000408f802e39dc48187ad0e4216640248e5500d2081203ac4bf00910196032804907f6343400b885308ee0cac0b38dce80cb1334024c0171cee00140a38e70802f39c40248d0d07fe005c00285eb1cde011c26584bd001601ac04d4017809234341ff8e71002e2f6400285eb1cde11b403a809100c901d60248d0d07fe39c400285eb1cde461c72a84751cfa11dc6e7846d00ea39b416882ad053606042608e0700160b6416d918f027202a46604075809234341ff8e7100ea39bc2f5800480eb05440248d0d07fe134400b8bd9020d01960e384d08093012400240579fe60822024c0491aae39c40f183f91cde106c04780570b7e164c0ed9051044d015e73881e30092355c1fc8e6f083600cc2b38209014a1ec2024ce7103c601d4267808f07f239bc055815b02e2059c7038e6d1b9e09240248e551b16169402b84191cf215f403240ab8066078c02e807d06561cb420b80a58f46089a03ace7103c60fe4737803300ba01e408680ff00ea029403e87150e51023e73881e307f2023c73740a58b3a169473d81b51ca9023e31281df011e39e42ce80f2811f18940f1821f20a2076a03acd0d01fe04040b3815b1b9e0124703405184fe058409d80a500a2023c00a8261037a02bc38090390c0a08fc03a8a13132214042e38111034602f419540758276014400a80af20721814380852302c209fc05281bd011e01d413080ab133a1f2c0d1882506561c9405e8bbb0c7902ae1c480ab022102be0528051011e01d405780c3018a297425089a6818b0d6c17081a10a0a2672061c7750ef23edc4128e1d1d2a2972057c161027609fc05281bd011e01d400a8261143604cc8968bba814b01440478075002a04ec140823f014a264450d85050c0e3a5408d882f034617543a7881f127e11ac33584cb0189029609d8051047e0054140850902c2023c03a827f04ea09840f680a5134e0b0405781c3013102962ee83750c0e032431e8bbb014a071426981650459029628282e080a30584047807504fe04ec0e680c3014a014450c8a5b037a0912052c1cd002a1c040b08a6f002a0734052816100ea04ec1308a190a3a099c06d8d5e818705844d240a5802a1c040b0808f00ea181c537405180ea058400a870102762a640f6808f072609fc130805115de140c25080b703461ddc052832b100a043c17b84cf0921023e047827f02c229aa047c27f011e047403a801504c2030c0f685e11c3a20943bc8103019e399450440cf84fe030c130808f023a01d40f685e11c3a20943bc8103002a0dd40ab8122818704ec13f8a16811f00546cb827f129e023c0d1801504fe048a047c08f0726005438283910502142403a827f0276410c20780cf12ba07b406140cf84fe068c4d140c3931e257449e898d06e61af433e8577080e0d642828117105e08dc38d866b0186218414588e0811f332400a407584ea00540e6870504fe01d4556813b14ea0d6c3808aaf0e9a2aa41bb8157023a270c2828aaf0e9a2aa433e821b080e08dc2ea882f0cd61d3c06281a30996259203ac015039a1c1413a8a25002a07343808275144e073413f801504ea04ec130823f011e01d41bb822b0c0a033c4de89911c3a055c41289bf0e4a04f2067c27504fe04ec03a801504c21fcc40e88251f6e1c9464180cf14e229cc09ec13d05ed033e13a827f027601d41c98a1f0fe6209c39388250e4a141400a8261016e0bdc0d1819d0656043c2678093019d08ae115811a811f04ec0478991002a09d409d83a10346132c4aa408f84ea023c115c5051325023e1bb85dd002a142409d823f04ea1b3c40e8fb71b9a28844c98d99011d086e5548aaf1386328c64141cd9b2200520e1caf70f5d06ee13f821b021904be7f58232824b01ac61c410386b23a5a00ac01504fe02ca00ac015011a02ca00ac1f70376005409d822b039a04940938103025e))) (q (q (ReplayFast.packedGroup 6 0x12f4006402180fe246200ec1531be500360c881a304ba0034086801501b202cc64881910166043401080d9003a00a4015826904d60aa435d835d02fe0dbc5c9828d103a06ac013878a8057094c059801d021a00a4063801d016603941468191001a07dc3e5881d0d760d64086836f17261e2c108802783d600aa00ec191004e008412180d9048e07b40638253003a0902013c0d90166091c0868021001a07dc00a831d01f6090c1298241004e19b42ee887a8057005407486211019009e0868015013e0364120800d03ee009c384824306fa0e541af8253061606fc0638029048d009e006810d002a036464681d0801b02cc5a0800c803b0d7435d8038801b00ac072810d01660644017800d03460c6c01381b90656147400e4027811600ac18d8191034602cc00680e5021a01dc013801d804200547ee833b063e0d7c09381c1059e0754335812d030211ac07f881d01b63822006c02b01ca0644089800d003a00840d5826b17260aa200ec10d065602e4030400d832200ac072800d021e00747eb881d1f6e00bc0868033059a0b4c2bb80890629007601580e50322044c017810d002a0a8413e829b05b6147433f8e05105e20c441a881f0fa61d64235866b105a007417d8695053204d430c849701b6117418c85b30cd202c41df8054803b12ac0cc847308be0a62006c1f906360394282810d002a007413e82db1c0a20bc3a7881f0aba1fcc101820101ee003200ec50506ba1aec3368fd71046209c414878f0e4e157403d801d0f4d01ee19682b4805f00ac017881d1f6e031c019ce05042100be20b81910166039408680151fae11ac70e866b005e01840e4835f063e3672017c1910042047a015c10d002a02cc38e808f01b202cc0868029048e0dcc046819104a600ac017807b017e0c4405b8503023e03641aa837303ae043418e80330562021c417874f17c6067408782a7053e03e40cc848480f7068c195803300f605142bb82b880f715dc163402f86e603640d881ab028a06e2015c191016600bc04880b306f204340148015063a053c1ca83330056038c09c80a300f500ae00a80fd012e00aa017c08d021a005401740918346009a047c49b1682037a046c08d0042043400a871d05750236010810d01720cac0d18190811702240864083802a011c041407380e602c2043cc83036101fe088891e806702cc0198087012205041bc807f021900ce00a8cc1004200ca043c4c10452456a03fc087005201fc2a24083809a040203fc333005501ee00a807b0201017628384c908ee11a423a8bc080b3016402e407d802a040203cc07900fa3e1c2f58f9480fb08ec1dc8f7480f33da47a981471eb901d61018a1280a3014469b406980d23442032c0651df501c67908f2902de345202ec05d1eb901a6773816f1dd101460288f5e80cb344c0b78f0080bb0e9c7ba405b8462050a02cc0590bd6078c69240599ea61764696405783520532028c16f0bb23dda00ac01500a207d201fcd3d03c63e0200ac015007e132c02885a2807f00541d080150656132c2a0801480770014639803f1a3d005e00b82c8806300c44c885df0075014e029816702a6342a029c07f1b950126377834e807b014438e402f811200bc0b1403383760054816808c804f09741958cc906561c044a980270a4242b40038033032e02a46af40338a42331409784630151009e19583a109561c1438388f71236009c290850911ca1414215867d190623ac4178831215a0d7c40f872317761fcc35b85d5060e022c7058345188100be60c81e6804f0cac0fb802712a60a042184027923e07dc290843100a207dc19586df1c2612ac01781170e3a25d43a68027130e1a5441887d302921f3c065402f83ee10c4214898d127a3f5c40e8fb7004f10c40fb874d016a261c587896480470cc48c940178d0619f4568400d800239d400b8d0d00f2008c00b8d0d000239d40b9800c8047005c686805d1ce100360008e75004639fc00680171a1a08943eb87210e9639c2011c0171a1a39c4011832b082e009c73b800d005e160489780050c4a07c40c587bc805f005c0008402804f000473a86a91cfa16d400680171a1a009c23e8dcf005e01f4032872e802f005c0008e75007a00cc02483fd1cee000473a86a908fa39f200bc03300920ff473b80011cea02ec0298e070066012473883fd1cee00140008e75012203441958e55082e01a400b86a91d0239f43518e7f05ea426a029c033009239c41fe8e770b32003400280011cea01d417340499cde00340028033000239d4738840100a607cc3dd8ff3009239f434f81cb1cfe3a040788e78809339c400080330802014c0068005009239ec0f987bd0f4615fc02b86250c5240947408e790aa61b4c2fc8417044d015e002821f006501267388001006610040298e6f001a001473a80dd1cf2012473e86ad0d3e072c7368e7f0f5a19943908e5500d2081a024c001006601242004053800239d42d0859d0b4a39fc73d8e550cca39b43568e7d0093469c740403d82d6373a019c0011cea39c40f08004801b122c000800d1d0239d473b86a31cfe1aa473e87fb09660664041832b076e105c737856d04321ec43d18005007a07ba006c0011cea12cc0cc848b009200cc1fe8e71091a123c73f8e070b52014c195850d00e239b43568e7d1d02197c892857f0ff6) (ReplayFast.packedGroup 6 0x1c2c3118023015500462a5854900ee027c311400b805e0254008807f0b8a01dc016808b065600540138079027e006c863800b007a1a540198017022218cc31b80ad1c41002e0088001005e025403f85c5027e0104045809b0032035c1b0806f0036009c07790c7013e01dc0168093065604ac0238169009a0c941c5800b03a64274004400b827e0054005822106860c14042882100f600d40ba4011811607ea000c02f012a00b403e801501fa01ac04580590026020c02280270022000401f805d1ab617ac6ae405d883a0804509403f9d3217ac7544011802a020c03e8095005a010c07e806b00260cac01f80750af2004201fc015007e0cac03881ff142610642bc805c80e335d42f58d76807f01c401f8075883a01d2038cd6b0bd635b2036c3290b7a01c2030c02f0051016600a838c80ab0cac04880831d6e0f0c027803300a6051c34e8f3080a737840b381531a320c0c714404d809a17ac11d8f2c809b3c8c0a38f1e809303bc051403f9e0617ac77e402b8c4a00542e283290b96076431a86371e6d00960598d148043005419485cb1ddd000e01f8087004a00840f181e51f220164024808b005611dc6f98cb50006023402690651af500fe010805900063dd464d8137007e11dc2348ded02ce0284057402580b20124001808900a6326c01240538092022402c80210006078c65a80248043012402c80031a5a2cbc69a81e1007e0084012c025012901360268eb7035a1092012c08d00fa020c23484251d6d008602c80490042351411c8096804301640248d2d1a6a078401f8477015e3adc010804d004e021c48d8d0102a2342402980250122066c0a5890d05ea082a024c0491a5a34d40a38d3e809301240d981e31f0d01267ca81771ee900760088477005e01e4017801108ee01640088477005e010c02a80491c62057400e8f2480ab00bc721815d003a3ce2024c011008600bc2f58e3902ba3cbc00ec0f50496049404a401180a600446e5815f1bf200bc00e80491bf611b46f685eb1bd101260a38dec80230124017805302a6007402a8e4d08da004202ac1471c7101260b581531c95007600e8e42808f011c0a3823b1bc9011e6f585eb1bcd00ce0248033017608ec0a38f5680670224024847700aa00cc0a98169008e051c83b8e3c808f011c79e80d31c8d01566f781471be900ce02480331a5e06cc7bd404983d23e947c580491a8205bc7b6816700a9017e046809480933e2c7cd85eb1eda07a47d2804900ab11dc6fe40498092054c727404983d23e947cd85eb20ee3db201cc01501863c1201bc32905d20c9a018c4630141007e19b834905aa088450540098162039c071800901160cac2e2801f0106035c00a809b0201007e0168079034600c2008ce390bd638c2004c0e7005a007c0048477035d002601680e7003e004c00880e30012005401b8099035d00de23180370e7d007e00a80ef0446022c3a34013802a004c136401181ce004407180db011a0184003801f0012042c27c840d219e171400a802d006a04fc08e8099014a11d4476808b0656045c0c780770346281c4ff8a090072140411780ec807319b4503402d800e17540448061011a00e402a809d202e02d400a808f00be04fc03680b7082a002408480b9082a175400a805f08760f4c07e817d005a083c10e80490e1502e601c8055016a023c04e9017011204fc0038061011a175400a805f016e10542e784ef016203bc00f824c816f060427c84990216431a05ac09d007202240758055202e06ba04ec08901160272059c1691a09027601c8089004e15e202ac089004e01543268039013a065409f409d80aa00e42bc90168073022401c80ae80f702f403d823b0bd63e2203dcf55028e3daa02ec05d02a6352a01cc03900fe07d202ecd4f1aa617ac6a840398112023481780390b0e02cc04585f900f6017201cc089011a40bc04e8015011e04fc05f81f902fa17e42c480b5018a03bc08a8387005a00e40a3823b1ae23a4405c8ef919aa1d0a01cc005018600e4137878520261d0c3b98d728073030c05b862f0071031605a809d01620454016c17d005902d6044809d02fa031406380b101160cac05a802d80ee027c01640c7811202bc04e8089011e03a407380c5011a40bc0be85f90b0a018405a8077005a10f427784870e8204fa062c09d011e04fc720806701ce0154195815d02a63cdc2538df0817f022404e808f011a40bc2ff85fd00f6162405f80c5020a031c2f5816c818f38bc0cf8db0818b03140a3823b039d03160628daf033e38b2062c3b90311030e78083b91df502fe09f8015219a022c195818f016a2eec0028d791e0a07f44c881a30ce2061c195409d8112171409f808b013902f67cc81a51ef102ee7bd8f9b07723d8a05cc62d0c723bfa05bcf5f0c5e3bea05ac19302b102ce0419016811f19342e24089810e023a02ec1b7019901560448054801b017400640af834e0032055c1290019029606a800c8147418400640a18466003204fc0b5001902660c2800c812f026400640959b220032049c489001902463a2800c811f410c006408d8a6a0032045c4cb00190226290800c810f141c006407f8e0e003203dc705001901de380800c80c314dc00640558232003201cc3b91eed00ce0a381771a7100be264800c805742d400640299c5a38cc1dc8e40804f)) (q (ReplayFast.packedGroup 4 0x1b45d883290b7a00840778041156600147908f391dc636a415e8f288007009c01780870122002c11a80951d76029c2778009000200b4045832b002a0a4c006800f0026010402581550006019402880050afe43240ff85ab00c62834034400d812a3aec0538625005a005406b800d000a1d4461c807301de000c032803b00a2016c034400d814e035c1b281f9012a3aec27b8087012201fc0168007002a160c10685c30b56018c61c80ef01ce0384001806500a201a404082910242085c1c282ed0049002e04a807f00120004017808b0656009c09f8041060601840988056801300040178095005a001c045832b00be0054013808708ea11a423b818301063adc1e18059003e13e40538019001201fc04883290b7a013c79d80530d3a00ca004c015005e0254016808b0106016423a84770306001c043805f08d20f0c00f84f9014e0064000832b001203fc058907700220ca42de81dd1bb9002604a802f001100060178095005a001c02f80150116009c0438001001611d423484770306020c1e1801f09f2029c00c8017001a002621d817d0011005e03f8016803323b406b401786560ca42de8054801b022c195802f012a00b4005801501fe41dc00e8083013601bc1e1854d004e152c0588ffb0a92004400b86ef006e0034015818e802f) (q (ReplayFast.packedGroup 2 0x141818029004e002c02c80ef00cd002e09880c0800b005400780130082010c022818d132208543384003800200bc04a802d01160cac00a800300fa03f402c804500d6004c0c681a31321000e0048003000a012409f4005805e025402f80031d7610f2001c09500fe0024000802f005a022c195800b0006) (ReplayFast.packedGroup 1 0x890002022c4738001034623e2000c00100be42c4000802f000e02a40cb8030800300bc00185c501160cac0048001027e0254016803900f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31037 : (runProg 6 (evenMask 217) (s31037,get4 s31037 0) p31037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h78 h79 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R Z5181 u78 78),Z1111,Z1111⟩,⟨(R (R Z1865 u99 99) u104 104),Z6402,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2785,(R Z7289 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z165 u20 20),(R Z4174 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1248 u84 84),Z5459,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u106 Z2184 106),Z6556,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3007 60),(R Z7511 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4757 u8 8) u78 78),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1410,Z5954,Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z6726,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,(R (R Z7652 u99 99) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z600,Z5025,Z600,Z600⟩,⟨(R u93 Z1592 93),Z6116,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z7039,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,(R Z7777 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1143,(R (R Z5334 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1948,Z6440,Z1948,Z1948⟩,⟨(R u103 Z2833 103),Z7337,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z194,(R (R Z4290 u20 20) u84 84),Z194,Z194⟩,⟨Z1311,Z5537,Z1311,Z1311⟩,⟨(R Z2237 u99 99),(R Z6592 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3056 60),(R Z7530 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4804 u8 8),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5998 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6841,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,(R Z7689 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7094 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,(R Z7810 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3986 u8 8) u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1178,(R (R Z5364 u20 20) u84 84),Z1178,Z1178⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6474,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R Z2866 u64 64),(R Z7371 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z276,Z4362,Z276,Z276⟩,⟨Z1347,Z5646,Z1347,Z1347⟩,⟨(R u106 Z2272 106),(R (R Z6626 u64 64) u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7546,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,(R (R Z4938 u20 20) u84 84),Z548,Z548⟩,⟨(R u93 Z1492 93),Z6034,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6872,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3385,Z7724,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5110 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1756 106),(R Z6258 u99 99),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2677 u84 84),Z7152,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z5404 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6512,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2927 113),Z7495,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z329,Z4696,Z329,Z329⟩,⟨Z1382,Z5774,Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3233 u64 64),(R Z7570 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z573,Z4968,Z573,Z573⟩,⟨(R u93 Z1528 93),(R Z6072 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6952,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7745 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z983 u84 84),(R Z5136 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z6364,Z1827,Z1827⟩,⟨Z2754,Z7242,Z2754,Z2754⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1120,(R Z5189 u78 78),Z1120,Z1120⟩,⟨(R (R Z1869 u99 99) u104 104),Z6412,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2809,Z7309,Z2809,Z2809⟩⟩,⟨⟨Z174,(R (R Z4254 u20 20) u84 84),Z174,Z174⟩,⟨(R Z1253 u84 84),Z5476,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u106 Z2188 106),(R Z6566 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3018,Z7515,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4764 u8 8) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,Z5966,Z1416,Z1416⟩,⟨(R u109 Z2357 109),Z6759,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3311 u124 124),(R Z7663 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z607,Z5045,Z607,Z607⟩,⟨(R u16 Z1623 16),(R Z6134 u99 99),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3550,(R Z7784 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R (R Z5340 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨Z2843,Z7347,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4298 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5573,Z1321,Z1321⟩,⟨(R Z2241 u99 99),(R (R Z6600 u64 64) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3066 60),(R Z7534 u99 99),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4889 u8 8),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6006,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6849 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3351,(R (R Z7697 u99 99) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5088 u78 78),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6204 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7120 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R (R Z5373 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2041,Z6484,Z2041,Z2041⟩,⟨Z2873,Z7377,Z2873,Z2873⟩⟩,⟨⟨Z286,Z4454,Z286,Z286⟩,⟨Z1353,Z5675,Z1353,Z1353⟩,⟨(R u106 Z2279 106),Z6634,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3179 u64 64),Z7550,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4943 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1496 93),Z6048,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6903,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,(R Z7729 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z907 u20 20),(R Z5116 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1788 u39 39),Z6268,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2681,Z7182,Z2681,Z2681⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5411 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u106 Z2164 106),Z6524,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2942,Z7499,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z336 103),(R Z4737 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1390,Z5809,Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z6678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,(R (R Z7597 u99 99) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z577 16),Z4981,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),Z6082,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6957,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7754,Z3498,Z3498⟩⟩,⟨⟨Z988,(R Z5144 u78 78),Z988,Z988⟩,⟨Z1831,(R Z6372 u104 104),Z1831,Z1831⟩,⟨Z2770,Z7252,Z2770,Z2770⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R (R Z5317 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u109 Z1906 109),(R Z6420 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,Z7313,Z2817,Z2817⟩⟩,⟨⟨Z182,(R (R Z4266 u20 20) u84 84),Z182,Z182⟩,⟨(R u93 Z1286 93),Z5499,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z6574 u99 99),Z2199,Z2199⟩,⟨(R Z3046 u124 124),(R Z7522 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z460,(R (R (R Z4785 u8 8) u20 20) u84 84),Z460,Z460⟩,⟨(R u60 Z1426 60),Z5980,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),(R Z6810 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3316 u124 124),Z7676,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5073 u20 20) u78 78) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1647,(R Z6168 u64 64),Z1647,Z1647⟩,⟨Z2574,(R Z7086 u99 99),Z2574,Z2574⟩,⟨Z3572,(R Z7798 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R (R Z5350 u20 20) u84 84),Z1155,Z1155⟩,⟨(R Z1971 u104 104),(R Z6458 u99 99),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2850,Z7357,Z2850,Z2850⟩⟩,⟨⟨Z255,(R (R Z4310 u20 20) u84 84),Z255,Z255⟩,⟨Z1328,Z5593,Z1328,Z1328⟩,⟨(R u60 Z2250 60),(R Z6608 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7538 u64 64) u99 99),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4908 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1484 93),Z6014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u16 Z2453 16),(R Z6856 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3357,(R Z7702 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z790 16),(R Z5097 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7131,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7848 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R (R Z5380 u20 20) u84 84),Z1190,Z1190⟩,⟨(R Z2051 u39 39),Z6494,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2881,Z7390,Z2881,Z2881⟩⟩,⟨⟨(R Z295 u78 78),Z4520,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1357,Z5704,Z1357,Z1357⟩,⟨(R Z2293 u124 124),Z6648,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3183,Z7554,Z3183,Z3183⟩⟩,⟨⟨Z565,(R (R Z4950 u20 20) u84 84),Z565,Z565⟩,⟨Z1500,Z6056,Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z6923 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R Z7735 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z932 u84 84),(R Z5123 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1819,Z6288,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z7204,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4138 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,Z5422,Z1229,Z1229⟩,⟨(R u106 Z2174 106),(R Z6536 u99 99),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2982 106),(R Z7503 u99 99),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z382,(R Z4742 u8 8),Z382,Z382⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z6688 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z7637,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z582 16),Z4990,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1566 29),Z6090,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R Z6992 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,(R (R Z7769 u99 99) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5152 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6382,Z1835,Z1835⟩,⟨Z2775,(R Z7266 u104 104),Z2775,Z2775⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5325 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1936,Z6430,Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z7317,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4276 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1304,Z5508,Z1304,Z1304⟩,⟨Z2219,(R Z6582 u99 99),Z2219,Z2219⟩,⟨(R Z3050 u124 124),Z7526,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4790 u8 8) u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1440,Z5990,Z1440,Z1440⟩,⟨(R u45 Z2394 45),Z6833,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R Z7684 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z6186,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z7090,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3579,(R Z7805 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,(R (R Z5357 u20 20) u84 84),Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z6466,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2859,(R Z7365 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R Z268 u8 8),Z4336,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1337,Z5612,Z1337,Z1337⟩,⟨(R u60 Z2262 60),(R Z6618 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7542 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z541,(R Z4915 u78 78),Z541,Z541⟩,⟨(R u93 Z1488 93),Z6022,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6861 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3375,(R Z7707 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5104 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R Z6232 u64 64),Z1750,Z1750⟩,⟨(R Z2651 u20 20),(R Z7142 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4052 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1196,(R (R Z5386 u20 20) u84 84),Z1196,Z1196⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6504 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2890 u104 104),Z7491,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z299 u78 78),Z4556,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1368,Z5743,Z1368,Z1368⟩,⟨(R u45 Z2307 45),Z6658,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3207,Z7559,Z3207,Z3207⟩⟩,⟨⟨Z569,Z4957,Z569,Z569⟩,⟨(R u29 Z1508 29),Z6064,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6948,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7741 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z959 u20 20),(R Z5129 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1823,Z6354,Z1823,Z1823⟩,⟨Z2742,Z7208,Z2742,Z2742⟩,Z3729⟩⟩,⟨⟨⟨Z141,(R Z4156 u78 78),Z141,Z141⟩,⟨Z1241,Z5438,Z1241,Z1241⟩,⟨(R u106 Z2178 106),Z6546,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,Z7507,Z2999,Z2999⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z4752 u8 8) u20 20) u78 78) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1406,Z5868,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3293,(R Z7643 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z593,Z5007,Z593,Z593⟩,⟨(R u93 Z1580 93),(R Z6098 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z7010 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R (R Z7773 u99 99) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z1095,(R Z5161 u78 78),Z1095,Z1095⟩,⟨Z1858,Z6392,Z1858,Z1858⟩,⟨Z2781,Z7273,Z2781,Z2781⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5183 u78 78),Z1114,Z1114⟩,⟨(R (R Z1866 u99 99) u104 104),Z6404,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2786,(R Z7291 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4176 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1249 u84 84),Z5464,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u106 Z2185 106),Z6558,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3009 60),Z7512,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z406,(R (R Z4758 u8 8) u78 78),Z406,Z406⟩,⟨Z1411,Z5956,Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6753,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3305,(R Z7655 u99 99),Z3305,Z3305⟩⟩,⟨⟨Z601,Z5027,Z601,Z601⟩,⟨(R u93 Z1594 93),Z6128,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R Z7045 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,(R Z7779 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1144,(R (R Z5335 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1956,Z6442,Z1956,Z1956⟩,⟨Z2835,Z7341,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4292 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5554,Z1315,Z1315⟩,⟨Z2238,(R Z6594 u99 99),Z2238,Z2238⟩,⟨(R u60 Z3060 60),(R (R Z7531 u99 99) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z499,(R Z4808 u8 8),Z499,Z499⟩,⟨(R Z1462 u124 124),(R Z6000 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2411 109),Z6842,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,Z7691,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R (R Z5084 u20 20) u78 78) u84 84),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6198 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7099 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3593,Z7818,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3988 u8 8) u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1179,(R (R Z5368 u20 20) u84 84),Z1179,Z1179⟩,⟨(R (R u103 Z2027 103) u104 104),Z6476,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2867,(R Z7372 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z277,Z4364,Z277,Z277⟩,⟨Z1348,Z5658,Z1348,Z1348⟩,⟨Z2273,(R (R Z6628 u64 64) u104 104),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7547,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z554,(R (R Z4939 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1493 93),Z6036,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6876,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,Z7725,Z3412,Z3412⟩⟩,⟨⟨Z883,(R Z5111 u78 78),Z883,Z883⟩,⟨Z1761,(R Z6260 u99 99),Z1761,Z1761⟩,⟨(R (R Z2678 u84 84) u124 124),Z7165,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R (R Z5407 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6514,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2933 113),Z7496,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4716,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1383,Z5779,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R Z7580 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z574,Z4973,Z574,Z574⟩,⟨(R u93 Z1530 93),Z6074,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6953,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7746 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z984 u84 84),(R Z5139 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,(R Z6366 u99 99),Z1828,Z1828⟩,⟨Z2757,Z7243,Z2757,Z2757⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,(R Z5192 u78 78),Z1124,Z1124⟩,⟨(R Z1870 u104 104),(R Z6414 u99 99),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2810 u39 39),Z7310,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z176,(R (R Z4256 u20 20) u84 84),Z176,Z176⟩,⟨Z1254,Z5477,Z1254,Z1254⟩,⟨Z2189,(R Z6568 u64 64),Z2189,Z2189⟩,⟨Z3038,Z7516,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4766 u8 8) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),Z5974,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),Z6774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3312 u124 124),Z7667,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z611,Z5050,Z611,Z611⟩,⟨Z1639,(R Z6136 u99 99),Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z7083,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3551,(R Z7785 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1148,(R (R Z5341 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1968,Z6452,Z1968,Z1968⟩,⟨Z2844,(R Z7353 u99 99),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4300 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z5580,Z1322,Z1322⟩,⟨Z2242,(R Z6602 u104 104),Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R Z7535 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4894 u8 8),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1473 29),Z6008,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R Z6850 u99 99),Z2435,Z2435⟩,⟨Z3352,(R Z7698 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z5089 u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z7122,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R (R Z5376 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2042,Z6486,Z2042,Z2042⟩,⟨Z2875,Z7378,Z2875,Z2875⟩⟩,⟨⟨Z289,Z4462,Z289,Z289⟩,⟨Z1354,Z5693,Z1354,Z1354⟩,⟨(R u106 Z2281 106),Z6636,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3180 u64 64),(R Z7551 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4946 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6907,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,(R Z7731 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z5117 u78 78),Z926,Z926⟩,⟨Z1789,Z6270,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4126 u20 20) u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1225 u8 8),(R (R Z5413 u20 20) u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u106 Z2165 106),Z6528,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2946,(R Z7500 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),(R Z4738 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1391,Z5810,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3243,(R Z7608 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u16 Z578 16),Z4986,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1553,Z6084,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7756,Z3500,Z3500⟩⟩,⟨⟨Z1042,(R Z5146 u78 78),Z1042,Z1042⟩,⟨Z1832,Z6376,Z1832,Z1832⟩,⟨Z2772,(R Z7259 u99 99),Z2772,Z2772⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R (R Z5318 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6424,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),Z7314,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z185,(R (R Z4270 u20 20) u84 84),Z185,Z185⟩,⟨(R u93 Z1287 93),Z5501,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z6576 u99 99),Z2205,Z2205⟩,⟨(R Z3047 u124 124),(R Z7523 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z471,(R (R (R Z4787 u8 8) u20 20) u84 84),Z471,Z471⟩,⟨(R u60 Z1429 60),Z5982,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2383 45),(R Z6821 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,Z7678,Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5074 u20 20) u78 78) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1650,Z6178,Z1650,Z1650⟩,⟨Z2575,(R Z7087 u104 104),Z2575,Z2575⟩,⟨Z3574,(R Z7801 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z5351 u20 20) u84 84),Z1158,Z1158⟩,⟨(R Z1972 u104 104),(R Z6460 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,(R (R Z7362 u99 99) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z256,(R (R Z4312 u20 20) u84 84),Z256,Z256⟩,⟨Z1329,Z5598,Z1329,Z1329⟩,⟨(R u60 Z2252 60),(R Z6610 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7539 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z522,(R Z4910 u78 78),Z522,Z522⟩,⟨(R u93 Z1485 93),Z6016,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),(R Z6857 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,(R Z7703 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z796 16),(R Z5098 u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1736 u42 42),Z6216,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2626 u99 99),(R (R Z7137 u99 99) u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3637,(R Z7851 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4036 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,(R (R Z5381 u20 20) u84 84),Z1192,Z1192⟩,⟨(R (R Z2052 u8 8) u39 39),Z6496,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2884,(R Z7394 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z296,Z4534,Z296,Z296⟩,⟨Z1358,Z5712,Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z6652 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,Z7555,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4951 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1505 29),Z6058,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R Z6924 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R Z7736 u99 99),Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),(R Z5125 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1820,(R Z6292 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2720 113),Z7205,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4142 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1230,Z5425,Z1230,Z1230⟩,⟨(R u106 Z2175 106),(R Z6538 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2989 106),(R Z7504 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z385,(R Z4745 u8 8),Z385,Z385⟩,⟨Z1395,Z5856,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,Z7638,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z583 16),Z4997,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6092,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2528 49),(R Z6993 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R (R Z7770 u99 99) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5153 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z6384,Z1836,Z1836⟩,⟨Z2776,(R Z7267 u104 104),Z2776,Z2776⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5326 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1937,Z6432,Z1937,Z1937⟩,⟨(R u103 Z2829 103),Z7318,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4277 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨Z2222,(R Z6584 u99 99),Z2222,Z2222⟩,⟨Z3051,Z7527,Z3051,Z3051⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4793 u8 8) u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1442,Z5992,Z1442,Z1442⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6834,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3323,(R Z7686 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5078 u20 20) u78 78) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1656 u80 80),Z6188,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2579 49),Z7091,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R Z7806 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,(R (R Z5358 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u103 Z2019 103),Z6468,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2861 u64 64),(R Z7367 u99 99),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z269 u8 8),Z4350,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1344,Z5620,Z1344,Z1344⟩,⟨(R Z2264 u42 42),(R Z6620 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7543 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z542,(R Z4916 u78 78),Z542,Z542⟩,⟨(R u93 Z1489 93),Z6024,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),Z6863,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3380,(R Z7709 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5105 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6242,Z1751,Z1751⟩,⟨Z2660,(R Z7145 u104 104),Z2660,Z2660⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,(R (R Z5388 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z2056 u8 8),Z6506,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2892 u104 104),(R Z7492 u99 99),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z300,Z4608,Z300,Z300⟩,⟨Z1369,Z5745,Z1369,Z1369⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6660,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3208,Z7564,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z570 16),Z4961,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),(R Z6066 u99 99),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6949,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3471,(R Z7742 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z960 u20 20),(R Z5132 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1824,Z6356,Z1824,Z1824⟩,⟨Z2748,Z7209,Z2748,Z2748⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4168 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1242,Z5441,Z1242,Z1242⟩,⟨(R u106 Z2181 106),Z6548,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 Z3000 60),Z7508,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4753 u8 8) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1407,Z5871,Z1407,Z1407⟩,⟨(R u45 Z2331 45),(R Z6708 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R Z7644 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z594,Z5008,Z594,Z594⟩,⟨(R u93 Z1581 93),(R Z6100 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R Z7011 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,(R (R Z7774 u99 99) u104 104),Z3533,Z3533⟩⟩,⟨⟨Z1101,(R Z5163 u78 78),Z1101,Z1101⟩,⟨Z1859,Z6396,Z1859,Z1859⟩,⟨Z2782,Z7278,Z2782,Z2782⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1117,(R Z5186 u78 78),Z1117,Z1117⟩,⟨(R (R Z1867 u99 99) u104 104),Z6408,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2787,Z7307,Z2787,Z2787⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4184 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1250 u84 84),Z5469,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u106 Z2186 106),Z6560,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3012,(R Z7513 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4759 u8 8) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5958,Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R Z6756 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3306,(R Z7661 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z605,Z5042,Z605,Z605⟩,⟨(R Z1604 u79 79),Z6130,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2553 113),Z7047,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,(R Z7780 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,(R (R Z5338 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1957,Z6444,Z1957,Z1957⟩,⟨Z2840,(R Z7344 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4294 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5555,Z1316,Z1316⟩,⟨(R Z2239 u99 99),(R Z6596 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 Z3061 60),(R Z7532 u99 99),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4854 u8 8),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6002,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6843,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3335,Z7692,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6200 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7110 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3594,Z7821,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3994 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R (R Z5369 u20 20) u84 84),Z1180,Z1180⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6480,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2868,(R Z7374 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z283,Z4422,Z283,Z283⟩,⟨Z1349,Z5668,Z1349,Z1349⟩,⟨Z2275,Z6630,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7548,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4941 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1494 93),Z6038,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R Z6877 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,(R Z7726 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z904 u20 20),(R Z5113 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1786 u39 39),(R Z6262 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7169 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1210,(R (R Z5408 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u109 Z2122 109),Z6516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7497,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,(R (R Z4733 u8 8) u78 78),Z332,Z332⟩,⟨Z1388,Z5802,Z1388,Z1388⟩,⟨(R u109 Z2317 109),(R Z6672 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),Z7585,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z575,Z4975,Z575,Z575⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6954,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7747 u64 64) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z985 u84 84),(R Z5142 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,(R Z6368 u99 99),Z1829,Z1829⟩,⟨Z2763,(R Z7248 u99 99),Z2763,Z2763⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R (R Z5313 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1871,(R Z6416 u99 99),Z1871,Z1871⟩,⟨(R Z2812 u39 39),(R Z7311 u99 99),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z178,(R (R Z4258 u20 20) u84 84),Z178,Z178⟩,⟨(R u29 Z1255 29),Z5480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R (R Z6570 u99 99) u104 104),Z2197,Z2197⟩,⟨Z3043,Z7517,Z3043,Z3043⟩⟩,⟨⟨Z455,(R (R Z4767 u8 8) u78 78),Z455,Z455⟩,⟨(R u60 Z1420 60),Z5976,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6794,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3313 u124 124),Z7673,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z5052,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1641,Z6146,Z1641,Z1641⟩,⟨(R u113 Z2557 113),Z7084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z7789 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1149,(R (R Z5342 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1969,Z6454,Z1969,Z1969⟩,⟨Z2846,(R Z7354 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z244,(R (R Z4306 u20 20) u84 84),Z244,Z244⟩,⟨Z1323,Z5582,Z1323,Z1323⟩,⟨Z2247,(R Z6604 u104 104),Z2247,Z2247⟩,⟨(R u60 Z3068 60),(R Z7536 u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z512,(R (R (R Z4905 u20 20) u78 78) u84 84),Z512,Z512⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u16 Z2448 16),(R Z6851 u99 99),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3353,(R Z7699 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5091 u78 78),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1733 u42 42),Z6210,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2612 113),(R Z7128 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4016 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5377 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2044,(R Z6490 u64 64),Z2044,Z2044⟩,⟨Z2877,Z7383,Z2877,Z2877⟩⟩,⟨⟨Z292,Z4494,Z292,Z292⟩,⟨Z1355,Z5694,Z1355,Z1355⟩,⟨(R u106 Z2283 106),Z6644,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R Z3181 u64 64),Z7552,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4947 u20 20) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1498 93),Z6052,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6918,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R (R Z7733 u99 99) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z930 u84 84),(R Z5121 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1791 u39 39),Z6274,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),Z7202,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4128 u20 20) u78 78) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5414 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u106 Z2170 106),(R Z6532 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z2959 60),Z7501,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4740 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1392,Z5813,Z1392,Z1392⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3245,Z7625,Z3245,Z3245⟩⟩,⟨⟨Z579,Z4987,Z579,Z579⟩,⟨(R u29 Z1564 29),Z6086,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R Z6973 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,Z7757,Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5147 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z6378,Z1833,Z1833⟩,⟨Z2773,(R Z7260 u99 99),Z2773,Z2773⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R (R Z5322 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6426,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2821 103),Z7315,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4272 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1292 93),Z5502,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z6578 u99 99),Z2209,Z2209⟩,⟨(R Z3048 u124 124),Z7524,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z480,(R (R (R Z4788 u8 8) u20 20) u84 84),Z480,Z480⟩,⟨(R u60 Z1432 60),Z5984,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2385 45),(R Z6831 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z7679,Z3318,Z3318⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5075 u20 20) u78 78) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1653 u80 80),Z6180,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z7088,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R Z7803 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R (R Z5352 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R Z6462 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2853,(R Z7363 u99 99),Z2853,Z2853⟩⟩,⟨⟨Z257,Z4318,Z257,Z257⟩,⟨Z1332,Z5603,Z1332,Z1332⟩,⟨(R u60 Z2259 60),(R Z6612 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7540 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4911 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1486 93),Z6018,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,(R Z6858 u104 104),Z2467,Z2467⟩,⟨Z3372,(R Z7705 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5102 u78 78),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1737 u42 42),Z6224,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2628,(R Z7138 u99 99),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R Z4046 u8 8),Z88,Z88⟩,⟨Z1193,(R (R Z5384 u20 20) u84 84),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6498 u99 99),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2887 u104 104),Z7489,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z297 u78 78),Z4536,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1359,Z5720,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6654,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3198,(R Z7556 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z567,Z4952,Z567,Z567⟩,⟨(R u29 Z1506 29),Z6060,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6946,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R Z7738 u99 99),Z3462,Z3462⟩⟩,⟨⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨Z2734,(R Z7206 u99 99),Z2734,Z2734⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,Z5427,Z1235,Z1235⟩,⟨(R u106 Z2176 106),(R Z6540 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2991 106),Z7505,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z391,(R Z4746 u8 8),Z391,Z391⟩,⟨Z1396,Z5859,Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z7640,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z584 16),Z4998,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1568 29),Z6094,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6996,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R (R Z7771 u99 99) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5159 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z6388,Z1837,Z1837⟩,⟨Z2779,(R Z7270 u104 104),Z2779,Z2779⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R Z5328 u20 20) u84 84),Z1141,Z1141⟩,⟨Z1940,Z6434,Z1940,Z1940⟩,⟨(R u103 Z2830 103),(R Z7319 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4278 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1309,Z5527,Z1309,Z1309⟩,⟨Z2225,(R Z6586 u99 99),Z2225,Z2225⟩,⟨(R u60 Z3054 60),Z7528,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z488,(R (R (R Z4794 u8 8) u20 20) u84 84),Z488,Z488⟩,⟨Z1445,(R Z5994 u99 99),Z1445,Z1445⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6839 u99 99),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3326,(R Z7687 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z696 u13 13),(R (R (R Z5079 u20 20) u78 78) u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1657 u80 80),Z6192,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2587 49),Z7092,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3582,(R (R Z7807 u64 64) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3978 u8 8) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,(R (R Z5362 u20 20) u84 84),Z1175,Z1175⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6470,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R Z2862 u64 64),(R Z7368 u99 99),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4354,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1345,Z5638,Z1345,Z1345⟩,⟨(R u106 Z2269 106),(R Z6622 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7544 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z546,(R Z4917 u78 78),Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z6026 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6864,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3382,(R Z7710 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5106 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 Z1753 106),Z6246,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2675 u124 124),(R Z7146 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,(R (R Z5389 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z7493 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4616,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1370,Z5746,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z7565 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z571 16),Z4962,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1510 29),(R Z6068 u99 99),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),(R Z6950 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7743 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z962,(R Z5133 u78 78),Z962,Z962⟩,⟨Z1825,Z6360,Z1825,Z1825⟩,⟨Z2749,(R Z7240 u104 104),Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4170 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1243,Z5442,Z1243,Z1243⟩,⟨(R u106 Z2182 106),Z6550,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3005 60),Z7509,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4754 u8 8) u78 78),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1408,Z5907,Z1408,Z1408⟩,⟨(R u45 Z2332 45),(R Z6710 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3298,Z7647,Z3298,Z3298⟩⟩,⟨⟨Z595,Z5010,Z595,Z595⟩,⟨(R u93 Z1583 93),Z6106,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),Z7029,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z1107,(R Z5164 u78 78),Z1107,Z1107⟩,⟨Z1860,(R Z6398 u64 64),Z1860,Z1860⟩,⟨Z2783,Z7281,Z2783,Z2783⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,(R Z5188 u78 78),Z1119,Z1119⟩,⟨(R Z1868 u99 99),Z6410,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2796,Z7308,Z2796,Z2796⟩⟩,⟨⟨Z172,(R Z4188 u78 78),Z172,Z172⟩,⟨(R Z1252 u84 84),Z5475,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u106 Z2187 106),Z6564,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3015,(R Z7514 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4763 u8 8) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5962,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6757,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3310,(R Z7662 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z606,Z5043,Z606,Z606⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7054,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,(R Z7782 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R (R Z5339 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1960,(R Z6448 u64 64),Z1960,Z1960⟩,⟨Z2841,(R Z7345 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4296 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5572,Z1317,Z1317⟩,⟨(R Z2240 u99 99),(R (R Z6598 u64 64) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3062 60),(R Z7533 u99 99),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4863 u8 8),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6004,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2420 109),(R (R Z6848 u99 99) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7695,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R (R Z5087 u20 20) u78 78) u84 84),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6202 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7119 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,Z7825,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5371 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6482,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2871,(R Z7375 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z285,Z4450,Z285,Z285⟩,⟨Z1350,Z5674,Z1350,Z1350⟩,⟨Z2277,Z6632,Z2277,Z2277⟩,⟨Z3158,Z7549,Z3158,Z3158⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4942 u20 20) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1495 93),Z6046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6887,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7727,Z3417,Z3417⟩⟩,⟨⟨(R Z906 u20 20),(R Z5114 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1787 u39 39),(R Z6264 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7174,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5410 u20 20) u84 84),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2128 109),Z6520,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z7498,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1389,Z5807,Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,(R Z7589 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z576 16),Z4977,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6955,Z2522,Z2522⟩,⟨Z3496,Z7748,Z3496,Z3496⟩⟩,⟨⟨(R Z986 u84 84),(R Z5143 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,(R Z6370 u104 104),Z1830,Z1830⟩,⟨Z2764,Z7251,Z2764,Z2764⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R (R Z5314 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2816 103),(R Z7312 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z180,(R (R Z4262 u20 20) u84 84),Z180,Z180⟩,⟨(R u93 Z1281 93),Z5494,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R (R Z6572 u99 99) u104 104),Z2198,Z2198⟩,⟨Z3044,Z7520,Z3044,Z3044⟩⟩,⟨⟨Z459,(R (R (R Z4784 u8 8) u20 20) u84 84),Z459,Z459⟩,⟨(R u60 Z1423 60),Z5978,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6798 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3315 u124 124),Z7674,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z5053,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1645,Z6150,Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z7085,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z7797 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R (R Z5347 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1970,Z6456,Z1970,Z1970⟩,⟨Z2847,Z7356,Z2847,Z2847⟩⟩,⟨⟨Z247,(R (R Z4308 u20 20) u84 84),Z247,Z247⟩,⟨Z1327,Z5583,Z1327,Z1327⟩,⟨(R u60 Z2248 60),(R Z6606 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),(R Z7537 u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4906 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6012,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u16 Z2450 16),(R Z6854 u99 99),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3355,(R Z7700 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z789 16),(R Z5093 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1734 u42 42),Z6212,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2614 113),(R Z7129 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7846,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R (R Z5378 u20 20) u84 84),Z1187,Z1187⟩,⟨Z2047,(R Z6492 u64 64),Z2047,Z2047⟩,⟨Z2879,Z7386,Z2879,Z2879⟩⟩,⟨⟨(R Z294 u78 78),Z4506,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1356,Z5701,Z1356,Z1356⟩,⟨Z2286,Z6646,Z2286,Z2286⟩,⟨(R Z3182 u64 64),Z7553,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4948 u20 20) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1499 93),Z6054,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6922,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R Z7734 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R Z931 u84 84),(R Z5122 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1818,Z6286,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7203,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4132 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5417 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u106 Z2173 106),(R Z6534 u99 99),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2978 106),Z7502,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z380,(R Z4741 u8 8),Z380,Z380⟩,⟨Z1393,Z5816,Z1393,Z1393⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,(R Z7635 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z580,Z4989,Z580,Z580⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6088,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2526 49),(R Z6974 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,Z7761,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5148 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6380,Z1834,Z1834⟩,⟨Z2774,(R Z7263 u99 99),Z2774,Z2774⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,(R (R Z5323 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨(R u103 Z2823 103),Z7316,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z189,(R (R Z4274 u20 20) u84 84),Z189,Z189⟩,⟨(R u93 Z1299 93),Z5505,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R Z6580 u99 99),Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z7525,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4789 u8 8) u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1434 u20 20),Z5988,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6832,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3319,Z7680,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1654,Z6184,Z1654,Z1654⟩,⟨(R u49 Z2577 49),Z7089,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R Z7804 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1169,(R (R Z5353 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1975,(R Z6464 u104 104),Z1975,Z1975⟩,⟨Z2856,(R Z7364 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z267,Z4334,Z267,Z267⟩,⟨Z1335,Z5608,Z1335,Z1335⟩,⟨(R u60 Z2261 60),(R Z6616 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7541 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4912 u78 78),Z536,Z536⟩,⟨(R u93 Z1487 93),Z6020,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2473,(R Z6859 u104 104),Z2473,Z2473⟩,⟨Z3373,(R Z7706 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5103 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1749 106),Z6228,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u60 Z2645 60),(R Z7139 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4050 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,(R (R Z5385 u20 20) u84 84),Z1195,Z1195⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6500 u99 99),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2889 u104 104),Z7490,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z298 u78 78),Z4554,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z6656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,Z7558,Z3206,Z3206⟩⟩,⟨⟨Z568,Z4953,Z568,Z568⟩,⟨(R u29 Z1507 29),Z6062,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6947,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R Z7739 u99 99),Z3463,Z3463⟩⟩,⟨⟨Z953,(R Z5127 u78 78),Z953,Z953⟩,⟨Z1822,Z6352,Z1822,Z1822⟩,⟨Z2736,(R Z7207 u104 104),Z2736,Z2736⟩,Z3725⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4148 u78 78),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1236,Z5434,Z1236,Z1236⟩,⟨(R u106 Z2177 106),Z6544,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2994 u124 124),Z7506,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4749 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1401,Z5864,Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6700 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3292,Z7641,Z3292,Z3292⟩⟩,⟨⟨Z585,Z5006,Z585,Z585⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6096,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2530 49),(R Z7004 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R (R Z7772 u99 99) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z1091,(R Z5160 u78 78),Z1091,Z1091⟩,⟨Z1838,Z6390,Z1838,Z1838⟩,⟨Z2780,Z7272,Z2780,Z2780⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R (R Z5331 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨(R u103 Z2832 103),Z7330,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4280 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1310,Z5532,Z1310,Z1310⟩,⟨(R Z2236 u99 99),(R Z6588 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3055 60),Z7529,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4795 u8 8) u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1451,(R Z5996 u99 99),Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R Z6840 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z7688 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1658 u80 80),Z6194,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2588 49),Z7093,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,(R Z7808 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3980 u8 8) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R (R Z5363 u20 20) u84 84),Z1177,Z1177⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6472,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7370 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z273 u8 8),Z4356,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1346,Z5643,Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R Z6624 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7545 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z547,(R (R Z4937 u20 20) u84 84),Z547,Z547⟩,⟨(R u93 Z1491 93),(R Z6028 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6869,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3384,Z7712,Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5109 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1755 106),Z6256,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7148 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,(R (R Z5403 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6510,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),Z7494,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4694,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,Z5757,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7566 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z572 16),Z4966,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),(R Z6070 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6951 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7744 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z979,(R Z5134 u78 78),Z979,Z979⟩,⟨Z1826,Z6362,Z1826,Z1826⟩,⟨Z2750,Z7241,Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4172 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1247,Z5449,Z1247,Z1247⟩,⟨(R u106 Z2183 106),Z6552,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3006 60),Z7510,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4756 u8 8) u78 78),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1409,Z5935,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z6712 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3299,Z7648,Z3299,Z3299⟩⟩,⟨⟨Z599,Z5023,Z599,Z599⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z7033 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3538,(R Z7776 u99 99),Z3538,Z3538⟩⟩,⟨⟨Z1108,(R Z5179 u78 78),Z1108,Z1108⟩,⟨Z1864,(R Z6400 u64 64),Z1864,Z1864⟩,⟨Z2784,Z7285,Z2784,Z2784⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31037 ok31037)
