import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 8707745999584586399782) (lf 57349)) (node (lf 101715094446217) (lf 954862087988478004) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 109963242962996) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 9002947957855609290808) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 1008901980485697582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 8560081960708442816524) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 954870333050617872) (lf 8781713142954398154832) (lf 6420178585566483398790)) (node (lf 1450033) (lf 8264952076524132401176) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 698134917183275016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 10067050518) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108525670547) (lf 864777994370547742) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 85767142080540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1044931880975925296) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 127556503011396) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1597587) (lf 3522863) (lf 828759094365454384) (lf 1597587)) (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669808) (lf 116561118134336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6375989279) (lf 8560172030501967134728) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490004101) (lf 3539297) (lf 8781541999571487998020) (lf 13490004101)) (node (lf 12416589989) (lf 8265042144118633463824) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 954862082686812212) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 101164599672846) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398537) (lf 819738699561877528) (lf 8781713156148537688168) (lf 44533509398537)) (node (lf 12148170899) (lf 7896161310237346398232) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 698139315632504846) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 1071939182068957206) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822230220957683957892) (lf 13087653934) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 114359611883600) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753462083774) (lf 129756331606096) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 8781541988576371720240) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 116553870327875) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 8781587002582412951560) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624500363) (lf 3187075) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 7181033515) (lf 6641539518842936737816) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 100060793241654) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7674728318260832927758) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256140) (lf 10940022812) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447573) (lf 105563585773596) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1062934734143586324) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 108862791794726) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 1597516) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 7084369466302363254814) (lf 516139) (lf 516139)) (node (lf 5973401625) (lf 639585919782993928) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 8781695110963702595632) (lf 2617434119)) (node (lf 1351717) (lf 6641530507245635469328) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 7379562416274619760686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 711647910458277904) (lf 1098987168514900038) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 117657945423896) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 963875879145553984) (lf 44535388872717) (lf 44535388872717)) (node (lf 893029) (lf 135249863294996) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 810733699934355484) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 16509747227) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 134152230699056) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 864786790463569966) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 963857187447881758) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 130851011411976) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 1044925280483475492) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 8560226090190170095654) (lf 1138821)) (node (lf 828746454143238280) (lf 1008913530995081268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581247) (lf 117659824472116) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 8781442887394336833544) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143287027277828) (lf 3391835) (lf 1062950674377670712) (lf 9740205143287027277828)) (node (lf 12282290311) (lf 8264925050528321617936) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 7379517383576880857140) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 891789697939456012) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908614) (lf 734172511369134104) (lf 1153055658985029712) (lf 783713206245908614)) (node (lf 4362477585) (lf 7822239225953552613400) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 698136016963354636) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944113) (lf 17181098006) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525703317) (lf 89620801503262) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 963856087936253980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 891820488761327684) (lf 48934106488855) (lf 48934106488855)) (node (lf 208914994790492) (lf 135253084520516) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 103914386137229) (lf 954873085252239432) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744817) (lf 13422411848) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827031) (lf 9076680864566774104072) (lf 1827031) (lf 1827031))) (node (node (lf 13490135177) (lf 3342691) (lf 936856480538820676) (lf 13490135177)) (node (lf 15637717129) (lf 1008885487811280912) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 963869282075787316) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 9530179598) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724190736521) (lf 107212584878104) (lf 1153056760107286632) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 6420178592157042720796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 882790748645785614) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 96768029491236) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 12214255651) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 127553751547992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 17181573200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 8560226095687728234544) (lf 11074183301)) (node (lf 999886538786652302) (lf 123156241842254) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 7379508373079091216430) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 1044909887320686600) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3416479) (lf 1153051260133146692) (lf 42333143932939)) (node (lf 15771984011) (lf 711652309242986520) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 954863182198456374) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 1153035863346249742) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 116558702215196) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 12349300792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706416615636) (lf 129753513033766) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118209782161559) (lf 14227767331) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 864777995108745246) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 6789077433839769534472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 17181818990) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 1153055656837546032) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 86871082516496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 7896071250339426730030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 9664225296) (lf 8781695123058330501190) (lf 25840603750411)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 109956397891656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906717924) (lf 8707691946493453205524) (lf 15906717924) (lf 15906717924))) (node (node (lf 29139004497941) (lf 1008895937198424092) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 819740899189112860) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 828752501791981604) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 108863999754296) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 954858789453594670) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 8265105202209998159902) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 7305649318299359805448) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 9003074047650059616292) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 9076734924254977064998) (lf 1138823)) (node (lf 237595) (lf 900827140743299136) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 12214435894) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 7231952413996934955016) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778631) (lf 3539291) (lf 9003056044246666379320) (lf 10268778631)) (node (lf 11208532105) (lf 8264952072126085890064) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 7379562419573154644020) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 1153049057351761932) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 878288798956634136) (lf 1108013059601662040) (lf 26939175854093)) (node (lf 106114751783057) (lf 7896071238244798824472) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523123217) (lf 792718755963994124) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315529777) (lf 7305703369191469744150) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516339626117) (lf 954849988058832926) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1062957274601717828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001711) (lf 127556637229126) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8781532981377116962864) (lf 2483134469)) (node (lf 990895282651873428) (lf 10939383884) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 639052) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555800657) (lf 8560181037701221892104) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 2885787659) (lf 3457393) (lf 9002947964452679057476) (lf 2885787659)) (node (lf 15637880969) (lf 6420169582758764707864) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 8265105214304626065460) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 954852741401444376) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 711654508132024348) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329702032) (lf 1071941932995690510) (lf 123159329702032) (lf 123159329702032)) (node (lf 958579) (lf 11006574628) (lf 958579) (lf 958579))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416622745) (lf 8264925058224903012382) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1099008061853302892) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 16375513176) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3195205) (lf 9076734929752535203888) (lf 1105927)) (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 7896017207143898185774) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 8707908112678497615880) (lf 827427) (lf 827427))) (node (node (lf 86321394720907) (lf 3539325) (lf 8707800060372300988486) (lf 86321394720907)) (node (lf 26941189349391) (lf 95667712540696) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 7822320312737077985344) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 6493929535256949604372) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 900827138327379996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 720923) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 101166881374256) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 900806791993557022) (lf 1564851) (lf 1564851)) (node (lf 5973286937) (lf 96766150443016) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 8707610890496253411364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 1026919682161262724) (lf 95667175669776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834057990151) (lf 7822320302841473335342) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 864770297789153296) (lf 1062963868517204048) (lf 43433863667727)) (node (lf 131403384971407) (lf 7822203197156533583896) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 117653516173388) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 10603749406) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 8264961085922410414108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206549) (lf 1098968479434702884) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986815065) (lf 129754720993336) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945329673) (lf 819754092724666420) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 109962840309806) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 6494001586253917896712) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 7674638259462424887334) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 9003074048749571244070) (lf 1204363)) (node (lf 1286299) (lf 105558351306816) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568176) (lf 123157516910646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338127) (lf 8707691939896383438856) (lf 6510338127) (lf 6510338127))) (node (node (lf 9731907717) (lf 3440993) (lf 7674737355146901635140) (lf 9731907717)) (node (lf 15637815463) (lf 7822284257551779889168) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 7674521152677973508110) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398543) (lf 783709902542848024) (lf 140753326932056) (lf 44533509398543)) (node (lf 3691405331) (lf 963853888912982040) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 1044920335097200652) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 7674728322658879438870) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6641530511650192507012) (lf 1008895937332641822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 105563719991326) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 108862053744710) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577847519) (lf 135253218738246) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 116561319460940) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151792) (lf 14227767374) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348688) (lf 1153030365385375752) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3408249) (lf 1062957271447437380) (lf 11476770955)) (node (lf 1044936279761125512) (lf 702645109854011416) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 8560081961807954444302) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559497) (lf 963877532842246168) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 8264852999531353325596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 882790749048438804) (lf 7718232147) (lf 7718232147)) (node (lf 958549) (lf 17181212708) (lf 958549) (lf 958549))) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 810734799580200990) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 6493884492663606050824) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1071953475720118320) (lf 4764803079)) (node (lf 1351843) (lf 7379382255796850196496) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 819750794793762862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9003074032256896827400) (lf 1990885) (lf 1990885))) (node (node (lf 79174300680324) (lf 684626312694005776) (lf 1153035867104346182) (lf 79174300680324)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 954868679756578880) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 114359142055956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 85767142006812) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 783712102304301084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 15838961772) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 11811881008) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900690) (lf 15033983072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 86866653708318) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 114358336749576) (lf 778323) (lf 778323)) (node (lf 3490065) (lf 1153022670682914852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8560181064089500958776) (lf 1122313)) (node (lf 56628003266567) (lf 109960827043856) (lf 56628003266567) (lf 56628003266567)) (node (lf 127008023060679) (lf 963865983540887598) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 129751768203276) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387271) (lf 89619861979152) (lf 140751447720016) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 7379508360984463310872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556295) (lf 1008923970718318668) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 96767089967126) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657363) (lf 810734798842003486) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 7822284264148849655836) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 1071947981182058534) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852597305) (lf 17181376568) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573028832560988168) (lf 98966985867316) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 747672310840082440) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 7305793449980110340134) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7674737338654227218470) (lf 90119)) (node (lf 828746454143238280) (lf 954862082686738484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 12080218164) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 792708307113869320) (lf 761941) (lf 761941))) (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9076734934150581715000) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 123154966773776) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 7896161322331974303790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 963849490866397200) (lf 9003074071839315427408) (lf 711647915559436422)) (node (lf 35737416622097) (lf 7084369463003828371480) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929432590) (lf 10402988040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 129752439291926) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283283) (lf 900806791725080606) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 954848888547278876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 1062946279485440048) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862694456) (lf 129755526299716) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 9076626843361478115376) (lf 7158066364012550996100)) (node (lf 10478020865789331144716) (lf 109964249628744) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187618913452080) (lf 117660629778496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321431) (lf 8707745983091911983112) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268844169) (lf 3162467) (lf 9002902928456405270596) (lf 10268844169)) (node (lf 11879620745) (lf 79170072313872) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 963869282075770932) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 107761669537806) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457605750796) (lf 864774695835664408) (lf 9003074085033454960744) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 8265096191712208519192) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 10403037198) (lf 6510223433) (lf 6510223433)) (node (lf 7718199347) (lf 140747555405846) (lf 7718199347) (lf 7718199347))) (node (node (lf 7822230220957885309060) (lf 12080021539) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 117658348077086) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1062963868517138459) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255903944894) (lf 130855843250256) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 9002902917461288992816) (lf 10000375941)) (node (lf 105014031999119) (lf 116561319460942) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 9002947931467330224136) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1153049061109858372) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 6715326495137909162008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035209) (lf 954863182198439990) (lf 128107132035209) (lf 128107132035209)) (node (lf 860263) (lf 936826793724870670) (lf 860263) (lf 860263))) (node (node (lf 936845489248256136) (lf 10469531676) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702859493557) (lf 109961632350236) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 1098963531162615828) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 114360350015526) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 1335374) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 819741998700740638) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 9002650693891923230728) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 135255768875116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 8781713125362212110384) (lf 4765048839)) (node (lf 1315079680977813508) (lf 7379400270195359711248) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 954873085387358340) (lf 864786791067549742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 878288798419763216) (lf 1107994367903858758) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 123155503644696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1008911876090347584) (lf 59928820162573) (lf 59928820162573)) (node (lf 893005) (lf 17181081620) (lf 893005) (lf 893005))) (node (node (lf 15944596496403) (lf 963859940924637212) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 810733700068573212) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 16510050422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 135251742343216) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 95662612267043) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 1008893184392675358) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 134149546344456) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 1062939679261392932) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8707800042780114944038) (lf 1204357)) (node (lf 101165338640520) (lf 100060658950198) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 761885) (lf 9002803816279254106120) (lf 761885) (lf 761885))) (node (node (lf 84122371432583) (lf 3440987) (lf 1098979471933505592) (lf 84122371432583)) (node (lf 100617059360903) (lf 810727102864588816) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 819754093328646196) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 936825694213242892) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 702645109250031640) (lf 1062977062656868440) (lf 783713206178758790)) (node (lf 1369129474381430800) (lf 8264961083723387158552) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465229) (lf 698139315498287116) (lf 5436465229) (lf 5436465229)) (node (lf 7449747505) (lf 6789140491931134230550) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190661) (lf 86866653634590) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 1008892084881047580) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 936856485035114564) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994790460) (lf 17181474884) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 882802289893998640) (lf 2483101701)) (node (lf 121506572181645) (lf 963880277192015939) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 116561655005256) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038111) (lf 1153029265873731592) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 8560226106682844512324) (lf 7379382255801213173892)) (node (lf 12416589961) (lf 8265096187314162008080) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 1008905279020580916) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 127552879132686) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 83568118489112) (lf 9003083094431732973676) (lf 97316511015053)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 891797947900542990) (lf 15034097864) (lf 15034097864)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447000599) (lf 12215148598) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 7379481342685233922078) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 17181139032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 15570108504) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8707800048277673082928) (lf 13221666949)) (node (lf 999903581552459926) (lf 123158389325902) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 810743595539005486) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 1062924286098604040) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143965709) (lf 3441021) (lf 1153052359644790852) (lf 42333143965709)) (node (lf 1053937981793255562) (lf 7822131139562495524888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1044949476249747592) (lf 1008906378532208694) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 1062927584633487374) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422724115) (lf 864776894858919964) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 13154607172) (lf 1744981) (lf 1744981)) (node (lf 134706416615604) (lf 130853024677926) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488019) (lf 14228414548) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 5973385241) (lf 8707538817509052563464) (lf 5973385241) (lf 5973385241)) (node (lf 3457291) (lf 135256305746036) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 1153056756349190192) (lf 10134610055)) (node (lf 10773348927598900822020) (lf 7084261372214724771856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794827) (lf 13087408144) (lf 1153049061244076102) (lf 43432789794827)) (node (lf 131403519221903) (lf 7379481339386699038744) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 954873077803089992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906717924) (lf 891794095985967124) (lf 15906717924) (lf 15906717924))) (node (node (lf 46731190542357) (lf 1008892084880957468) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 819740899323330588) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 882795697320525860) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913385) (lf 114361557975096) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346057) (lf 963865988708352046) (lf 48929945346057) (lf 48929945346057)) (node (lf 499741) (lf 98967723868206) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 738665111585325064) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 6789194543922755797030) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1153035864956862502) (lf 1204359)) (node (lf 253979) (lf 105558217064483) (lf 253979) (lf 253979)) (node (lf 1564847) (lf 12214452278) (lf 1564847) (lf 1564847)) (node (lf 123160135106716) (lf 7305739390291907379208) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 110511187370119) (lf 3318163) (lf 9076843020541638803512) (lf 110511187370119)) (node (lf 15637733541) (lf 8264961079325340647440) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 864790089602433076) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 10939990040) (lf 140753058463832) (lf 44531361898509)) (node (lf 12953460881) (lf 8265006119719660945432) (lf 12953460881) (lf 12953460881)) (node (lf 6510223439) (lf 828747552983023628) (lf 6510223439) (lf 6510223439)) (node (lf 7047094321) (lf 792716003695263766) (lf 7047094321) (lf 7047094321))) (node (node (lf 117108525670533) (lf 954870333990141982) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 1071964473856475204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001663) (lf 129755660517446) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 9002893910262034235440) (lf 4630618117)) (node (lf 990895282651873420) (lf 5235114051) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 14227767372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 8707754990291166740488) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033287691) (lf 3482023) (lf 9076734940747651481668) (lf 5033287691)) (node (lf 828759099600830600) (lf 6641530511643681980440) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559503) (lf 954846689523949592) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987297813) (lf 711654508266242076) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 10403086356) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 129753378816036) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526425) (lf 7084360459103108497438) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 1108015261108060268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 16509747288) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1153035865627951152) (lf 1006706695)) (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 8264952088618760306734) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 3383707) (lf 8781587036667273412678) (lf 86321394720901)) (node (lf 61026184060971) (lf 98966247473176) (lf 61026184060971) (lf 61026184060971)) (node (lf 99740291179273090748661770) (lf 7896107289032050409536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 96766955749396) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 85767007789084) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1269848) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705476960436) (lf 107763951239216) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 900806792127774750) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 101164197019656) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 6789194542823244169252) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7896107279136445759534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 1071971067906162768) (lf 87420906365067)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784583) (lf 123151745400908) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449960527) (lf 9003074038853966594068) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 882796796832153638) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 130854232637496) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846101) (lf 864790095440904244) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565801316508) (lf 11677564974) (lf 105565801316508) (lf 105565801316508)) (node (lf 1663131) (lf 6789149491433807593480) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 7231952435987167510576) (lf 1335435)) (node (lf 1302683) (lf 954868679756505152) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 109964048269376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 7305793433487435923464) (lf 6510338079) (lf 6510338079))) (node (node (lf 110510650499205) (lf 3473761) (lf 891820484265033796) (lf 110510650499205)) (node (lf 12416508041) (lf 8265006115321614434320) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 7822320306140008218676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 90169483231246) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175837705) (lf 810737553325326360) (lf 1108019656671527000) (lf 26939175837705)) (node (lf 7717969971) (lf 954846689524039704) (lf 7717969971) (lf 7717969971)) (node (lf 44535388905489) (lf 1062934733606715404) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657385142991847472) (lf 1153030366324899862) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7822122132367603810436) (lf 1008913529518686238) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1044943975603830854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999085790) (lf 17181491270) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 891809489148756016) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 117653516156995) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119024) (lf 14362001486) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457315920) (lf 936823495189987336) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 3424633) (lf 1071964470836396100) (lf 13624254603)) (node (lf 1044936280432230536) (lf 702645109988229144) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 8707655914397899292686) (lf 16577781959) (lf 16577781959))) (node (node (lf 792713258540826760) (lf 1008913529116033048) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973740181) (lf 95667980976156) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 891797948303196180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 958517) (lf 96768163708966) (lf 958517) (lf 958517))) (node (node (lf 100615582834835) (lf 622627) (lf 100615582834835) (lf 100615582834835)) (node (lf 499755) (lf 7822230222052832739358) (lf 499755) (lf 499755)) (node (lf 53332287348761) (lf 78074452492296) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 134155988795496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 1107982273275953200) (lf 1543626759)) (node (lf 1368227) (lf 684626313432203280) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 819750794927980590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1153051256106614792) (lf 1876163) (lf 1876163))) (node (node (lf 85771571798154) (lf 878285499884830736) (lf 1044943972181147718) (lf 85771571798154)) (node (lf 61026049810471) (lf 10201169944) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 963875879145537600) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 9932832788) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 107212853329948) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7822203199355556839452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 15973179502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 127555160834096) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026202252887867526) (lf 810743601377476654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 954849988058906654) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 9127526408) (lf 778315) (lf 778315)) (node (lf 3522833) (lf 882795692824231972) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3490133) (lf 936849883469054008) (lf 13745036271623)) (node (lf 10846928735012479320070) (lf 9664299024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 1008901980485681198) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 79170072240144) (lf 8707908152260916215888) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 810731500911099928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 1008922871206674510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 101165136543766) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 819744752982736926) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 900805692481929244) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 882802294390292528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852466233) (lf 108864805060676) (lf 7852466233) (lf 7852466233))) (node (node (lf 84122774184073) (lf 98961147322420) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 8707610875103090622472) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 7674728331454972461094) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 891803991590617126) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 954870335466537012) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575599) (lf 12080234548) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 8560081958509419560968) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205143286557491204) (lf 3473751) (lf 1153035866164822072) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 6641611572038928285712) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 8265096203806836424750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1153022669072302092) (lf 15906709733) (lf 15906709733))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 1153051260938453072) (lf 783705509597364358)) (node (lf 4362477615) (lf 819738700165857304) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 792718755695558664) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 130851950936086) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657349) (lf 86866519416862) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 963856087936237596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 882806692436803640) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693418338057388088) (lf 130855037943876) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1153022671488221232) (lf 1089541)) (node (lf 10478164998020038606868) (lf 109956397858883) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 8781532959386884407304) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 3195235) (lf 9076689904751377694788) (lf 110511187435657)) (node (lf 15637815461) (lf 1008885487811264528) (lf 15637815461) (lf 15637815461)) (node (lf 48933166948361) (lf 1008905279020564532) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 108861181181966) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 878307490654584856) (lf 9076897090125446414440) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 8265105198911463276568) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 738675560569667598) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9003074039953478221846) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 123155906297886) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1062963871671484496) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 134154378182736) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 9076689893756261417008) (lf 11074117765)) (node (lf 122606218043535) (lf 117653516173379) (lf 122606218043535) (lf 122606218043535)) (node (lf 614467) (lf 6715425586424339398702) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 9076734907762302648328) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3375485) (lf 8781713136357328388164) (lf 1155085)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 963870381587398710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860261) (lf 8707800029585975410702) (lf 860261) (lf 860261))) (node (node (lf 936845489248239752) (lf 13087506460) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 10469605404) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 11140792358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 639043) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 8264961087021922041886) (lf 417835) (lf 417835)) (node (lf 53332287332377) (lf 81372987424776) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 17181802604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9003074054247129382960) (lf 9597689991)) (node (lf 1315106070263537698) (lf 702640711807500304) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1026930679425286276) (lf 864786791201767470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 675616915825278988) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 9663963152) (lf 140750776631366) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 6641611576436974796824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458639373) (lf 8265096213702441074752) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 6789194534027151147028) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465171) (lf 963856087936163868) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 7822230220953321111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 2097307) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 17181311024) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 95668451000366) (lf 31337759301653) (lf 31337759301653)) (node (lf 532541) (lf 7896161313535881281566) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 135249057988616) (lf 1810635) (lf 1810635)) (node (lf 3326229) (lf 140748494929956) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 8781587019075087368230) (lf 1335429)) (node (lf 101165338624136) (lf 100060793167926) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 9076590792574226530312) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907719) (lf 3473755) (lf 1107986671322464312) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 810727102998806544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 819754093462863924) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1062926485121859596) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 878287699444989976) (lf 1071984262045827160) (lf 1187857)) (node (lf 12953460911) (lf 864774696439644184) (lf 12953460911) (lf 12953460911)) (node (lf 44535523155985) (lf 10403020812) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726417) (lf 6494001593950499291158) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108257235077) (lf 107212987547678) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 7896161312436369653788) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 107762542116932) (lf 47834326425623) (lf 47834326425623)) (node (lf 208914994659388) (lf 114362497499206) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 8560172052492199690288) (lf 4630585349)) (node (lf 846763051944411276) (lf 1008916280780783688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728441) (lf 117661166649416) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826975) (lf 7674737322161552801800) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3375473) (lf 8707800059272789360708) (lf 1138699)) (node (lf 15637881009) (lf 5829873772398985314328) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 7896161325630509187124) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 129751902421006) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 83568118751256) (lf 1153055660864077932) (lf 114908697059469)) (node (lf 64324987412501) (lf 7084261378811794538524) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027391120) (lf 936833944174329870) (lf 14027391120) (lf 14027391120)) (node (lf 1108019665060905138) (lf 107763145932836) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 783713201681711134) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 1062977065811017832) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 15838576728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8781587024572645507120) (lf 13221798021)) (node (lf 999903581552459918) (lf 963886874261880899) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 810743595673223214) (lf 1663171) (lf 1663171)) (node (lf 140752589652176) (lf 1071931485487562760) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42333143932933) (lf 3473789) (lf 936857580050448454) (lf 42333143932933)) (node (lf 1433647) (lf 7895918115857467949080) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 8265096208204882935862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108541542600) (lf 140747018534926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460773) (lf 123155772080156) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 13288824902) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706416484532) (lf 135251071254566) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7896071241543333707806) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 1153003977105915912) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 17181868148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 7305793459875714990136) (lf 11208351879)) (node (lf 12148056197) (lf 711647911062257680) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 900815588086579246) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 96766418878476) (lf 1990851) (lf 1990851))) (node (node (lf 43433863536651) (lf 783715955024183312) (lf 9003074066341757288518) (lf 43433863536651)) (node (lf 96218744414351) (lf 783709903146827800) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 8265105225299742343240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941738) (lf 1044916484390453268) (lf 1941738) (lf 1941738))) (node (node (lf 46732801155093) (lf 10603487262) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7822239228152575868956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 90170356072484) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913369) (lf 12348751928) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846103) (lf 963865983540813870) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559221) (lf 100067235512366) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 7231916401692590342182) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1044926379995103270) (lf 1335431)) (node (lf 221203) (lf 105558217089088) (lf 221203) (lf 221203)) (node (lf 1564831) (lf 116560447045686) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 7674674271766769500168) (lf 1826911) (lf 1826911))) (node (node (lf 13490004103) (lf 3375457) (lf 9003074058645175894072) (lf 13490004103)) (node (lf 12416589991) (lf 864770298393133072) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 864790089736650804) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 10201096216) (lf 1071986461069115480) (lf 26939175854089)) (node (lf 105564995960976) (lf 7822320290746845429784) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750412305) (lf 882790748511567884) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657385143260479568) (lf 9076590800270807924758) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136348821) (lf 963857187447791646) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 98966650126366) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1107993270875504708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248936159) (lf 130855172161606) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9076680886557006659632) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 13086867532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 14362001484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 8781541966586139164680) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80396297311661228071944203) (lf 3252619) (lf 1153035866970128452) (lf 80396297311661228071944203)) (node (lf 1044936280432230564) (lf 6715317487938654404632) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 110514274869385) (lf 864791189114060854) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 17181032462) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 954870333587488792) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 7822131141761518780444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 134151425392676) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 13422362659) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 7379508364282998194206) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401685) (lf 140753327317100) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 2097240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1044931877553242160) (lf 1543577607)) (node (lf 352291) (lf 5829855753602429288464) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 7084369475098456277038) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1153049057083326472) (lf 1892581) (lf 1892581))) (node (node (lf 702640716170477700) (lf 116561319460899) (lf 9002947965552190685254) (lf 702640716170477700)) (node (lf 26941189316623) (lf 100065759117336) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 8265042170506912530496) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 107212853313564) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7379481341585722294300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 15570526312) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 108863462883376) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 7822320294045380313118) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 107761266884616) (lf 761939) (lf 761939)) (node (lf 3408145) (lf 1153018272636338212) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 7674737348549831868472) (lf 13356032135)) (node (lf 30239724199943) (lf 100065222246416) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 95662746730542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 79169938022416) (lf 1098992666073038928) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 6715425574329711493144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 963886874261880908) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960495) (lf 1153055654958497812) (lf 7449960495) (lf 7449960495))) (node (node (lf 83418980840614172431630340) (lf 783715955963707422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 864776895462899740) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 891803996086911014) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986683961) (lf 134152767569976) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846089) (lf 864790088998453300) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 11677581358) (lf 1564735) (lf 1564735)) (node (lf 999920077649821850) (lf 7231871349203642138632) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522845) (lf 9076590809066900946982) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 7305739412282139934768) (lf 1597579)) (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 12885524544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 7674728314962298044424) (lf 6376054863) (lf 6376054863))) (node (node (lf 10268778629) (lf 3490145) (lf 8560181070686570725444) (lf 10268778629)) (node (lf 15637880999) (lf 900799095412162576) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852101) (lf 8265042163909842763828) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 810731500307120152) (lf 140753863868504) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 963853888912998424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 1071941932861472780) (lf 6510223437) (lf 6510223437)) (node (lf 1657384043480219696) (lf 9076734915458884042774) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7822230220957885309074) (lf 11677319203) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 10603823134) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1062958374113345606) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085758) (lf 13959364688) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 8560181059691454447664) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 123156241842252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620096901296) (lf 15033172046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585320401323098192) (lf 8560226073697495678984) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476787339) (lf 3449251) (lf 1098986069003272260) (lf 11476787339)) (node (lf 1044936280432214152) (lf 8264843990133075312664) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 900819986267308086) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 9002803819577788989454) (lf 16577781927) (lf 16577781927))) (node (node (lf 936828446616682632) (lf 711654507528044572) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 936833944576983060) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 101166210285606) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879251) (lf 1335372) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 7896017198347805163550) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 6051171642093026263048) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 135255500439656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 140749300236336) (lf 2617368583)) (node (lf 1400995) (lf 7822104113566684741648) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7822239238048180518958) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1153055654153191432) (lf 1876131) (lf 1876131))) (node (node (lf 85771370446980) (lf 878287698908119056) (lf 1062958370959065158) (lf 85771370446980)) (node (lf 61026049777679) (lf 10201186328) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 1008911876090331200) (lf 59928551710733) (lf 59928551710733)) (node (lf 893035) (lf 129752305074196) (lf 893035) (lf 893035))) (node (node (lf 14161436819) (lf 954852741669879836) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 16375513115) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 129754184122416) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551489900678) (lf 819750800632234030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855787295240175770) (lf 963857187447865374) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (node (lf 3522835) (lf 1153029267752779812) (lf 3522835) (lf 3522835)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 8560226100085774745656) (lf 40133852274697)) (node (lf 10847144912193109418018) (lf 9664315408) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575462789314) (lf 954858784151945262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 135249326424076) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 107212048023568) (lf 8781695128555888640080) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 810731501045317656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 1008923970718318670) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 108861718052886) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235091) (lf 819741998096760862) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 900805692616146972) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 936845489918836784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 114362363281476) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094462613) (lf 107214463926324) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 100067638165556) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 7231916385199915925512) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 882796792335859750) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 936839987864404006) (lf 1106053)) (node (lf 101165338640532) (lf 963869282075697204) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575583) (lf 116560312827956) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 8707655911099364409352) (lf 761933) (lf 761933))) (node (node (lf 9740205143287027277830) (lf 3359067) (lf 1044936275599753272) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 7379481334988652527632) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 7084369478396991160372) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 882782498684698636) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206245908618) (lf 1008913528579162128) (lf 1153052360450097232) (lf 783713206245908618)) (node (lf 3288719377) (lf 819738700300075032) (lf 3288719377) (lf 3288719377)) (node (lf 44535523156041) (lf 1062934733338279944) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 135249997512726) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516339658901) (lf 107212987531294) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 954848888547295260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1062950677531951160) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 134153572876356) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 872488965) (lf 3195187) (lf 7305793455477668479024) (lf 872488965)) (node (lf 10478164998020038606860) (lf 109964249645128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744825) (lf 13422395464) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 9002893888271801679880) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490069641) (lf 3309923) (lf 1153030369411907652) (lf 13490069641)) (node (lf 15637880997) (lf 954842291477528592) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 954862082686828596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 114358739402766) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389090457605734408) (lf 83567984533528) (lf 1153055660595642472) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 86871887822876) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 747682759824424974) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1153051257046138902) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 13087703092) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526455) (lf 6641611579735509680158) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 1098992668690514000) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248813248) (lf 135253889826896) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 936845485422542896) (lf 13221601413)) (node (lf 855771350710796430) (lf 117660831105102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 7084360467899201519662) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 1153035862943596552) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 15944059559947) (lf 3391869) (lf 9003074065242245660740) (lf 15944059559947)) (node (lf 15772016811) (lf 711652309108768792) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 1008906378532192310) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 860233) (lf 8781587005880947834894) (lf 860233) (lf 860233))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 10469621788) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 11812429872) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118207768879239) (lf 1597518) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 864777994974527518) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973385289) (lf 82472499068936) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 135255903092846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 1153051258790969392) (lf 10134560903)) (node (lf 1315106069256880132) (lf 702640711941718032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8707538819708075819020) (lf 1990891) (lf 1990891))) (node (node (lf 43433863553039) (lf 10939924496) (lf 8707908146763358076998) (lf 43433863553039)) (node (lf 97318524510351) (lf 6715398552731947221016) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906717924) (lf 792714904183635988) (lf 15906717924) (lf 15906717924))) (node (node (lf 15944596496389) (lf 963877533110681628) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 747687708499165220) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 107764488110136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346069) (lf 95662746656814) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 17180983304) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 8781713118765142343716) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 9002947947960004640806) (lf 1597573)) (node (lf 1269787) (lf 954863182198366262) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 109963377180726) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 1153018270757289992) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499207) (lf 3490139) (lf 140749837107256) (lf 110510650499207)) (node (lf 12416508069) (lf 7822230214356251344912) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 140746884317196) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 711652308504789016) (lf 1099005860212703320) (lf 9346855575561)) (node (lf 11879702673) (lf 864774696573861912) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 738675560435449868) (lf 5436465225) (lf 5436465225)) (node (lf 7315726385) (lf 6789194535126662774806) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136316053) (lf 954852741804097566) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 8265096193911231774748) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 1044942876092203076) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914457788476) (lf 13288276038) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 8707746005082144538672) (lf 1409392645)) (node (lf 990878240020267148) (lf 5235114019) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728433) (lf 123158724870216) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843297) (lf 891787498916200456) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3408241) (lf 8781587035567761784900) (lf 1006739467)) (node (lf 15637815433) (lf 85772107743256) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745161) (lf 8265096207105371308084) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 130851414065166) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 107212584894488) (lf 1153056760912593012) (lf 97316511015049)) (node (lf 31339638464533) (lf 7379409283991684235292) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097808) (lf 1062934733740933134) (lf 15034097808) (lf 15034097808)) (node (lf 2007157) (lf 114360215797796) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 783713201815928862) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 1071986464089030764) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 15972810840) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 9002947953457562779696) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 963886881576763476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 7822230230848925761582) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 140746615881736) (lf 843877) (lf 843877))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 8560226107782356140102) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 8264852997332330070040) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 82473304375316) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 900805692213452828) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460757) (lf 6641611578635998052380) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158341) (lf 13959913552) (lf 64327135158341) (lf 64327135158341)) (node (lf 1103514964915290292) (lf 17181229094) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488007) (lf 14228676692) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 6510288921) (lf 90169080578056) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 17181884534) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 7674728341350577111096) (lf 13355835527)) (node (lf 15369412773) (lf 8264852992934283558928) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 900815588220796974) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750407) (lf 810737552788455440) (lf 1044949469739286608) (lf 25840603750407)) (node (lf 131403384971431) (lf 783709903281045528) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 116553870327884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941732) (lf 1098959680724205588) (lf 1941732) (lf 1941732))) (node (node (lf 29139004465157) (lf 10940039198) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 7896026204447548293148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 127555697705016) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 105564793733166) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1153011673687425032) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 7305703377987562766374) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1062940778773020710) (lf 1597575)) (node (lf 221195) (lf 107215269232704) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8560117987306438590472) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432581) (lf 3408225) (lf 9076897063737167347768) (lf 84122371432581)) (node (lf 11879637129) (lf 864770298527350800) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 82472901722126) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 13087473688) (lf 1099008059235991640) (lf 44531361898505)) (node (lf 3691421747) (lf 83568118824984) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 936833944040112140) (lf 5436465169) (lf 5436465169)) (node (lf 1657385143260479536) (lf 7674674279463350894614) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117110136283269) (lf 963877533244899358) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 103367511405016791359471638) (lf 936857584546742342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248936127) (lf 134153707094086) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 1153029268558086192) (lf 4630683653)) (node (lf 1302559) (lf 116553870311491) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 15033172044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 9002902895471056437256) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3277175) (lf 1044942872669519940) (lf 9597722763)) (node (lf 1044931881714614408) (lf 7379400274593406222360) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 864791189248278582) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 7231916388498450808846) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 963853888912908312) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 828747553519894548) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 135250937036836) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 13423108168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 810734799445983262) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 76974940848136) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1062946276331159600) (lf 2617319431)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8781713103371979554824) (lf 1925349) (lf 1925349))) (node (node (lf 702640716170477700) (lf 684626310546522128) (lf 9076734941847163109446) (lf 702640716170477700)) (node (lf 61026184060967) (lf 105563317338136) (lf 61026184060967) (lf 61026184060967)) (node (lf 128656485138570) (lf 105558351380544) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 89620667285532) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 783712102170083356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 15838576667) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896951) (lf 114361021104176) (lf 7986896951) (lf 7986896951))) (node (node (lf 7895918115861830975622) (lf 15033172035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 8265042151815214858270) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 108860778528776) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 8707691955289546227748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 891813887195267128) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 105562780467216) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 954858784151928878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 9395961868) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 107212048007184) (lf 1107999865461997648) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 7084360455804573614104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1008922871206674508) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 91269531746326) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371454885892) (lf 810737553727979550) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 864776895597117468) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 1062940781927301158) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852597337) (lf 135252279214136) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330573028832560988180) (lf 98961147199523) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 7674674288259443916838) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3506479) (lf 7674674293757002055728) (lf 1335443)) (node (lf 1269899) (lf 963875879145463872) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 12885540928) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054815) (lf 882780299661443080) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370117) (lf 3514795) (lf 8707755023276515573828) (lf 110511187370117)) (node (lf 15637733513) (lf 7822320286348798918672) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874309) (lf 98961281613876) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 96766553096206) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 819738698689306648) (lf 140753998102616) (lf 44533509398541)) (node (lf 12282405043) (lf 1008889885857792024) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1098963530625744908) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 1062931982679998486) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 11678277678) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 10603839518) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 1098987171132375110) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998954686) (lf 127557308317776) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8707755012281399296048) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 123158389325900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 8707800026287440527368) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624270987) (lf 3539321) (lf 140750642413636) (lf 13624270987)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7674674275065304383502) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 878288799225069596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573461) (lf 100066027552796) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 85222083985428) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 107763280150566) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 622659) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 6493893499862860808200) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 17181769832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 8707908134668730171440) (lf 4764852231)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 7896026214343152943150) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 85771571798148) (lf 734173610343907344) (lf 1071965570348023878) (lf 85771571798148)) (node (lf 91277957943850287122169894) (lf 116558433779736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 954868679756595264) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 134150351650836) (lf 7315742797) (lf 7315742797))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 16375832692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 130853695766576) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551422750854) (lf 864786796906020910) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 954849988058923038) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 129751499767816) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178773) (lf 891802892078989348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 8707800052675719594040) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 116557896908816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963880284776317062) (lf 963865983540903982) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 7305703363693911605260) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 954842291477438480) (lf 9076843033735778336848) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 7896017195049270280216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 8265105231896812109908) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 114359276273686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 864780749256523806) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7822320292945868685340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 96767425839152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1693418338862825560) (lf 13154058308) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715094462601) (lf 98961281540148) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 7305703361494888349704) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8560172046994641551398) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p33708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ca133c2510062099a125c21b080e450c125927382a6067a938c0b70201499e05b80d8a09b412c82687012091464e10d91930be906060c09266a4df096c936c6bd051949ae3d2864aa4d311243068468a3b71b8c882464da3b6092a325c64d0bc2192a41ec3c7109a20f241ac8bd1069499e30884228467086411952658c4e1912931c21f0432035a930c0b70205493e02c924ea467450c919525f86ce0a0292ec2cd0dfd446e00a8670a12f1aac23ac44308e9423684b87790eee423284bd0970efa446a92dc44300c611da92cc31f07b9421e3b7876d210d495e1409255a2b21f0a547c73b0e722a3a929c083100b2014928c8c30f89209645a8824a49f110c23a924d8106215e42b88c10f85492e0098019020549262ad9247919621e645e8878a48b19c439385f4a48718bc3d352418d1a1b9a135c251238209aa91fc3f9083548f61fc841c9177232c3c187bb8f7622ea91dc5fd0f11115e2208456a473230442b523784a2099a3c5c3e90f1548d635686cca4670ecc0cc5231888219d424f8456a45f0cbc33b803504d148b60a9819aa457105490c522989a217ec2755227838618ac12740df8c5a10543d040db81b6002406f5167881a459a90ed21d0c6d489631487650f3d488e10983ff034e08f2910c213080203c411f515d87f2457290fc639243b107c90dc89d113e212290cc21b049510f6312843ca297181c371914a887b1e9420487a0849b165444187fa8347179c2f0824c833b067400581a2887710f41e4843aa42b012c23147af8f8a1eb600287af0f59484636a84d6a41b02ec06c448580e612123f4c8bd0fd1121622585a50d761212755c4130f451f8e34484608213015402b805900a6014408d81091d4a3bf47aa8f4105d20a647c887e30d7a3e643b982951ed11f8e14c8f9104b60a541468f6906fa1dcc7cc47b78cee099a084c11b021a015402b805300a2112c3db8d451d2e3bdc77c82e90d7e042424291d10c56103412547b78236047402b805300a21edc7ab8ea71e860ba414c91d1052a3e7c1be92151ed51ede08d810d00ae014c028920d24220a543f187b70532486475547e3852a0ba43f192199d521df4750520d88963cec35f920c8fc70ba414c8eaa8f6f474435f844b0212074c242456d8f6e1f8a2b3c5670ada17d290bc31f070143fe025819ea0fb43fc83d907d0ee2420a87fd21521de1dd487f52158efa1dcc87b521382a6076a908cf4500a247fc7a3844b2426121435d9210a42701448ff8f470b4a48463b88f4ca41f12c48fc520da3fe12147ad85a51eb21dc47b1520b889209640268022a41314f42fa5207896647f2698cd310be9481634b804d08c9214e4498852a407230c40252018e4a1da28ffc4b723fb1ac48fc480d82aa0f723dcc7b910191f963dc87e48187087c06151fb817e040a23fc44b08fd47e62258480a3ef1afc17b51eb889647aa3e0c8010c721f0445051f58c36188461e51e18032077a3fbd1e10fed47ce17683dca3e31ef43fe51efa39a23128f6c28d0d721af43d151eb8d7e12028f4c25b0519479e0ac81d4a3cb054c0ea51e38c3217fc27e863910d721ac8f0c8d31129477e0c98181004547760be818d004508c63088230a3b705641ee51d98d76475e2258484a3ab471c31c51d388961afc24251d184b61afc14651cf87de10e23e8c8b50fa14736469886a8fc322ac3f051cb8e4a1d228e4c8c310a121fe469887e90e31fb444b47bd8f7a21c28e3c8c7112d471643f88d31189220e3dd8882a3870c3421a51c190a6224c40551bf8436087c08151bd86120c1454351bb8e760fa43c651b98da21ba28d3c30d234d46de41688bd119546d67db87051f7146ce35786cca3631a1c3a586610d9946be8d787770ef23db28d7cf6f0ef63eaa8d6cf751f621df47dd51ab8fe6233a458c7bd116146a6463919d87ce46728d3c3b3086545061d79140a34b097412f83dc901f203c460884ea3471dbc3b68f6ca3431db43b58faaa33f01ac081518187ee46028cec60b0e761e328cdc3f722dd46668bc841ca32f1ef43eb81229033210c3f6c8c90fd91f668bc841a8f7f212409187bf0fb11eae3d588190585465607f824ca327056c1255191889a113c2fa518f8b6a14d42af518d8a6a16528c5c309083d462620e9187a2f21e3a8c2c0e52291460e1fd873b230310748bc878ca2ff08443058224a2fb0c2453c517b87361cec20d878b22f3231c421517787e245d60c38422a2e708cc11783f1033d45c61fc83f718ad45be18b836ea2db0eac105516b8c161e328b4c18f0419459e10d81c1049545967b682ad1f55458e18c836ea2c31ab48afc6870d9945761f2841e88cf1a4c233515b90064566460880ea2af0f948a44107820e0044084484b8f82212a410c7c11041228e3d588a30ca545561d5809122a7071410548ad85c622b440ec8d3103945460a98022a29f086c126514d8a7a15e28a5c7190f1e22bc463c8c9118d4526109830907f6107c11f91479082451646987f68fff227c3ff5143875a45061f684328fe71efc3f9513f82461fb446487d4a27b144c89dc6190c7108c610c8189046144e6333865f0436092c0e181c10ed1108e10c82308843108c1db8420a26f08442ff83e3044944d6109861b07f608f2899c0a9041918f618286f90e3518ee31e85d30c7544c61c983f70841) (ReplayFast.packedGroup 6 0x4d6e17986b923d14c460a9931124f1151e2a3872902bd4d662018434a6af18dc3ee8896a6ab472422b5353858e19c29a8c57308d14d3e32f86e6a69b1b5c9a5c0b905954d262038438a68f1ab4965523189be48c29a2c40f07b94d0e3f69136a6830f34119533f86ea076a99ec8270fd54cee35b91d6a67318342bb48c980ba232299bc415266b18b48a7533386be076a8cac03323294cc633f8458a65f06ac23b532d80824a7a995c3ef08454ca6190815ea64f4adc23b53258c5a0922991c5eb0c894bf6313824888cf15cc23352e580d211fa970c7b510294ac62708456a53f1a24232528990821072914c0bb242147b634e8474a35f017497e51ad8d3e09fa8cdd2b1258546562709230a2e722d484b50878d1e1192469c0d10045232698f86ab05aa22d2461c627229d23063d2843a917b183c1f88232916f183c11748b590ba205c13f48b38fc20012455c6b1090522a602b929e914f0864944489f843245ca44ec06325c1224e36892409123096c8f6488fa35e46b2446c057257d194603086509117018c97248898ed6421a3dbc2510f6d221e2849228844b08441124239842608e211fc213047d0996128826484c70944131426984a209a2113c211044d088e108822288b7110422d487b871a466a120c213048108f6109823c8477084c11d427b84a609ea23bc44308ed09fe129827e84fb094c13e484d88224652239c44308e5054642681509003213440047f5909a1fd23edc84d0fb5206e44f881a90eb227c44e4867913e21ea41fc89f10cd1f2641f87c88f6b224c3da485b9126216a05ac8b30169219645988648faf22cc3eb482d917a20b23eec8c90fb90f1e46483c690c72324431482791a6209a418c8d310611ece45587b290bf22ac45b44d3916a134a3e5c8c30f951f3e46187ce8f5323043d446539152194a41dc8a70ca5177e44885de9057222c2ef4829911a177a413c8870bbd206e44785de8fbb22242ef453b90ea14ea269c85f09a50f1e41d83c6863b20ac18e47cb904e0c723d9c82906390b0e40d82c282a31f740a840b58f9602d2002c7b300091ec63d880048f531ea400247b58f6a0012956c68d25594c8633386e8a63f1aac03184f708e94b7e10c92dea63b1adc23e531b8c1e4992961c06325850e1e2258386a5a71264969529d88964a72146c25b05194a1e12c9286a63319f4133509780c6425a913c21b244d48462269210a44318849105215889248523f1c4490fc5057e10e815e8597097416544d7889a135a116c219045908be10c822e846b086411a427184b209c2231c44908c511a622484688907112c241432984be0ca22a4c44f0a91092610d8248849f086c12742478436091a8b5c3eb22d51196224846488c3112423052f38d764bca912c40f2449474603a91d0a40b1124902531787ae0f4c1c053158a7a169a989c1b900454c460798022867f0cfc1ee52b582a64ad2987c161040d4c3625a91f8a3a7128c8e9530b80d24c2635b91f8a60f1a3c96c53058656067a40bc83f102d4aa6004810490ef232443b51d3888219d4954456f80ea474a2b4c56f0ad14c0e12982dd04fd116622084588503094c1405301821e020a936c07104b60df493652ff805207c404252af84a64aba97ec69f257d4bee05d85f4a5f301bc8eb52f78da617d297ac8510109168e92a807e8b3b168c2ce52f3889601cc2d28482a5e31ac4240c44b00d21202977c01902154bb624386cca5d71894324483991a620e41e352cf8d624b3a95fc253257d4b862c492e0a5d31a148dc52e78cce1bfa970c4430d564b84972c36525854b8e20491428aff112c35884bb090115ee2bd85e30afd4b869588476a5bf184411752dd8cae1bfa96dc5ef0bd6169a328c6510c9e0d9414052d98892011c23252d786820cec1ee408784a6021a96ac2cd02094ac6958885aa59f1a24967459d8b3a17d2969c0590d4d229646188a50ca54b4605b812b0209497e00c80dc8113094c02b80878d52497a000c08700020222967c4b30d994b36220802d08b14b2e36886fea42707f490952518fda1fe2428d25110a14b2611481a0a58f00b42d745718ae21d22962c2530d520dac14052c384a61aac14052c1882a18b43cf525784a607a41b29257010d4afe16a827ea57b0b3408546a788861a9c2c38476a577105495cc62d24314ade8e48858a56b0d240cf52b38ed21ad421e52b191262052957c2d704fd4ab637486670e9116be220867f0aa611622d6c5ad0bd216ba8f5c07523d54aae29e85aaa553155422c44678892119a3e3c8930f8d0e1e35d806909050e161c283d1070d4a9e01d812924cd48be128922ea54b1d2419186eea54710248a052a18016001c0ea529f84a609fc92a808488fb112c23e529d80de12021aec26d032e0d661ae83cb06b14a6e30692998c46191294bc1c30c5616aa94ac1890c2215e2949c4bd25231a24366528f87ca2ffa76ac5e1081e1e7a0eec1dd1daa07c47b641dd83de07d476d41d983ba004c0ec528d9f9a3ce41998ee2a5170fec30d921c8ea7054c0cc474d8c1a1912377c7530cb21d32376c6ef0cae1bb2944c22f02a645ca943c69704e115a62b485f4a50b1c943a552838e4a1a4c3a55281a4d249f2146c40d08220a3293fc60f24fb1894322527b88160dfa93cc15303ad49de43188c910d949d628b85270a42)) (q (ReplayFast.packedGroup 6 0x9fc3898d2f059a36940988100868f11246c8844b1b3a12343608d7700c600cc68382bb02360d141a380831a8236c43e291c92661361e10e821f04b6008ca888d1b2a2635bc14782931b0e36b43b98db50f2236caa89c4491b2200cc10c89c1128a032ca87d5131b5a11246c886830066112c6ce829f1a0e123ca87551391d6112c6ce84491b2212343db89b91016029c3e38d0700b2020aa88c6e31381543e02c93ceaa171124a8589c109ce35ac149950d8e1e363aa85cd0f05261c3c68c5509843a087c4d0899f0045541e0c783b104115416347868d0ae946262fe9188aa070fdc1b6841d2a0320d442254ff84ba096c17a54fd8c2202fc2fa54fb8bfe5072a7cc1cd03a2008aa7bc53d0aed0bf61a882fca9eb17eca4554f3881a18ac0e99218a9e3198432a874ea9df133426386b123ad53b620681c1048d53ae31581c3049153a627e94e78f7a2212a72c62b03864862a71c40d039e091aa70c0e50a2a08fca6fc7f70c751f6e3ed88a0a9bb17bc2f585aaa9b708fca6cc7f70c6d535e36984d6a9ab0c3c0a154d38a6a16dc2af54d1830e0d62a1fc3cd07920a14a1f42fd8d2a09c217cc2fd07a60be2a67c18925bd529e1f894a6a99b14d441354cb85060e12a35d46b0f1d52ae3b294aaa99306242bb5317a62e0bda2a6c54d104d531e0e3820aa98b1a2c13854c388261e82a60d3f7290552fe4639410a97b183c8bb54bb85f60a5417f54b988121e94a5654b78bfa46eaa5ad35b028552ce1f791a7880a469aa58c60f295f1e94a5454ad87da0ebc21b547fa8fe232aa55c1c9070552a63128646a94f061c116482185c62084280543382c250caa47c405291d5296303878ea9471c9c2a454a18e520552a4fc3ed086d527645d916aa9371bc421e52eb8f4a4baaa4bc0c5292d207e17187ff103d46de8db8336a93318349ff549782c208b2a4ac28305ed524e1e683c907960a0c17b8791070152462fc85c30c65523e1889140a91b170c2af548b89a213b2a44c0a3290f0ec410654858146080aa41c5b50e721e0aa40c5350b6a1652a3fc8790abd0a2e145927aa8fb1ed441d547b8dc61e3aa3cc8d1282151de39d9452a8eb0e9c2195473862e0e44a1c54718a3a18caa37c31f06ad51b6051820ca8d7206c46754698eb221eaa33c7d90f19519618b94638e8650e2a30c6030f064fdc3c6545f8dc61344a2ec78f28b720fc274545989a213a2a2bc6e309d151560d28204a8a70c5ca1cc3e9287151461ff861f036a1d64120836f289f20d43fd544d8d261192a25c60f08453af60838ebca893142c31e54478e76181c3c6544587ca1b8c8bd5443825a49f2a20c54102bd50fe07c82f490fb1fd443e543d909622faa1dc62101e20902a1cc339105a232c3c65437830e0d5aa1ac53d0b5150ce3978356a863134428053218cb24c82a17c521229550b639c873b193550ae46788750c6550a630191baa84f1ce43c45425a3e21402a11c62722cd4ff620893fca84316e431d541f8d7611f2a0ec1690449506e34286e70cbe1b32a0cd1b70671505e46391baa82b180c39c878ca827176c27654118e7245aa973d2b30d6a4b9aa07c195084550362048436a81721e42ad54098b7a438aa03c40505f550162368598a807183c995540183560dba9ffc6230c8d1fc63f884eaa7fb03ec46153fb8c1a191a9fcc3b3062610ea410c82110e54fde3dd88ca8fe321943f853f58d76120241fc83f119d4fce46587bb0f0d4fc626b85f4a7df233443284eca7db012c84353eb8d1a4c843a553e985060bd29f3c7bd09f94f963078232a7c701cc23f53e188060ea421b53df80ae1264355808510ae11da9eec68304cd4f6e0fd9278a7b3014c08a807ea7af07bc9bd8805000108ae02181a1043208ac2fa53d58d1648d28a8c06b22a14f4e0908000a7a31aac13f53cf84ce046c92953cd8f8e00020aac15506514d6e036935aa5df01ac97781dea79700ac08d9253274d4f26042810900014d569aa87c4a763145c29093b0a78f18943cf53c580de4c228e9c02925fe21448e953c3808a0512998c55926614f063de8828a77f010c96481a1234a234a9dec02b27771f1490187b6a4bb497413f53b98cc24b9a9dbc4f7249d4ed601484a526dd4ece1978262a763115c95b9096a75f201413453058d064c129d6c62b229d4b2602192c8a75722042c853a9808e118a9d3c67704cd4e9634b804d08d14e8e2019140a7431b5c165539f805a02129cec42b07b94c06013805326014e6e0a98345033d4e6617492d0a72f1a0c91b53958d1212f496c44678096119a9c2c68927094abe35292aea72701d4903538f86624e3a8fec07323f94e463418456a70f1ac49c3538f8d0209a2958c68325614e363518027023a13d4927538b863e0e0a9c4c08324aa09fa9c3c4b725394e162598464a7071ea49c0c7cd019d4dfe2019142a6fb019409480b725a94dee01b9379865e09a29bbc06106ca0a029bac5e10b554dce0de815e8bd317a4322537180721a0c9b7832f04d54dbe2aa8458a6db128c9b548b5916a11da9b5c683246e470422c5369807209a29b3c35f05014d969018268a6c701a42bf536185d64b42982c03908b209a42a59304a6bf1f149019236a6bb015c97f44278f4e109c3d15333a2b24b549618019266545ce355806305ae13d48b952d58d56018c8ac92d504fd) (ReplayFast.packedGroup 6 0x34f616a81e906ca4f6492a827a9a77456c91b4d398d0600e492992369a6f0bac0834d3580ae020a698c007021534be30583eb0f1d34b69108d2ba28e1072693c495271922ce45981749a4b1adc965489d89322272690c1eb0b124f7a68fc0031a8e3434088811b1a4601946814d1980721a0c68c93dc9a37347c68d848d0946366268fcd891b1e125c6c64d1b9a36366a68ec68f008212fc2324d1b891636a268cd1c108ad11d604c84749a2b196c33486ea9a27013c9d94d118d56493a687c3b10565168e02b85a3255d342e35787a29a0f29c41828a769a031a8c92742fd80920bf24dcc059249a4b4a402c3db07aa087c10d810b23ee4a723e8c7c500fd1f3e085813a8be71a448dc45f180b249342be40038dda000a2bec05908ed0f66224844b09910d1e2a98a3884cf0164107c1f50109013e402807e807f013c98c40039a8e356410785e70be217cc001803f04ce010401e857707b2026c1a3857d1b1626e408f8a7a8afb130ca86434789ce30cc53d87cf0222047c69083471a790f662f885e7008200f42bb803f0afa139c61987cf1a7e0f649848d3a8f9f15546a9457d8082352a2acc0af0222033a1ecc48b184d099e0018d02810f456c98c403f879e0f646808041007e00f43878d19010e099c4dc809d05622b6c6898353073a300a133c6ad0986457a043cd0b1a1e34541e785e707b217c468f835b0afa1562001cd0d00061c3c6aa404f90161f1c9e44003823617cc1078025079e08641ec804f04c2094433e82671006202c3e380871a0e000c2218059279e01fc24784951b16369c025835b1a7a0ccc59e8c030192058c3d44003810e19f4133880b0f8e201c3e8880304a2046c03c80251a36121c001807f0f9e04fc9e28d108f9f009410c8a7b14be23a427189b90192012c3d481631a79000e0018053019e138c3e74d1b8cfa099c40587c7100e1f4408d93cf2602000c06784e3137234b46cb84b32789341e027867d04ce202c3e385f3041e009410f821b23fe346c9e7930100b2015c6958d071ae9346e04386ad1a22123c24c92931b19345e39c845a9a23367c13083cf0bce0f642f88d99094a3624025835b1a7615e41998557180d021e33e8267100e1f4408d8025010e033c00193cf090e4582043c67d004a138c043804b1a22121c25e84b3279e01646cb4d1189c619f4133880b0f8e1d3c69e8da103e24f249ec84990f9f34b49e28d968e9f1ab4949408789ce1a1c33e86ad13721b3424384b7279e01646c4404f8be6046c1078025043a179c2f8821f0f9e013c90580490d1609b41538d111a2e139c6c28d731a7207bc02b807f0f8645640438d950e4a15dc3a74d178d5a300c8af84871a2e34d469c8d3700ae19ec1ce935500fd345e10c8b450bce17c40b98577186534462f382190be215f43718c03168a30cc3a181731a85013e0128d6700ae345c6b88d110d5a01e468d92930e761ce40278c03032e30ca68bc11b0d0e344468b8d1b8e223cba68bc6ad25261b346b584870cf6115c42880829a231ab427384e31ad64a4c79747cf8be60a4c3e7821f0436341e179810a8f9f345c08d8079041e00946928d11015e341c3e287cf019e139c6b584bd1a35341e0128d0727b1346e03c813b0a59345e149829d1ad1344609f8f2f09c629ea2acc5590666301a411d2031045342630d94da9a0f07d46b645f38e0a356a107cd5907b6087c10e8d0704b2008c6a78261041e0f54a8582f70be5341e10783db043a0f5410f8d111a2e341c17b825b0046342468d87051a39346e2738d269a1308644a28d1b1ade032c066950e9a0f087410f821b2a1234242f98daf1ade0b5c16c80311aee34bc12d810100460434a8745f3aa12087c10d810b043a087c2f9825b004611246834d2788921c146c94d09aa12087c10d8d1d05b2042c68445f38be60b6416a8d788be717cc2f685e70be2349c16b8d309a23360c6bd8d10841f083c6c18d111a9e35ee10e821f1a2e138c2738d7d1af61124011825b0cba36942324d4f9a22360c10e821f04b2482c0118d7b09ce2702107c20f0dc6345a6a0c3e31a530fec20e4d17843a087c4de89c1004526e64dc84e309be34524dccd1709ce362a23ac21d043e0d1c23a8d410046271c4e08d29137135064e189bd136e34a62838d4e9a0f086c4e389c112e603c469484e71a1111d610e8219043e341c01189c713822514053847511d5341e10c89c3128226f405388e708eb14340658d16868f04c48df420f9b0e087410f8d1b1aee083c01182590cba19946b784751b22341c6ce89c31a820d1c4089203274e1b346d64d419a3635044de4da5897a12fc15b4d418432250412c80cb11ce029c15b84bd0a163692683d1f9096b12d425982b688eb35dc12c8d6f1a3608644a0866527ba200c4de915909c2032c6d288e7068e36748fc91ff014e0ada1a3c21f04361aac0318346841f361c6bb8d1b0de2087c10d8449089636446ce80330d56018c1078d6f0d0648dc23a8802841f35dc2258d9d00c61aac2248d910066196c10f821b04e2083c6d682a91a0e046c24780830f8611d68ac8347a57e09fc95e8d2e841f35dc2258d9d00c61aac2248d9100660f6c10783d5091a19d41a38d4110a6216c22c8457232a11d423b860109b614d430e87dd10da140407082d505ea26826a0c0630d56087c10d8815235e))) (q (q (ReplayFast.packedGroup 6 0x529a938d271000e499aaafd14f016e545aaaec62d22cd556e8a780bd2a2d55663a48356aaaf05fc0c88022aaab18849115553a28e08e2aa8c0cb10ca52aa585c39f072a2c2aaa6c3d705ed550640c841eaa7b0fec1cf8d2b223554de8ed841ea8672e94a198c3ca3b7451c11f434d869a476aa8ac7a72a294b761fc83fb176148bea7c9218a3b71e9c18495149acb22440369334978b195496e4763835607da1a6c6e123b654f43d3834d0d961d8c32a84130f3a530c31486590ed20c7c06f84870d2a1a4c14191c105724bc47bc8ee31e723e2c9b88fb4869b1e9ca6186290c2a037c4cd84130f3a0c241f28487069a1abc6b295330ed2107c3928841228a550415282992a9a0bfc070823f1ef20e545e24d6588261e7435794c30c52037c166831f0ebe0a0c8e083db05ee0bfc7e48f4f054a0abc03586a51e72379c081802b003222a40f081d6869b1e9c1a687639ef23f343bc8fbe869b530c314861501be266c209879d06120f941a687632a66107c42091451832310ca9b8ba4869b104c3ce8725298618a46b282cd0ed20f6c1af831f07ba0d341a78fc91ef23efc79c8ee30d3648bc14188031e9e4d4e8ac827c87b70f5c1e683db26a5553e59281b5159d55361eb83cd06a9552e07e8022aa9305ec0115547a432464c0ed55459616333c0d48bc4aa8740941cf8ae2aa8340941ca8c18aa7f0c8c39649d993aa2764338553d8de20c241f292752a77452c61b499b933654ec3108a4aaa770f945259185133554e619080228dc31b848ed481fa442100440f54e18ec65382a9ac3f104320c7ca9a5537836a08f2a9ac4130ec61d7c9a9552b884654ac1195353a34a4d4c1ee553387f60fdc5e2553186062feaa97c8432a5b231c6d6543387f650caa95c04301b154a611984230086499aa93c7ed1b4e2d32a92c0e51d4d548e08e8e6caa430c8c1ee551f8cb219543b4551d80e22242a8dc6212a3334ac9115517a432453c0358104a83b451c20c4cfb808e11a2671c01903b51b8637087a719c6145c666c52f1f512f9e032932496e31b8c7e246e187160f9437086db0f4e0c2421088411086211c8a288c711621e3c2e9860b0c060e8c1d88be725922af45b88b8b2446145ca0e8b3897cf2c8c6668cfb2446145c5f3941da83a1c62370c7a706121b84a8ac3151ec91b8618482cd1eca0aac14a82ad05423d3c7e28de71e723efc6ce86e122b60992a89c0bd0595543e072950d8c4208faa85d2c11a9e037aa84c52f24ea3ea2a7ec62d082a1e8a11ac195046953d637e8670a3b71bb48ed54e986064572a70c75f0ce1482e308920aa3b71e9c6558517194a14bc8ed54ab8a1a522aa52d16b02c21cbc2bd548d8c3e08faa1fc3fb047d50de07181a7047150ce072823ea83b1bc406f54139096107aa07c40d07b94b261f892c8a7d306d49edc61f04794f5e37194a4a7a309bc15e53b187e2108a6a1c52527610dce24683729a7b015c69e48059a8620129e4c21929f946261f29188a7671864a70420f80ae083a133c49904cd00fe018803e937312644dc53998bf252328e9c4a323a54db601c936ca4af015c92b4db58c2e36d26c7c6811b1d4e5e20794aaa72314f4a64538d8a1253d29bdc3f1286d4dbe1f3941ca6d7009c9e4535d895e4d729aac03527654ac601892b0a67f00e49b54037806e4dba95fc159267d14ee02380d8842b017495f4151842a054218ec4470a75085e12b831c816b085c05a47b384ae1eca3e5c2570f950b0e12a82c28f5709543d544d3888a134a6d4c3eb1b514d460369398a66304cc69b532d80724e42993c06327a14c16187943ea58f129496352ff806e4cc2978c06727b54b26308940ea57b101c461517b87ca45ea846d08d0ed61dcc3b8908a909b086c426528787de08c26d2c6911b4936663498d98a4f713049965263809a4a1a92fc40729c949762fd851d0c71494e3138646a49b17fc1f385cf0c6e21c4a7d520b884608cc05b91dea3ef0fac30587ed118e0894a19916aa3ab180c0b583eb04494706141927a9b4f18246d351bf863e07041d28daf264a0bcc8d6c7a701bd465630b85ff0c6d46361cf8420849b093411e516187e208c2459c0af005e22ca88dc61f035208f26dac5b1231936ce20593e89b63134430085de9b5f0704206837e9b5b0f94a0a4da98c16089a3e9c1230fa61f548a28863282608fa6d3c0cb044d3696022827086e700b433a869d06e602143e287c3239248e422c85b50af90dce34e802d0cea172c2e0932708b10dc61b983bf06e10a3614692189b43187429a94e90b25367e021822924be4b226cec0572359366e8e492032609366602593509b2f13049784d9580721a0c22c4d9380ce054c0fd81da9b2317442e785c119d935ce10e821f1ae5350e0378d429b1f0ccc1344d8d800e47e26c5c06b03bd3626035810a88eb019423a4d879a96354c2458d4c84d71a0c01c826a9b0b029c47e426ba6620ccc1354d838d56018c8ac925c9afb00e49cb4d7b802e446a680c4f51a0134e60908d389af31a0c9eb4d778d064dea6bac02b22b61eda6b9c259008a008a6b3c053022a359a6b8c219043e35be00380dc9adb04540414d6b8dda35626b4d263000e46fa6b3d3bd01052236355888c9ab747543c74d558eca0e2223ac12908e9353e35a86fe9a8f214497f4d43826646fa69fc4870105) (ReplayFast.packedGroup 6 0x195c3a547638b821d8ab11c765255557ee1f595faac171cac2a28328997732ecb058c9899770e6c1c88cba864f0c9c1c05621862e0cdaa81c317071a540aa1cc7430c0605b4a1c5475880651d2ac5c3e32b152e3e0b68b8eac3f0fa49eb561dabfe46aca14561b873220649b7561984b2096c15a561789a2143428056158076035aa80c60b2a01584eacb8f64a5c3110c97047bf8f7e1082b08c4990d5622a2b07c4870a61565e06f82eb266d52ae30494aa8e7b103cacb473388060e9c21a46538e661cf4329560d82e61cfc19c560b872a323aae5c40d2b950bbe1418db305f20f5c17752e180c64b849935609ac1236caaa6c23b034a532c8e087912a9958261eb91c08fa71f4c3f756078d5209fab02d1a91086580e1cd841cac030c948e055a585d60c52aa8c3dd27430bc49d04d4f81be4b041e0d1391a9d0b96aa888cc85c30b941e082e0aa0356948ce487b90f6540420c55ff87ce18140b98224a8c7182c0b99462abfb0fdc20e55fbab7646ac9eb53e987fe4fa2afcc6550e9557de0dc8328abeb0564194544f836a187c1b7944f047957ae343874aab4b233c3f9936eab47182ca1c5577897216a2a9ac44f089215d2a93c1171ba153d637d94f4a35b0d34ad180d897c70ec4abb4b0b800e066a370c03d05650d36008800701b10afe136953483470afc0d193370dc257ac8d682eb2b35068e0d183a30dc20afc0d1840b063e0cac086828323820e043b284850f4e3e6c5858bcf069a2f8a585d5eb2a4e3092370c2bf03460c349bf41a383462c2c195810d0dc12c2e1d681a3983257d40d187a71ef22c2cad241a3abea068c61255f5857e104c1f6830d086557ce3768fc4abe31ce49f955ef88f2132aaf6c68b0d0e0d62af5c309184957a60d581a717d1579e333865f0ed10bbe3c882eeabcb097412d82f6abc718a43d154ff820653fa177c2ef070157860e781cb004555de18f9576ab130ffca875543808601141ac54378086562215fc2bf286e0434aa19514abbf1ddc6f155dd800e0412aa1c3ad057d51f63169516a74302f49d05437875a54c267fc5cb19fd50063ac9400a81b0fc44cdc1912b110afea0682bf0f4d207e3fd87d38fd207da15fd47d259210245fd830707e208646208739057e2e9499b87d315c6172c40f831f07ba02f41658fb10cce195c3a4481f98822b8c2e58c19072e3db23e9d47d17f60c1c20482bf13362e9215fd2c918820fc410c80e308021f4c57182bf103e30f215fc401057e0eec1ee9415063e231460c9145286d1f4e9648c41294e30dc06286e30fa528f651e8a3f004554ee4629414a81b5034a98953b0346043418a9542abb70d4c34a8356aa775034612540f863e503aa98d5312a7631aaa06d47d07e25032aecc5c908a6156c2ee84e8ab0f00f40cd553b86063092a3ed53b169909de0c5958684eb09dc13a947cabaf01ac0ea553baa762feaaeac61d239a21fc28085dd0b29574e8bc841eaba345e48b54383863e0e0a996c4df2659573e3b494fcab9b101c8a7553b860e0fac61e85170df254eaa3cc16b28f1572e31581d3049d207e37c881e8f5f1ebc04255c9880e4502ae3c62d2321342e3568d0aab8b0c24210481990321072ae1c7590a6a093630f824caa4b14bca9255bf8c0a56faae0c60507c656fe0b582248517071414554d382d6534aadec407086d56ee1f58da6a2ff0fac8bf55b9863e0dfa5f3c06717cd56de29084ecaaf30fac3059578ab6b4864035914e9e773cec74f82dd1ebd56ce16b8fc6ab63491c3c455af8e920d52a3cc3eb22fe1fd4a3c55ad8a9217d2ad5cfad1f5e1c047d5433d867a0f72ad4c5250249569e26784ecab4b0e5c58955a38016076a82cc4072285415e82c90550e02415a6a1c6830072350a1c1c1d3070556860d29218846b184411a559f8c0e138c3c7559d87ee0e4c20e559b8f4e3d926b2c62d082a3592accc3e50f19565e3b287a2ab2b0f74316955aab27069411e559190821082ac7c18f06b1465e28b919699f3148467c5197aa1e03948cb47d38a4218043e9558d8d8e1e1a4cdc10d1335562eaa08da6ab1309b41a9558784da0d6235ec4130dfa0bdc35e94fc8deb032c89f42c185821bd417141238a2e048aac2c0e3229155de1418daeaa6b062c1a9543387c6369a8dfc6f10eaa53f20d1c3b1034545d60238576933710543169560834745d40d1831f26f60fc40c383530d2a55dc20591bf13360a0ca9a8380834745d4abb830907ca50cc08681a2a86754cc20f8841228a50caac1c3fb2a1d45d68ba831f061255dc1f28283238236bc0d281c9174a0fec20f8841228a08f4ac0c61f1885549e1f283fb083e21048a2950f187945d618483e518320fdc20f88432a4e30da0d1c1870346027410641a387e21044a53917524ce068aabfc1c708f616b2a19cba523ea50caabec18f064255caabdc25f2a7155e63c791ab1b514c4e0df9312aa5f0f94a97841eaaef043418a832b069a0c24617810d0a6230f42888f56aaeb55048bf55719086107a99ac41501c24cd2a9bc61f2a6d465e8cb87fc8b3755c423685dd0b352f8e5eb8be308da2fa2ab9c1b9288155c6288846d09f955be8a3823caadb14f494a556b880208faab4c8c70f1d558e30583eb2ac60892aa5c0ff2a95559e3d392c0a8c31ce42e59460aacb038c200948caac746ac8b55561aabe)) (q (ReplayFast.packedGroup 6 0x416c2c78f12a69f19549a7572f86ce0b5c13e407f821e01fab96c0552e594cbe8ac9239265e0a02b96c02b03d20212b95cf591bb60454754572987de482ab93c4e11a3100ce33d8032ae475c8c7d58f9d09263e3a77ed7271dfa162c7cc57278b12161c7834ed79f0e3b5c2a98ede9f0f155c2aa8f86a89b15dca26857899d314742898ce8ae4b19f491b5723ae463e7c24b8f8cae4712a42488f90a4af1aac24a812124ad5c8644b913ca3330fac8cc8d2eae330b346ce538990a234d28f6c11b00ae4e2202fc05f09ee47b2019c0332e31364e1af85811b254b8602c802903de02126d2c25325c10d461a88da4a73701249cd571f8cea129c966519ba336496ab8ec0450256499a97ad2f525995c6e013811d01055c662738456a73f129c9cf57178d560854b8ad15b1af95c4e34996e8851b0ddc1465711833652b40d0570f8a3a1b8c6ad570d87de08b235cc6ad0d720adab85c16b0fa656fab84c52701c65c12b83c3fb0c36487ab82c61b0bfa59b2b81c0e50a2a59bab80c3952bf95bfe313840724311166016867b08b15bf60158082a4b71aac92d56fb8d46228ab7cc33121615bde9fe86feadeb231c6975541aa8244dab79c60d0ae95bc66fe848b1bfd594e1f79652a21317bc2f28574953b148c2938a9ca10b3cbc884833121095bbe09c843a9617004c58556ed8b9e18ea917c407245d5bae0d383ff29b15ba6306914caa0b182c31991c722d54bdea8292f70dcd49468bf925104795b9e9b7925122355b9645d959889b3170c39c86070a6a185ca488895112e21dc463855b0f1a1e241de84d9104d5b8e208862d266e48640dc954aadc31c64458889aadbf1074b6ed21b0c755b6e358847cadb30dbc3c287090772106ab6bc51314cd580e1f09602a84b03c4a1256d58c2e16e431b547fa8521d0ca3f54c98c2253221b9c05906e520169e2880484cf00ac13356018756580213bc3b104ed55ce0be9572a4a718349294d8f806a363aa7dc3e729f55b4e0158f2ea6bf00d49af533380d64ccaa35c3e528d54c4603593109ab717f46ad56cb87c65b2ab66d6cd01b95b4670f849f1c915b3e2e78abead9b00640cd556987ca55a26b7c0111add5b2e40c8226a6e705ec9b949618e722582b4dc7ed23a959a60719668ad130fec88d556b81c655aab43d6870c7139b630d87eb0fda451444b823f023218e272fce6d2d1236ec08d8e5eaa4f15e42bb874725b141e6a93969b1b7604847534e1385921b62708ce11091a384a838d071091e41e2b58d6af1c3e5ac472456c98bde17942bc56c787a20f241aa56c58c765b0e90d8420ad83006400580d89ceb139c73a56bf817a0f7211ac3f104695af62738a228a8315040ef56bb894e42a2a07c21b281d5ae6aab8422ad6f47dc44b56b587c6089ab57d6af216e123c86d56b3ad5e387cb58c48d1c5d5abe24d84a72135550eaa19266a6e715149b955b9839256e2b56c5fb0bf22e0a5f2c5b90b862f92b3fc5fb0bf228e2a91d67f2a455aae1f8957b06ae0d5412c9556ad530ec40c79132ad230964b4856a781962c9ab52c61b0f8208eab51c8e70606267ab50c31f2d3f103c1bf537386424dcab4ec3fb083d5a6ea93811502323762b4cc74706a95a5ea7e841525e64862b4ac851041d55260219548ad2736b463b569184b60acab47d0cd21de126c71d568d8d1e118267dc68f19f55a2e1c5841c864f103c3af8326ad1304540888db69643173c59056878fee08f2a93ce9f2a4e3d5aa6cc61b29b208f2b42c3fb23b52c862dc85c316414d1618f9344ad07547c8e55681840a0d14105567facfe39d408d8dd8acff047c0908db6aa473d5ca918dd0ab234514ac8567d838616a2b3dc0e313bd54e61f88219234a54e41ee42d985b20b547a55679a2f21082b3bc6610caa1d22ad7c25904be56bab3ac5cf0b862b2aae9c3e52ba65662ad7c66f0cba56bab39cdad07ca4662b38cb93060629a2b37c61b07f659b631c87f7047d59ae1f882190cce544ca90566988023422b33c395172d536e30d83fb29b5576e1ab87252ab3576caac566590ea18eab31c5cf0f09338e0088ce2acc319b43318768acbf47146da565d8026001c0d054d581465352b2dc4012235596603885a8ab470ea421d554f8e76568aa50d4a107b954260869508aa8b553caa2549f8812527ab2bc74b0caa4802b20c73b2c814e463089390acab4d7c04256538c2208ca6bdd62d1af619c2af4c06b03ad362e0ac83dc820304046c5554fabd2553ab28c6110aed593e1bc83b482b30dec0ac487b87ee21ea736ce6d1ba2043c74f55dd80125772b26c1ff2431040e00480070205040600c8013020149168c892449af735ec00e8100ac97097c00f801503ae0e2215ac2b5056602a436654c38c52530a0acc1592c8d59261d8826d013a0acab23c7290651513e1ff944eac8b08441098b38ac0306ecb00549f875a527a917c62b245d2e3e0b48b8eac8718ac95556418e7232ba19cc3e1067158fe1f2878eac7b380c70284971bfd58ee1f79348ac730ecc21d5637918e4f5a9f5d10527d64422b1ac6e3186d53fe00d801529fd58ce14183ab1b5d58161f39604a35346a442196318736108243dc38d10f53d7e7ae8f5f0e023d6ab17c5d3044958b600d801502011b0e37b86c30e3558ae3ac85b50f0558a600c80130209589e03c8204ac4b) (q (ReplayFast.packedGroup 6 0x5abe20096e6886f0e8421b49558bfe17ec4aa53ef88120f7249cc5cf0b7224e2838c50b09a24fba21fc6690cc618b420a933722ce486407d86ff087d385e302873f231d21f6aff887d0abd384670890711c2d55461949550a917142ca4556878a5e3e82b3ec31325c559461a48576a0b30c4c82c56378892113cb28535987424d62af8d5f11b594f761f693dcac2f1bfca7e560f8cc619b4ae7c7692b3f1054a72559d8c5a17d2708ce110936129c83655798766517aa33c3e528cd52961f487d92851517e052820c940b1ce4502545bac6e225a9eec31f07420d5a9d6c3e52b394b4e18f83a108060dfa510c8710c75281639d8a04943b585c8e687ea942f3ec47b683311e61249606b8a171442112422785c30b9e287449294c9129b13cc4a64a1781ae19a432d8a170dce1b8c3d391188bdb17b432351ab8a521b32875c4092e21346e91c92d29a2b4254891877d222d294618b9462948f3bf47804961ae6240ea226c4870cc6196c3668a470892516c49d844b1a361134528493b948e25842e685d1127525864b080a31a29361e31485a89aaf101c9d64d15ac1e516a411c82327b929462248a510916125c8614a518896112485384a321d5292e3078646948f11246ab8a51148e292a528ca470892112c68d8d151aae25842438fab091a42e46c3870f14a1427617981049b0f1124298844d217d361635293769047208c1854d5788961b1c52390da85df103c1774a51949604e482a848d2055292e52590a9091a43ba525c493091242da521d02b091e40ea4b0c449089625845238a3fad5e126425784a5213928f631485f4946b122c24b8e2092c3112422584870cc6196c4b096b30d9a39224b0c65b0cc6121c2258a350916258251ac65b0cc6121c2248e1f0896386c24b86cd1c4127f62518e3092c3128c3668e3091ab3dfc7c7848f1bb51c8630d83ff2d0d10fe331866d0386573a1a3c6690cb62584373861101ae10fc4fe87210a5e23541a38a510a26290a4fec6110cb619b43a448d5889223543718f830aa63f0246ac021002e003c00e85c314791c867d68fb109f31b8c6c2443f8cd2196c4b086e70c22035c21f8a4b148628d437185c31f5910fe2258449087e46aa1a3c4491f3a3df47d08fa50dc60d1a21fc6690cb625843738505014e18442fb848701ae196c336844907b21b0421f8a3f14a21b8c7c18fad0aa61d247e0443f887e54446ef443f887e54447d6443faa2244f444d88b1112e231c44a8619089610fc2248f831f26355c3c48715005a154c33f85af0d4613e437988d5109e228c390882692c313cc4a2495b8822453a4a8c51312b5035e27986690cb6254406b860f0dce25543718fa10a16256a06bc4f313fa035cb9e495189e627f406b895112c225524a8c4f313fa035c334865b0dce1b8c4a849618c1e5cf24a8c44d1f89035e334865b001e112400e82191a9625444b0852901ae25543738d0d09ce35624b0c2190bda196c336874d12c21d246af49fd889611246c389fd089a516e2258a472e451136226844f0c7e3e1e32085f493fb27f42258f9b09163ed24fec9fd089611247bd84911efd13ce279844b0892291c7c38f7b1f02125c7bf4f8789e6291c7c3848b091a3eaa7c3c4f3148e112c7c884a31f1d291e24386630cb61b3251ccf8722fd28261d295b893b3095412b83c693831004b8448f7860a457230ac60b28b634ba2a8c8b10e2913ce47b84f31382294450483eb0c16088410886690cb6008400b800f003a28f43098a4b0dce13449eb86e3118a233c6ac87f3232245fc30a8551104d13ce27989d90896112429491aa93b3291c4e089d91471291e33689c10cb61d2450497390e723ec24ecd5fb12012706b7988f7131b19a4331865b0cda276247bc9c1141223dc44b87ed118e36a42738d2e91ef23dc305863b0c7224be30a861b0c2e1864225844f131a291c2e7892e8fe3032c3f84a0991ee27f4504945f138124beb3e892ea8bf0fac305970f27ae1b8c2ed945a93fb27f4b9b84490c7e19046a59190941323dc50451ab814e131a513c16122fd282652583eb0c16008400b800f003a517c51e49fd88923df2483c3eb27ad23de27988f70a0a112422584c5098e088432d8021001e19b405482b1014e0aa44fe8907034628243a581992c3a15ec52849fd844219a432d8021001e19b400e96f303361d241ac86e701ae289c51c961d13f9289e8d58a269413241c0d18a08944f11245138a4f89c63e0a513c4491ce123de2248a4f11ee225c4638a27125245ac6c2c7391471293e22586190a0a112426385271b0928b62dc8a4e91ef182c47b863692530fac3f688c72b3e36a247bc5050896112426388f7146a147c47e85cf014a24ba47bc5150a1223dc2e780a5125128a6289851d1469289e3f688c7294a45fa279ca29145a182c2799735112e5cec31c8a239446142451351ab89c2137cabc4f87a35634ba279c44b08923dfc7c784f3112e1fb44638da92d7a34ba279ca29145a182c31d863709e6289a514d6f314521ce4b798a290cb619b4224916b119e1fcc8bf87491f0e3ec2b79c449089e1834b7985772e7f1cbc0b09562ade7112422796f2ae7b18948c8573b8c32289ab9cc5530aaa558ab9bc4491f155cd646387ed089245ac8bf872f02c2155c2bd8a28a71319d4253938925995cce33e9654ae63) (ReplayFast.packedGroup 6 0x24969fa85a892231bbc9418576921b1b8c60149058d0a1ba2428d2b110a25c6a480c0572df923f601587b691e70b5c01391ec91bb055c8c983c90845234e28a913a8cdb0fec1f185ff044e1fb473695708a4714f42ba444f8612149c90f444d8812578a225c3d7079a0d4a224c00f01a6234a1a3c00f1ae6000a19dc52319d1035e06b833b1d16137c743433b89c6139c85440d7a1e23a3427090b8801f113406b800f127d035e06b898d0c360d1c1fd844b067611242ff83e329b6237490e9701083a03840d283010716113c4d096091359113e1a380d7131a112c2ff83fb0c360f8c182921c8893003c4a2433b81ae263430d844b06761124227884910ea18ec31b85ff0cda53244a848e387f60f9420e48dd8896035c4c6834709e70feca6c444b81ae263419d844d0892112c2dc85c3132e264c9c8893e8897035c4c6833b089628b427988dd031258da46ec0d7131a16e44b3444b81ae263430d83470896113c31485a9034a44d48a2889501ae26342fe8a290c71163e2c78f8e8cdb035cb3f898c8be30e6cb7944f987c65c02226cecd06750d1e1a3800f9f2e035c00787a709f10cee19d85f0868f003c4a6433b89e60cec1a385cf12190d1e19d8347089a24d232dc3090e390d1e19d8347126a0654b1b43478cb619b43a5433b801e0d1c19d88f311b7149c31787a7199910fe29383092d890d1e1a3862f067610fc47e863b1142212c46d891106125cc246dc39f2b890d1e279833b11b6237410c83472b8e464447188fd0c5218ec4928904868f0e7c317800f068e1784308890107ca51843aa87a70f35273e3aa8db4938f0e7c1848973ad865bb249dc5270c7524e69a18896924b1fdcb44491787c20e6420e48eb87ca4a2a351c62b12b5198e312879a86770cec2f8c0d713190cee317893b06765cec0078a110c5e198c32d86cd068e1e9c7e48fbf07ca1c1c3808d5a8677029c19d443f868e10fa19dc0d7131a121c086833b0be2160449c8fb48be30d1c22584491f923e2c7cd8de70d4600b42f846698c5250d2239c6290b4d10fe06f833b801e1e9a00ec0e10039005e201801685b30e8490b424b8b9e261a010cf4d1f8e0b74759401d85b23cea007c4f3001e251200bc3a12715003e0078d4d0a5e2492007c3131a9a263400795111f2e196c33687490cd21ba421f89171f82005c9bf8a04801f003c1f78219124a0d1c33480210cda007420383d92e7218b4a7e9337059648ac6c183dd06f25c3419d8328801f3e5c21f8925001e11cc31693371b06092cb8644739f2e35344c685fd124a14142398895112e451446388eb12e6273ca0a83b72a1e271a239c63908e6186c4c940178bfa008400b81d51b0e26b4b7589729f2f196c96486110cda1d2ca9a4a2d8b8628b2766c34729fa18b4b0749a7a37616e4a15443f924a10fc6a6852e8f9f1ceca82443f8766028c1898347087e10148d3948f07b20f3417b8283041a05844d689a7128a0c5c1c8954e887f0ecc0518313002e003c00e8409087e0f6406e87ce9ceb173c31b492f880a470a492c6690cb61bac4928d4d125d360e007801d025a03626a6c3470879346e301853502da51fa511d41d2d1126e61f69358930f2884a7d495b81f6256a4aac4e109be39e2497ca2913192496a888fa0916b0c4c1d983d889f319a432d86e70cda1d247e284f91f991e667be8e751f411e56b70863a8b5f038c76644738b8618ea226c6112a690f661f78432868f035c4c6844d068e288c28280d7131a112c22484c7014e23f21a3c6690cc61bfc16688b507b2354c06b852b1f6a1e541a343d981ae19a433186ff059a22d4297810d0a562634226865b089619b4224844f2e7a11cc3cc87950b4e24e40f083d91ef6375c6a6802d000246443e291c90b5e3e5c2b895790f4d0f6606b898d089e112c1ec87990f2a169c49c81e1089a11244978001124a1f0c68d8f88925f340c1a3c3472321249606b898d089e112c3ca85a71272198c32d844d0cd219b402c802d010626e43e287c31ac647246c191910b5e3d347e5829d0ae208323ccc44b08923f3c6f38f8b1f3600b44dc447381ae198c33486ff059a22d4b9e852f2e721e443cc974103c211ccb308283089611246f38f8b1f363d3c016961088e7035c33486630dfe0b3445a852f0a565cf41ec87912e721e64ba093f903c224bc22584490b0211cc1798de71f163e6c7a7802d27bd11ce1879739021a04ec062844f089616a40d2858101ae26344aa844d089218e46f38f8b1f36225444b8059005a02049ef914510c61f0c7a7892524720a4c89a84731e72261cb99938cae83035c4c6844b0042005c227974112715cf606b852f131a112c0108017089e5cf40988939266e18a42d397418b521d940ea48b58cc6196c7ce88b50d9a3e7c7d487710f223e9a45acf9d08963e3406b898d089a112426384c5015224e414f85811e861aac03188b4925f035c497898cae7b14bc052852aa3170fec1f1918aae7303ec99b573787ca4f5ab9ad689228e34a24aac5f712aa08648c848fd8a26149c47e57078bfe0f8cb8357318bfa0f94b8357238a5e43e254ec51d15395c46432889aae1321ac31956f3a4361072b73c5090c71583e8b3960eab8f086cae349358b9e170c49a493f89e624fab5ed417112d361e225844f1b0e2c82b59c40f0c5a486496083790875))))) (q (q (q (ReplayFast.packedGroup 6 0x343639d96e2923703ec17a49059ad646941f6891b120a586248dc3ef07da003400f842d2466269432e866f0e96096494649058cd6241433782591ee23cccaf589a506623f02477c73b11dd242648d8173121125360b4895c91ab253446a45739e723de4197857293e7003400f860d0c1e06824edd7390dfe037a4c4c0a32d21048e0728122928f199400a920e903f104ca7f459ba85245e448b45738662558a1bfc16b02da251a13ec61f0352207a043c10d04b6003400a825f04b2006c043859b04fa1cbc2b9840f06fe26241aa8f9706b20fb406a81fb2df639ba4c4c9a50e7609f211dc23b12ea03944f245738b36096c12f969f04b2096c2cd827d010e0d7c2b98e691cd639bc6db8681066200ac1348803101645643e392c3011239cc73e92f31cee121c1074573821a166c13e872f001a005400d80d51f2e15c21c3c0e71d4d09f62078087021a003400d827d13120354686825d0cde19741af859b04be096c1c0837f07ba1d247378e6b04b239a473b85731cc207cc48981c9226608341c38e732586204490193548ae7152c1a785730ea639c40fd80390d0636dc25296952599262612d859b04be0e0432e800d04ba005400d8e8b250909f600d800d0b36005408680871cf603547cb827d1eea26244f9840b2c5a3ac44ed839b2cf625fa4edc97701c6276a4f9c01b001a00547cb82591e6a3dd46af825d04be0f741148edf065e26924c4c01b001a00547cb827d04b23cd47ba8d5f04b6097412f840d1b5e0f741148edf065e27cc1cf891a8b37021c086800d00360e8c06c859a8ffb486c21047fb8bfa5b522cdc65d0cde1d2c73d85718e762692241d1fb05fd09f610c96e08477038c073898882135a142104087810e043408483a307560e9c4d2891313620f84207823b04fa25bc1fd84831082106418094fe89070fecb62427d881e53cc4e885c10c5a4cdc90c83790f460bac1848f588477021c08483a71362103c1d189a507c2043400d899f2d460fe420c8841228a51f44d8899f07f25b0c4b74109810e0434084899f047610344b7962d01c63a8211dc109133e021c6a4810d234a0c1c7a88315085e3de2084c259010e3cac12d8f3d0cd6197412f835f059a102c8e083810212204490193190dd23dc2084d2c304fa09ec7b4869f02124bcc7b784bb1ba5021e335865d0dd20e2c12d825f010e103c1c040878716096c12f85711b5e25bc0f080c504b25c6c4e8861f010e121c05482b3081e0dfc0d2823b061a26c41fd839b047a26948a294a71082462c4a0423b92de043412c899f2c5a038c7568e9b007e36ea043c38b04b615c4b8d89d10cca00544db8483010e3d0423689c2810f0e2c2b8825b04be36bc4b7808701ca270a043c38b04be0d7c12d85711b5e0054332971b0906021c8e081a5136e25bc4e8861f0eaa08ec3fe87fb0f7a220c2cd89c2810f25bc0868259133e58b40718ead1d4a3a6c04392c2ae37097c9cb56fd83da376a2b8c9130716031432e866f04be0964b7d839d134a0fb41a983550ae2058439782332ac62502b7dc913073e26c2b71c73914015b8620183ef23495b168a296c3aa1e270ab5cc3cd0db15aae2859430acff35cc99b56618d624be290bc283242d58deb1b90890eda4252b1bc76f0eea445ab0dc6e314f5296e293851314b55846289851d162d1f6e2858614824b04943ed8638ac1f28d470d55e585f657946b947d38fa645fa8b7c1b507221d641ff916eab8716d4ae14d2b9a5608f2a9cc011000e54e2af0c18f2dd150262369408abb3180c3ee55c79eee3db43b88f6eaaf710444614a1d943a369aab8c46d0a05555e0d485bb29b1552e20880fb048d552630095d88473069411c55398c4e361c07b8248aa6b1a1c8e55511880a0c348a154fb8b7618daa54c3ef0c1e4f94a548422a9f3453cada8d46a9eb185c91754e18ec21d74338521ba43618daa54d6ff261a4af28c3c3e5230e107aa3fc5cb073e5c2aa12c6250f4a10243cf541d82c21fb48bf53d38c4e21329dfc45309d14ede8a29134a76b5c44274479b8c521e6a9acc3e10c16586a40fc3fb103e08f29a1c39f07ca5cd2996d14524414c4ea129220a623183ca54487d8c0a21f27fac5290c9521f60b9887c90a312844284d3b8056015c69d828090af1aac2be88571a690da61b483651fe93c3678a83671e19024e04f809300454276036909ca61b02dc021800e9adb453c3f3c3c904651f2e0298d6c86c701bc23f41b7a35e49549ec41179f4e3acc08b8de4829f053c1b187cb0fce06da958d705076e356a917c5f90c6d22ce8bf88b31b5148ae1f2941522f24eb2905c62326291a86350972ea3bf04b493351dda68a1da28e1c6d3232702ec26b5151892a4f4a007c00f22a146460079728a277003cb714fc9801e48ba7cdc00f2d713e5e00796aa9d9b003cabd4e8b801e54e2743c00f2a9139b600795569b37003caf04d87801e4c4a6c1c00f29e935ce007954a87b7003c1ed4d4d801e53826a3c00f241533a600794f8999b003c8ee4a2d801e477a514c00f277d284600793108ce3003c3384023801e008a502c4a1265926b622196fa934347e432f84d6932f47fc003938493274ef4480498d80d24c324b3c117276d25466a393b4929b25346eb848b1ba9253625284991ef525160208462927f054c0fd803d1b3524d646787f329f5) (ReplayFast.packedGroup 6 0x126451a4e978392588a737c057255d0b6620182d88a4718342914db783fa4e6a02fc49300bd349e343928487b70f4c1ed480580de2012524c4b9261509d61298274940356d4aa349f399c646b24f4c3f11f35279612d964a90f70f8443d49df87c2540a4edc39728011d8e1cb8762939700c49e749b78c5a5a5a15fc3b1057d26ae31494e10f3d263e3d392249043557ca6745d787f2174c2eb8501104221cc1dd941293135bcc31b497ba65a22524b1c25d04be4fba498d56910850b561d889628217199432e91aa810f0c0448289b10cca197404396191a4e244c97689b6810f262418089051362097408589ab0746021c49888e705aa36cc48d80e112de270c1fd8d290c42476a16ac301120a36ba085c98f1226262418089051362096c00a801f00360d7c1fb83b512f6267c4e5896f03aa069c77b82d502163a5a4e5c00d04ba005400d841512123a2c1ef89c31282107405588490c16275443a8ea092f7244c4c48301120a26c41fb800d04ba005400d84131b763a2c48d897b12de546c4e1498f860224144d8825b04ba0eac1d889ab12620fdcb808841228a263c6d7891b12de104c17a80e12a1a270a4c7c301120a36ea4c4c301120a26c41c58395131e26ac48980871312239a4c7c39f120a26c24bac3f50826105420789df13ba0f944ba9701072a2124b39887513d252644f785fd227a27924bac9dd12ea005400f81df13d606d4784497b87c625024a3c52924c91d2600e8f3b1d5e0b5c74e46f58cca1974b0c8fd32d210dfe335866513b50ce61c683170671044e1f183fb0c365c1c20f811323b50d6e4cc922114910d0e1f195408683225c92e419b87ce369a0ccc6250f4104be29086f5286502ae09780ab1282066c0cc825b04be0d0c7cb834104b226ac1f183f72bfa3fac78643439b6e096c12f8f9706830f241a04199825e02ac4a0865d001a007c337819886831d941c0419b825e02ac4a0865d001a007c337819901560d043aa86230336183429e920b0e9a251cb288522833704bc05589410cba003400f866f04be09640cd874906b50d0609780ab12821974006801f0cde06644a080ab025e0dfc1fa83430682358c8d2437f87160f8c12f8259083a3c34421872f0fda45fc0b096e906fe0d6e1a0835a92ef1cbc5004343825e02ac4a0865d001a007c337834303331d2c0cc96e906fd0d0e1c583e304be09643b28341121225ec20e8f0d10861cbc3f68a2706b50d061a083432dd2244ca3c89ca825f02ac4a0812f07620e2c32e866f0e9627cc68683e312ee3c341fa83fb29ca263a4bbc3e31e1a58741fa83fb29ca25da4f9c6230c1a148cb7481fd286a251c3a6412f825e02ac32e866f0e963d043118665001a007c73782af041a06844f9852325261d32737c65d0cde1d2c4474d278cca197412d82591a4d04be12d80ab12c60f24adc94e512f62504332865d04b204bc693c301056904be30583e3083e3facae940ab815604bc4a049d18602107a097c12f13a20fec1fb89ab284625ba4e8c9bd233104be1c58395073604bc332865d04b6096415a8301133e27444d289ab07f24574b509423108206944b7914527b504be12d89d1134a26acb508be3025e06944b788e707f6187cab7918a825f199432e825b04b20c3c15a40ab9226250480e839f1212182c1f184170cca005400f866f04b20fcc0978dbb0842210c3f688c722fe1e340b0872f06b202ac18a83a30ed2076ca7e82eb264902ae20b8dbb015504be20a866b0cca005433793fd12d25bdc95c933723ae36bc3b483791ea23da47b9812b026604bc7378f6b1a4e374a80ed01d073e244a80ec3e312262744b9a896e86ff34341bf95628bdb179c2f6501b8746485a7f5c72f108650741ac4f9784be09641aa973f06a5258e12f825912c539863aa8e609b1f180c39c85b52dc925a6335866527fa585a4b1c353031e56ba4aec5fd12af0f941cd9182929317f47998809a38e5b520bbc5b929b102ae05583b10746097c12c816106b60f7c0bb89131012182c4d589d50b9e0fdc90e8619138520264b489490bfa0fdc2e789570c3248720bbc25902c202ac1d883a307160cac7948f61084200d46c78841101220c43f089131f2e25241fb922b12ba05dcb7483192802258a7cbc16102d6199433789ab13965ba43b489d10eb23d8a055c6650cba003400a801f04b2006cb0c96911f2e0d647a0819b01563f4e05386cc81575a44b0c8905001a005405584c31eca1e9c7b7c6250e993d0612c86650cba096c15a459b8b360efca1c4f39862e50e2199c33312193cce2fe95989e1b574420e4ea78b821d643c1490984362422752c1b52b853a862e786190c6d3a6e2e1922e9ce7186c2ff841d2d96210442480c5228a21d411f863901c2141409f4e6b918e52da4bdc3fb07ee25ea734c61b0b9e350e2fe863694030584b74495dace6257213ec5c104f925362e5970a9237096c12e8411123524c61f089a4921310548d2437f86fe2424498437f86fe253450049b7ad225864482825b04b226dc1cf80a7098212ec2618dbb11ce406c80e8fd31fd6350c80f4e61883a50f43c24dbb93620c244734db792260e4c4d54daf933e0c144d843699b5e0da47868f0e86d30dac1b48fea9b5f408c1b48f149abf186cab54905881224124fcc73b13f13526294874c920b24144dec6e31379)) (q (ReplayFast.packedGroup 6 0x2d47cc805f1f4e12fc96c41178e1e3f0a026c04d1bca0a440268de500fe3ef47a691af102a216c05a8f9900be3e9c25f9204816b01fc7de898d0d6e3462026c697009a01fc7de8ee1022a02d40f78f77051e3d348d788150f8e34d42438464816b06dc7a6828f0afd01fe77080b51d6601fc7b181171f32365c6f2802927263d340188f37240e01cc7838d3d059d045e03f8f631dc2045c7d39395097a39f408c8f4d240a22a479b4119897a00c49028f36822f01fc7b18117053e3d3401882a91e6d045e770807f1ec602d4759811909ee379401484951a223d3414e8f7725c202043e2864f24060a741498f7726f23cda040c49512cd01fe03f82af1bc901fe7d980b51d663b8403c8053005207c415682a51eee083479b832f00fe3e9c08b84ab0102090c3e28f99240612cc1348a590cfa3f4c09e407f9d66014c9ca8e7d00fe1f1490182628487014c04087c324724c7c14c8f4c816b3b8405a806b00ca01bc0368f071bca3e647a684f51e6e051c12182cf854e3dda121c02924ae090c7d340b5816a3eca121c93f272a39f408d85a309c902d62608f37240e3e6405a8147854a3d8a05ac4c11e6e0aa46f282931e9a3b840f8802900ae358469093df09323c1c2c085850b0602143e191591cde3f1c05a8fa7097a481205ac057010a1f0c91c909722b24b0c1af9327059a4bbc1228243059e110c180825301c2141427882a7041a076c9998147028a1ebc0629229016a28042fb882889833b8429d8f4d05323d8c2608fa7272a4e1c73e88a91f31240614e8f76915300d414f8de50236016414e8f77127e344a260cfb31dc214ec7a688a905323d8c260890100f2048425581f114b20a7410644c19dc20a647b184c1096637947cc81f122a21f14901829d26aa3dda454c0350d1204347d988a9090e13042598de51f3207c402c8d012e663f1c8dc8fc291530a647d988a912030a7c6f248a9821a141401a8079095607c40a28001260e1f147e192032e4914ee0188f63055e37944548f99096622ac9c38fa7055a3ddc29d8992915300c47b18035023a3e9c25e81330a5904760188f63055e379408e8495021a04ac4808d011cfa1f147e3920305d64d1c98c8fc289eb00c47b182af1bca00ac035806f1e0e3e646908fb2823b00c47b1811d1f7a0abc6f284f50a7712ac7d944f5823a3ef40188f63055e37941568f77127e00ac02b80850f8a1f0c901915924724e3c7e584f51dc2119c2598f9925aa4c9c84b80b70a7513d608e8fbd00623d8c1568f77055e37940158057127e02143e192390f8a480c19782690c9e19f44548fc3059a4b3c7cc909709ea3faa4c9c0311ec60abc6f2802b00ae24fc04287c32472160492d92071f3124fe0fa8fb28a770b3427a8e7d1f8e00fc9a38fc2823b00c47b1811d1cfa02dc095853a823b23246f284ad023a264a464c0311ec60aac2bfcf731eed00c60188f99119237942bf8f891b2e3ef480e88c91bca00c47cc857f1f12365c69c457f8afe35d47d3457f8afe3acc4648de500623e643858fc7278a12ec49f4d758afe3acc4648de500623e649c38d3994923ef468cc7091f8d15fe4648de500623e640348d191f4e1c4c2bf8fbc9a3323246f2805d00623e645248fc72e2a4aba464cd751f12216468c8fbd1aea3e24015805700623e644648eb3270e34e47d34d1980623e643878d190e123f0c1668d251f8d35d602b80311f32364c7de8d75255e46bc7e38eb3278a12c480ec7131f4d3f4e9838fc29b2700c49678f98919323246be4d199aea3672464c80b0f8e1f2c42cc4a51f6513963a78fc6806300c42728de509323eca272c03109ca3e242458fb289cb49ec272403189ca1aac0318d191bca23247d38031098621647c48d1d272a3f0c73e931914f2200c8ac830704fd21662728d191bca11ac7e9885905623dda68cc4e50d56018c0158d931f4e346473e89cb023647b433e8f97059a3f0c7f5d3471f8d364e01584e50d56018c8b981211f8e240435687c50f86480c8ac972504fe3f0c16692ca9a3300ac27293951f121a0c7f586ab00c6456413f8215059a3acc09680b7020e4b5403592ba89cb018c7de8677203a13946f287131396364c7d344e59f7a40743848d6111923e9c81193a71006202c38791592472214c7e191af212e496c68e861d1f1234646ca84e509b65aac29a93c0a03b40747de50239f7a364c80ec4971f65364e73e86770d56018c6c98de5005640748ac888d1b3a3acc166812d016e04140358f07265e595280ec02b0cee3fae40192369b27364c401870f1f8634746be8f889b2745649be91af1d652326464893f8e263ef2464c8c91d6624fc73e937d100635f47c484c1260e3f0c158867d2e4a3ddc01a82651dc20cc42338fca927f45cc7e397271f1213043898fbd0d5a5c9c9488f8880631aac09a81311cfa3acc01882152e2e20447c4920324f61edc7de485990b23b849b88fb290b31aac031893f102221641408d9324b53f4e7cc82b11e0e3ddcb8a888a9f37480c6be4f97920249547374f738efa3eca7a8c2ab1e831df47bb48bb8bfa1cec45d91ba8fcf092412385e10fcd3cee01692f49def002c00381da9d5f0f8c90e4e978c523a5a752c3e50ff245144638841112a58fc20f87110c713a861f18841108645143f6913503ce089274ec3ff1d49385e0b98e16946b) (q (ReplayFast.packedGroup 6 0x840188035006e1324026403180623d8c0108fbd1f6600cc08c8f4080673ecc0188f63006a3e2401b8de5005a00847de8033102220548e487c72e3e1df42e58f7700be0212019cfb300423ef401b8de50eee3f2c0188f6300a63acc099806f0066020473e936b03c207d40f581f11eee3c1c770805f06920a540a98f4d1b3a0a04166835f020a041c9098009048a167c0cf93c90ea502060188f63006e37940108fbd26a24b44b8c8f4c806700c47b180351f1200dc6f280211f7a1f148e4971f0a964ab47e180330e0239f49b08fc680a73ecc0108fbd006a3e2401b8de5005a1ddc7e580311ec60204b8f854b00a61f14901877d1eee1edc05a4053806e37940108fbd006a3e2402991d31dc24c049cf8e7d03c207d40f580431eee4ad47834081806e37940108fbd006a3e2402980311ec621543e487b9273e07d47bb82a111fa3cda018cfb300423ef43848fc700623d3401b8de501023f0c3be8f77022e014c02a8eb31e0e0ddc9ad411780423ef43be8f7700623d3401b8de5006a3e2408b828f1e6d045e01697330b964db2040c021006a00dc02684c900623d347c48de5005a1b4469282f31d661f2c3e291c9258e0202018c0211f7a00c479b87091f8e1c3c2f98fc2810349047e5407fa3d60aea026c0211f7a00d47c480371bca00b402691c92e3e480c33a807f1f4e1c1c9188fc71f861b4444986eb1f961a4439f82691e6d01fe01b8de5009a00847de80351f124724b8f854b1f661ddc7e592ad1f861c3c0198f630a5a04dc73e404d809a3d8c40887c5006e379401a8f8900423ef433a8fb30eee1df47e58f771f9e0464218805f273e25440f08ee106920a541da93671e99017e02b805e809b1f1401a8f89006e379401680211f7a1c243e58fc71d664f147cc83731f6500de01b8f4d009a3d8c0108fbd0e1e3f0c14d8f770ef23f2c346807e809b00dc14b8f4c806f00dc79b80211f7a01347e182a30d223d8c03fc70923723f1a026c0371e6e00847de870f05463d8a01bc02111923ef2010c0211bca01340408f4c804300847bb804d1e9a00dc79b8031055a3d8a01bc2cf004301347a680351f1200b403f8021102a1f1c08b4021809a3d3401a8f89005a008409088548043047479b804d1e9a015c01a8f89005a00847cc81511e0e01cc7d991ff258e3e9c7e580370c9e19ec13f81471f8500de01a8f8908ae00dc26f84e11dc23f0c1a88e7c82a300847cc811d1e6e01347a68057006a3e24016836526ee194413d86a508ae0b347e393471f86137c7d382a5270e3d8c69e8eb2804301347a680351f1200b4010885d02431f2408b4021809a3d34961836106be4c9c166888b1e0e047479b925b212e16040908fc3268e0084a7e92ee8243187402b80351f1200b41298d610cf6116422b85350c021344090882b0f8a220c1078594828f0b340268f4d054a4d1cad98f628243134430e8f0704b200d47c484411ac214d422a86011056220c2ca80371dc2051c02487ad015a03b40078eb2823b00d47c4811d0241051e29b81511b6104860268f4d006a3e2403f802d022f083c7d9407f806a21647c4404d806a3e2414f8de510b2013477080351f120a4c79b8683053e379414e8f7705323d8c12d81171f3201644e58e7d00fe1f14901812080ff00d47c4802d0f965cb403f4121806a3e241498d7d1e6d045e01a8f8905263cdc08b811d9f361f1208bc04d1dc200d47c4829f1bca00b414e8f7705323d8c1498f3704b61f2cb968eb31e0e4e1c9868fa72e4e39f2026c0351f120a7c6f2802d053a3ddc14c8f6305263cdc0f78d7710161f1c9ec8eb3022e3e649c38fa7009a12846bc4117891e4b82026cfa71bca048408b4035806a37940268fbd023a0a7c7a6411d809a3ef401a8de501030abc1548f6300623cda01ac04d1f7a047478380351f3201cc9034035806a01347de80811e6e0a9c7bb8d630096047478382931e9a054c7d981f504b212640a38eb300d64c340078e7d017e009c9b593df0f8616048ac92c306be077c12285692749051e0408f37009a3ef41498f4d1f6612641538f7703ea051c4468115279a205208ec04d1f7a3ecc0408f37054e3ddc08e8f99113a0a4c7a6411d806a01347de80811e6e0a9c7d98f770966119c3bd8fca822f0a647b14081805600d40268fbd1f661a24025938508ca3e6425e8fa7022e3d3469086ab1e0e0204759806b0239045e01a804d1f7a3ecc02593851f3236647e589010d0200ac1338331275d013601a8d99009901fe783930d1d6501367e587771f6500d601a8f63022e3ddc05a807f1f7a3ecc0268de51dc219dc0db8f4d26be4d720dbc0351ec6045c14a8f7682331a7c02f411780fe3dcc7de40b585423cda02fc2951e9901367d980351ec601fc7a88fbc806b01fc7de80351e6e1c247e381170d2e46e201ac0351d6601fc02680b51f8637940188f4d1f7a017c7cc849b0e2601647d393cb0e1239f47e380b7025a427202fc0311e9a3ef468c86bf05e64b2a026cfbd022e347480e403580fe3ef402f80351bca12fc80e403580be121c0268f3700fe3ef477080351acd02d63878fbc80bf013479b807f1f7a02d46f280530e1e3f0c9838e7d2796017c384849b000e3f1c9848f98816b010402fc70f210e3f0a026c07f1f7a3b8434b804d005e00a473e8de505223d348d7881510b6) (ReplayFast.packedGroup 6 0x19d61098447088a13bc50a8a33124e1a5c33a867b2bb221b2277c2130882111c2228607104e2184a2b411787f60f942208445022e174c310892d14664f5c37188cd11a2219442584ef09d20314282852111f602944e88144822f0f9408b82130c4a19bc353874d0a5217cc3038a33230a23d2353c447088a28dc33bc6070dc651aa337c447088a180c328c8272a75193e05282048be70f941098447088a209c42088c51a521decacc45a38eca16b208bc6510be6168c32e8117149a193c4af8a410c160fec1f28213088e111431085df1002212c3fa823d2a1e34a48bf81a511fe0e2c0b0866b814a0822327c60f25321414294867a822f17cc32881170c42193c52241178b463dbc10985290cd6181c47a8117146519ae1f28447088a206c467959923761cbc9eb8a3b2bc227ea2d1c213088e110c22285a30cd619bc28285290d2e286450a88f10c0e19da34bd2870d1b1a3430586918c0e254a346c213088e11142ef88290fea1ef433a8a3311f656ec4ac467588861114a4d84fa8cdf1834975929b143d19ae3108a4514321e94a4c45a3842619ac33786750a0a14a433d85a30d03188433fc7a5143119ee10984470886111451b8a4111fe181c310867781ca4f9c41446758cea1e9450d46758882111c39c86030ab621e4465916b2532183c338c7a5129519be3d28a1e8cd7192c2208443217e12c487246518be6084c49b8651293224cc2d186211259199637186148ca317cc49b87a51246194432ec441088e1ce430192491b591946499864f8882110c7c78f7f09624a6a2f9c61f0426111c22184450be61f7444085910eaa084c22284471036233c3ee88430c9e0f941fd95990ede1072327d425136517ce2fb8441088618943228f8f09623dfa2d1c6030b45175e39c86030ab5168e2208447088a1ce4a05882a8b3718aca1a456587da49622b0c5610baa15922c2c683094a3cea127c20f049d160e2e78b0e8aff0e6c2cd4573860a5c1a2b8c445088e1f72111c819044515461f58d5a8a770e541cb839115ed14de1f2918083330d6c9a080c2828f051c0cc44f782f20d6a27ac06309161a9c95b8d9489e3189c12d921889cb0cac39d86ef1ee9138610c88dd0be913068ea85c5144112fe129867f25fe213c91c89ad0de6425a233c5511199116622c8467156e05cc58a446782d205b45bf445996be2be40b58c9a801b00344d54457801a4c3222ac00d2a71024e006809288930034a70437f801a59fa1b9c00d29f10d8600694a886b70034224400f801a003a1a8c00d23210d26006913a865f00347e442cf801a27a215ac00d2489099e0068e8684bb0034736425b801a366a12cc00d1b0d08ee0068d82841f00346b94121801a3532085c00d1a8d02d60068ce8815700346664087801a28b2030c00d1421017e006867080470034011404d80c24b1200fc6a511e5006e2f09218802b079c0f98f0e801b02d40068087009a18bc02f959a801b021c4ea80b5002a013402f890925760fc400686f512d20de4107400d816a0054026890907e208dc09084150cba19bc3a5866b00be1ba4313800d04ba007c00d89bd2a2e4194af288ef13f21bc4a1740378f4e419a00ac65d0cd6017c3748015137a3d7200ac037016a005402680aa802b017c12e82590476013412d800d002a006c30786251b5e104c17b8e8b05ea1bd41da82b5056e042c324929904cd0ad6312860f001a007c0948131113e192494d82678f22279211dc04d1b76017c133962d1d3e08ec47c88df01e223b2133c05f103d00de05a82cf009a017c332865d04b609743378259056a1e9c01b83ab0c1e1d2c1978d0d069236bc6dd841304ce510c17a43498cba19ac374805f137a4192197c65d002a007ca6781892ada15ec0ef820501524b62167c05f059d0b563079298816b017c48280b4859f021c7b240b5816a02ae02f80aa84cf017c12d825901460adc085814484bf1aa4010420f8c5a105402f891b0cd6199433786f50dfe0ed4ae787a28157021cacd405f80be0c4c4d8820f122602ac18083e512de0fec20f884110864514463968900be4f5c51886212442488c11e81a5061e096c12f89dd13d6103c6aa42458a261be407885d72cdd090e9119147226102ae055973900bd02ae33586650dfe037c3d3805f015606de0db9336841f090c107824300be0c04122899907f60f9420f8841228a0d6c18789ee848b25bc18097310a26270a121c05f0cd6197433780ab297a090c3a586e91a1a26f47e042438c1e533c09b927c841f017c3d3837e836f04cc98d419992aa39c20a8c6e32331051e3cc8955149d04861ef83e5121225fa08ec5fd11a5045e0729156810317f4a15942880bf017c18a8081022e0b34006825d002a006c08e89751d15047632e866f0e9615c47e641198826066208bc05f0f4e020402f83150602045c006825d002a006c2098e8b134a15c408c80d9116d04660b089bd07360f948bd878b077e506208bc05f1361020602f88e701021e9c05ac0ab136102064d880ab2a11017e02f83ef07da10bc2158259128215cc4d2405f92c6086c4b7830d11ce267c337865d0cd608dc3328d7b01c6348c4b140538f4e3f12026c3ef0432258a01bc3f105a900d61cd9466806717f48c340318292016c3d44021806200d47c480211f7a128c7d94031804200d401b804d099a)))) (q (q (ReplayFast.packedGroup 6 0x110422285fb0a3e18dcb8884ea8d1b18b42b04609822e275a2c8c08725bd15861f7840706e51576203801b2655155e0b68560822f155c08b888d0c1210f4a1286f10eaa16442ae88930d4d045e2ae88930d1a045c2ab85b32622253a2abc55d1126155c98889648abb1a342ab81170aba28ac2e3855d113a1a343028441088e1b443dc489d8c121a342ab816b02e624dca5c8a068f731ee42ae85570c1210f4378888d10da2914221844509fe1884070933713291ee62ae85570c1210f43788211111a1a342238443088a576443684fb148915762ae889d0c3e1a3430282110f72182244ec5b50d1915763468117113a260c2da855c913b1a3444686090b6622742aec609257a03843468443111a1114b7f81a51b4218142208447284a1d542cb888110ee15740b58173125a52e44ff489d887a509437887550b22262a449c7a50c112236304888b8f4a141432547b9a84a1d543dc468d8c121a3443ec60d295d16462238443088a187427d94e70b211ee622384430f711a36a58895f0f4a192c28287b7146d175e22084470bad155e2ab86098c1226ca2abc6230aae1e9452545578882045c2ab87a51f6a3e2ca4c87e308c63efc02084af1bcd155e3468557022e1edc4a7468d8d1a155e3d285568d2745fc305933c8aaf045c2208fb51f1652642309215146e1a4c77185571f99158639f85608c1318244df485d90865c0242cc4f91241215668586cc90574cdc9e289b6905346fc27d481f918e1fb48bf897722d5206623e847f0caa001c232481588ca148a3edc5a90d764a723e4c441088e50a43a192488f7315c49d546098d1a110422286088d1b045c28c868c8f6f110422286648d1b142c512466f8612562a277c30507ca0b3e2858818822f18942778529059e045c3a6866f132219742da89950f721f22337c4ef0c4a105499b92bb2b6a0384079881509de256c294874d059e4c6c3ed80a504b253bc025945f07161edc10883e30d1a279c4f6861d0cdd1a361f1923d1086231ca08868c90331be48a54815a66e0384277862512b614a43a6959f26361f6e1678443088a1a3432e8dad0b96231448c8927125a473437c850b09fd1a36220844512be28dc52086e30fb513be2778505059e1104222868d11ea18261f286070c111a364df82cf07ca181c34647f183a61d94b2142ab855a0aac26647cb8e7e21f234bc3b913b51a3622084450a421826371945c89df1a342778609059e1a5c98d841529ca242c1cf83e50612108442188c727ae254a34bc1170f91182634686090d2e0b3c27781170f961ee21c4c2f307111f2e20a94e5139a51e448a47b9932236b4b0e947911a225e4487884b09f225f43d7c31f074a4e5a277c68d09de1ebc304c1170c1226123d7c6250f5d13be31384ef0f5f1d343dc44ef8d1a0b3c3d784ef14751ebe167868d0d2e1ebca1987f511a236b44e647af8f5e28da34bc6270e9913be34b84ee8f930b5449e47b9859e045c3db931b132a1ebc4c847b792ca257c3d7c5b50cb91bd61ca96728d1b045c4708627059e1d3447f865d0b9616d446c959f12050b3e16787b70dea1104222868d0a0a199447a468d93661ebc16787b70c4e1bd43a688ff0d1a16d42e5890324be23623dbc52924d626ca3d7c9b3059e045c470852924d51bd608b897113660d844a142cf859e49ac37a894b0c12285237ac117059e49ac98d89808da321dc2ae468d8c16110422394110cff1ce49244609888211142908664859f141408b8441088a0b3c3048a3313161b8c1b0861512b1182621e86f10f4a141408b8443088a18244c28361257a254c07082110c1613fc43687ed0ae2187451d925f2932249c8ea8a368c13141422084450cfe182406584eb10ca23341f5947a8cff10f437887a50a0a045c33f9311127919fe2208443088a4af407086070dc613fc93b84e8859f18942208443088a285450c89810c0e1b8c20a84e910c221a443291cd0fea2334add894b0c1e56d499b80e109fe1be44f080fd23760b3c4fa44ef88821114a1986090fe1045e33f85290a0a045c2778a3311ea18840729157142a4c4434644ef8cfe14a428281170882111430384ef0c4223ec37184e910d21fd4add86a7a622256233fc1170c9519de1098447088a177c400823c8ce30e7c4714117822e084c22384450ce2182c1f5867707f619fc41387dd0fd621043fc917f1a52079411e467f87f6188430f947914820e7c1f58f0d083a466439788430fda45fc0b096e90dc628ea337c66f0d4d19de3d283eb0c16084c22384451432188441388c527ae2852338c625022e19c42e986210c3e19fc33b852912b21a0630786448cef256447d83fb0cee29041f28309083e461cae988430dc61cbc4638a3b2dd246ec0ca89fa8cef0e7cb3946718f4a045c34086770da249fc33846d18c4a084c1f2866f0e9a1a9a33bc213088e1114282852911ea19dc36846818f4a1a0428286d107f619ec0728a330de70c24375c6070dc6461a368c4ef14291a06340862507ca0fec33d80e5073e54f4b398d2b034a069c5208a452c46283233dc3fb07ca08fc8a2839f251119d639c95d2822f045c33a85290cf61a0632582130c4a1e94322874d1436183c33783eb0ce119ee29486810c9519d633d86750d2f1a5c285851711e91a5e519852111f519ee3108a3311f62864a5895fb12b1) (ReplayFast.packedGroup 6 0x221c540491d87ee317a48dd2c919e9246630c8b88823f047c62149178dde3ec248ac6191639047e08f862d1502244c2b08b210a4e14bc7ce491396962a04487d5fb1869242e3bf870124752426a9091dc91fb540465148ef87d25c3a08fca8111de047c5928ce717d2068c65883fb122e21048a2950f19f9047e4778a810bfa047c30d88fd07f624161f2844e91ff0e4ca8c48fd950223bc08f861b0a4e338407292b10dc6336a08fcbcd023e2b32336c61917c1047e29389c6822719b40898111023e59ba477cc4311fe24145708a81061a17f4484840507b223f44778c1692132b8418685fd0c362d2c2938639112a225c8a287ed24464dbc60b937f1811241654088ff159a17f429396ed2a22225ca0b8bbc91ff2a0447f8ba292070c7c8fb48ef874223ba177c28305dd240614183a705df0bbc070954c91ff27045fc48fd834e149c39048fb8b9e3422477cc0911d317f4b5e8e68806b1cec01a44f1882255ec90c81b9041d103630793e50846010c20684f1016e230a3a1c7430c0651ca473c403074e0f62470c6210df203c49108859a3e25aaa3dcc39f12e51ede1cf89888d2750548e38e9a8cef0c141fc921e8cbb0fb418f83a12d6d091618282448c130c1421045f381d2111e3f688c7088d177e200851301e25c12272c841112a231420e8d430ef63cca223c11707d6182c8bf822727ae05240179382888b0f94182914a88871b1c287863c83a314fcaf54117888a110c08b86090bbe16e40e88a45088e03848f185091475111e99b844683a3177c22384e50fe218242e7841503a2045c2ff8443088a17cc30c865d23c618e407088a1244e212c42c89228cbb182428985f38c12177c2e78447082a539449644e58c12177c223841509c9138e35d88fa888f138c30484470be616e44ca45f3888e138c0e889810c12045c2f988e10b9e13e44878e9712f917ce27181170c1217fc4248875227a262a223c11709c618242ff8211088e111447393568ae323bc02f41d18be6045c30485ff0422111c22281d126ae185c30c857124be29122b8c609022e17fc223844504220744474935683a317cc27181170c1217fc10881d124be262c30c8571112e19720e8c6770c12045c51d81d10f6d19de2dc86088be7045c30485ff042217cc30c85712e4117ce2ef86090b9e24b22efc609022e17fc223844504224d5c30486191466182408b851d0f6d138e08b86090bfe1ee408b8211088a111c30485ff0c36206c46785df09c61cbc8b545df8c12186c0b0869289c7045c1f581170c1217fc30d8445088e084440d88cf1a5e045c30485ff0c36111422382110bbe1fd41138571112e18e440d88cf09c617cc50a867707fe282c9ee88fc8cef045c30485ff0c36111422382110bbe1fd4112881b119e19dc0d281e7124e081c1d788fda33a27ea2f9c1170c1217fc30d85f289cb539427248fba3ae121447cc06f26491a4e08b8211088e111434948f587c657f2479c3e3036a187c695475f881e1d7c3d148f187f65b2a477c5432a7d23b618b839128c522a605d8022822f045c30448878f4e54223e4c931122d1b461f09700822f045c4a1444184620f24a724117822e11042e7891489cb173c2724441822e22a422092c913991106368872f0f9217f422086ef0462533c1ef80c50f1a2334432888713891b462fe8447088a16e44768a030da246ec39d959f119e35744c8861b103523b6ab689d29153170c08b47c98f9222a2474c61b11cf18644c548e18b862642454c5c3146d1b462dc86d08f934a1c50a823107be06242fe8447088a1f24109861b07f619dc41381a510825a2c10347c984620f243e494e512e11f262dc8a3a848f08c4a6783cb0792034c06882468da3170c5264537871a14da348c18726e6529c1ad81c70116081232ed6e71309175e315853d0c2208641248d6d25f602d2272c5c312650f0e308914c83a3142452241178d221b444e986091152182408b897111d2567c95d81d303a2073499b835b01e623242c885fd07865c3411683f1076a175c4998a03073a13922ebc65d0f9227d21e1c44102c2012c0c886ef07861ce485e43c39266283c501839d28ed045e30481170786149c4708979259226442eb873910f2232c91d86e3130923862fe91bb09d7599446743c38bfa0f0c8dd88cf10ea24ea1e1d59f082a18a42fe8441088a0f0c27583ef06e6149c4998a372dda1b8c9da44eb93ea286c11a8a19018a18642758a148787175c43b889712750e0e20a87650705045e31486090cba224c08b838b072a0e7c1e18765081e23849c5897922ce2472470c1d30392243a1e1c9f12592283a08bc3c30c32045c42488750c76147c519411787ca105c3149701083a0fd408b87651419045e08b87a70f3d23762a281cd02fe4ca2348c691022e25ac46e893d0f73186c3dc48a98c3622a246ec95911ba045c289896a91bb045c4b5863b112a473499b80e111ba256246fc3e52e01237622184450c3213f246cd485038b06ec0e2835a848f55cc4648259048d1f9e3f388c981ee03cc01148a98426111422385fd26ad227612c92ba91270e6c21f488d901210343088247229e072c2f5835b03321642404c0f729c51ee6223844504264d5a1e1c5fd07ca0f0a368c6090c2e111c22285fd1aa24d5a353c5fd101246ea1e1c447088a26241e1935689d7)) (q (ReplayFast.packedGroup 6 0x231c43186e327ae241c477938d28b248ec1de8b2d176603143ee82350a9e2f2a527cbc1244232da46dc6190c362f223f2cb0d161e2b142fd840113f51306b6e841e863b130418e87e50bfa2bb463a86190c72225c45088c710964eb462c87f12d251f96260831d0f722c5c2fe861907ca19da260c31d09822b445fa85fb0c325b9c44a88a1239a212c46d87e489830c7426083f9160e2b742fd86192dce225445091cd1096236c56a86d129d22b4c1e98a568fcb4eb45f644c18fca293c5ac8aef098231f43f889ef18b60e4c0a84a4f8f72293a583c3e50b9e0e7cb6f4a4f87f22aec2758b1b0fe22c1c1ca815093a3241c55847e58bf61864b738895239a236c450884b112e231c2c087e512f2241c9d68b5092f3053455847e58f7217ec30c96e7112a473446d88a110961f923dcc3050f711f962c189d11569160e1ca8608863b25e43f285830c76225c46394b7063a32524bcc7e519ae2ddc2c1863b07d6516a3f2cc1d0bfa1f9246dc62b0e7a572c3788b5e8fcb186431787a701be5b9c3788895239a4cd4527431d87a6236a0a6c21109a218642fd84eb2dce225444b88270fda231c6d4917f237645ac066814d02ea1cc43f2831c91bb02d490c45d78c5614f42eb93c901ee04b42c847e79b5a471c4bc45d78c2218ac2eb80d31ad90f4e31588dd07a6034c06888c9016a09221e9c62b11ba06443f380b511920f4a5afc0e1149d06461f8819104592a56aa48c6093270c1c5f7497592ea2a521e9d14f07a6264c6b64b4f89aa384a58ec62b08f2167c2d285f529fa1b5437f4b0387d24a3a525c6290e7a1d945254a03940628f257cc6b10b4d2bde846910e95eb0facb874ab787d6186c3494437880610da52cc02d2711293e30c9430949b168451e4a4b85e60e12522d1bb2476290639c8bba8b4707242d14a3b8c521cf251bd1bb169d28ce93685a89463131c26580470d9611a24eec2bb13ba0aca516c2bb27aa0aca515c2b70d7247a2512ceb11ec204546f14a21a376328250fc9110af12876252933e943718a444891d12cb128661ee8a032c8e16aa50ac20d142336642644a0fa3fa169a0eec1dd1b8a374c0f98dda941b413450590fb0e124402505c7050e1e43f2406c21d1019281e773902103ca3c4a501d60b07b927fe25784a31c3927ee07889bc849f18ac0e1824e92f725ec89e49e593f627945e449fb81ca039c5d444c5898a010426548db91b618bc3d3862f0a5e27347d4479b88921e6a4fcc53d0b4e01cc95549f5aa0e02a49fa49f18bb23a6a4f7c3f707f2316a4f6c6b10b5927ae31d85c3170d27a630c84d10a1213f2275d4110b8613aa089c5ff0225279e2ff85f916f127960718c6493c316ac2d381c726111f6e99b81c30c561f6c94b49dd8d161b324ebc45d09912756020804b0409274e02581a093a30f8c33b49cd8a26147455149cb87ca13924e2c4cb098e1a2423449c3a3d6401a4e0c3fb2c0526fe30c96aa937b186cb3649ab8daa269605f84d68a7726ac29d89a4936f0ae49d284c8935714ec4d549b38c362f624d8c62f131d26ae1cf839b15e92696581839d190d267e39d8739192d26662f19374932b1b6402f4991a9ee4a0c1e1455f8e72157a127c411049d25be4b796291321264e2f280c293234aa40cf498d9142212cb014981838e26022f8c3e10be218e24c5c5cf0b862c6a4c2c62b0822453c90c81cd041d260e28a851f19ad176e2e185da8a9b13442a684e8930306f401145db8a3a17ec39c86e32476232c46688cf10f2219443a86330bb617642769497273125fe06295a692fb008c04994c692f31864284949092ef1864284808092eb142454b438f871e3ce24b9c06f004525c69fa92aa92df004c003819e92d72c8467f8b2492d30e7c1cd8afe8213039408449678b8630fa4a5c72702b61522489c8a1109658c21e0c6f92d55045e54081170782252c48989638602243a489c30918451f66b13812687831f641e0894b022e0c34487c7a52c710f0648787d91296045c54083c10c4a10f43d294b90de20faca178c7917ba328c071961d1eca3ad467a93310e990f063ec894b0782045a487cb4b129652c43ec43c1880e189c21e83c128491f664a5811715021f644898c228fb3308c48794230fb22e1466294bd07ee258c65147d9a8461f641fb8c168fb30f94a11896716de4f5c1ca87d892cf52f44b18c0885cb0fac30586e305ca4f5a4b2c3952479258ea228c3492bf1cec39c8cac923b0fe448e466d8c3619b24acd4a30be925563da883a92a7234c3fb95888f83186c3e08d5e92972a044a5852f0dda250c7d0494f8cc2199cb0b494b8a4e33e24a1c6e31869045e08b8ae09277032c49d491387ca2e8c1fd8309083e21048a2950f1875045e4898a8106120f9408b93d7186925060ed89f302a622da49fc15f0045045e1cf96788063045c01848b3822e22ca329c1170ca509d608b82748f63045c3d84005822e00123d4c1170f5120ee08b883a914b045c45248a3822e228a3dac1170f691eb608b87ac926f11742bd48ad81ce1be44564913926e244a03ec07d2b511e6637195b6828f051c3cc493d8c42039450e48ad8dc61484183914b0e320eec1db88ac927744fc6d44937823e52c46114933897a15d2498c1eb1e1124b62e58739124f43c495690f492474ea490a88b692430fc4206411f823e) (q (ReplayFast.packedGroup 6 0x53400e83bb88020d2c4de87c101e22a8a0a6c01d17e617f400e8adb029e00740a68c31173a173c28986191aae0384203862f0df20f0c189863711321eec44b88c7112a207421c87390d261e241dd83b707be0b8c219870f07161e1a21cd14314410f0ea798d651aae101c3159219039a23245d98a5902663e720a6c401029a58444fd8b16829b100436f85cf1cd25baca6c889719820694463876502990dce2898bd8832f312c9b78b56829b005ca5b8c9e803b147400e401f818a594a00ec01f003a29c456895fb0dc62cecb768897118e52dc91d8beb0e5e1ce45fb81950785007e0a7801d004a1bb42fd87c1003e02d4b67862b0ac2051e2e785c315bd02d63718fac803f007cafd85cf155d007e31d88971136231c00f88b1060e1b8c38e923b0ef2026e1d69088804b1bb4b0d8d590bf6295cb76889710c6231c91d8907296e1ce452f8a7314fe14f4308823512fe28f200fc8c70fda56eca5b8b3c803b053c01283ef003a2ea45c984070c56355c079921907a60dcc05a81cd01a65c3487f801f02661bb40a3401f829e00945d4801d07de2e4c203862b2432355c07980b501a65c3402482330bc653cc21c8d651306026c2438145056e12dc2d38ad10f22173c7ac8f9d1bb63d147d7812d003e39da012c14f175200740a68581004a25e42e784072286261a0a6cb2907d61cf200ec01d004b0c4c0a7401d9306053c27d802507de0074203862b1aae03cc90c963b06e60f6407080b50136034c6b282332e1a05142f18db7056e12dc2d3879110d62f3200ec14f004a0fbc10c8ba913060534b3a853d03021844b2986ed0dc6034c1ad8fa123be11ec3148a3d1d5a28cc914801c829b053c01284fb175210240a6863b112e231c2fd86e3228629120a6c409043214f43089653143628f40689211179900965d48983029e00940a68d5701c2173c0cb886b8c26262a0cbc4070c5648646ab80f3016a11742fd8197119e21d431c861915b9065e203862b2432355c07980b5296e1b8c483923b15661cbc0cb46138c322c1c37c8895239a26fa0cbc1970af505362c085cf155a053451b402589f62ea44c18487021a053c2c0862f0c521024435821b1aae03cc6b29219016a009404d8a590c262c747a28ddb10ae3e3a52cc09b021a152c29e845d1f3a3ed47a28ddb1efe2f343c88a590b4e12dc7d5486b8c76225c46392e3175913ee5d4814f29e618a451d87650de213ec4738bc089f759d429e85a7146e11ac30c84d1160e21ac27d4bc1829e53cc5d4863b112e231c9bf8bad975a4f5a5d4cba90bf6186c31c8897118e2f042e789d1190e170c9648af09783053c1898ba90bf6186c31c8895228a053c5e092e30c36321c91188ef1889321e4778ae49783053c5d48a3b0de21d9431485fb0c3618e444a91cd04262f0426884fb08d64d5c29985a6978323bc9bf8c4c9753053c1898409228617ec30d8639112a45149108897118e2ea251bc5cf159125e64bc8aee930f18ec44b88c70bf6261c51b4bb9a3762ee25d6c3eb190d2ea6a5b8c04930f2b444c38bea93072eb45e0862f0c52260c0a78ba9192e1e444fc853d1929325e189853d081228ec50d852b05ad325698485a6990f0fa459542d79eae3e8c16b8f4298ab241c5574be1872e2e5a5e6cf591e8a0b5c7d74bcb8bf6241c51b4bc18c5e2ece2958f9c975f0c4c8a14bad8c5e14ac7d44ba98b9e17345754a339466169a21cc40708712c5630c8b069307173c2e685c3162910e67d484390266355a49cc301028107960f2893892eb260c4ba48f387fe23ca3ccc6070f312e1e2ff8ea0960f17ecb734a0b8a4e2c1a4c9c309132527363888a0a8697149c4e6433d86960cf25b7c5b129e9155e2e585568acb100c2b24b5f8b6e346a58dc40b20352c3e1f18f0c960f186c9584ac387f634aa4a8c3971d4d23ee252895091eb0fe41fb8c588fcb4b2456546718b9e0e7c1fd82438bfa23ea0a7c7e5029e23d45ec867118ea2c5c1cf861b060a090c210876510822124314914510ea44d474d81a5255633ba47dc3e51311053e3f28671029e18bc47d8c75162e173c1cf83f923120f943d392c10e1a398247dc7e50ce2053c47d9610949f0f942fe87b691f7186447d83b707f20fdc62c86930fe231da47dc5fd0c320f943dbc5cf0f6d23d6289814e907b17fc1f189888fcb14740a747b9872623d2372c16924a11b7e07888fa8ce3053c1dec5130a3a335a18ec6e32c7d0b7e2ff85fb16ad0b466d48d2f019a032436f86e512a9053e1de82df029e2b441fd8b06829f17f41de82df029e186c31c88a1109619c20a7c3bd05be16041fd861b0c7222548a2823d1142212c44b88c72cde03bc109973107ca1e34471895d05a220f4398814e8487186c18282450486330216fc3bd063a0b7c5d687b9158d0b7e1de831d05be0f9439ed70f0c322eba2e2c6390c7618642e28bde8b070c14019c6e300650b7e1de8629063a16042c1873d0fca1bc41af87b90bf618e444d88b1112a473440e83f915921344a2484fb060a19dc36383bb23360b7a2c1c5830fcb18643dc8ac88b0717ec3dc86391142212c2c18ac2877b0c742fe83bd15d22ea430d8639112a451491189b118a91f8630d85fd0c7222548a28ad7244630322a7c7e100090ef64d885fd063a236c31c8895228a1f945279223178e2f242688639112e) (ReplayFast.packedGroup 6 0x225c46387fd2aae0edc3c786a7121921ae5ee88e919451ff63538bb68cbb18646784125803e2d142fe824b003e049461a86970c2e1ff444c87bb112e231c3178d2f183a0e7c32e87a725821d5438796628ffb17f4125801f024a30d434b8895228a3074b448b9c8cbb173c1cf87fc824b17f4125801f0cba04945a2831f07420fb4b5b8696824b17f4125801f0cba1a5c44b87ed024919762fe8b8519e2173ca8086190c6e1974651424d87fe1d6412648638d4e2d82414c0432d99042e404888d01e6042c2c880870796034c1ad825b28810cde99f83368dbf0e4c1b846978c2e53ea336c9931a0d184e9648bf681370e8ca37401f803e17ec125809b0c2e16ec31b8539912e231c18e409b9876186404d411187ee1a5cb80401f8222007a26ec62d082a556a237c24b022d0446376810d0a3e18bc08842d1876e369a05ac0c50b21007e125801f016a184c61185bb05a20fc4316841514ee307c99b95b50a1203cc12e822d025a3e72168c5fb0c2e16ec31b8897118e1fb444a887f239a26bc5a082111a5e45fc6d4892909ba058c9ab8c1f0a7219b416888290b310b46238846f05a119b60d2858d264a03844f44613816a092c61185fb0c2e260c5cc4551a742262a05ac5510b761bb405a457d88120c34177892e8aa3007c125967d1501007e1258551003e308c30b84fa803f092c00f862d0ac21bb459080b4803f184c2fd86170b7618dc44b88c710c6261c2be86e3003e2ee2309c24b0cda497444b88c710d515462fd824b0aa22a0430b85bb0c6e225c3f686de8aa324d42fd824b2e724cdc07085510c2e16ec31b88970fda231c4b7897e8aa34cdc07097390c26154461d473386261cca4b7d36f121a34ba49ac24b12de24d430d925d112e231c4838b4a92ff225444b91cd118e25fc5e5498babce53f24b7c5fb0c2e260c4b7497fac3e0f045b1496f8bf616ec30b8637112e231c5d646138bf61fb4463896f0c2625fa49acb37177a24d45d649878c2e17ec4c1d557076e5c3a4bfc90716b925e612d92ba92df2e249b78ca892071ad44844141858a0502480c3d7079a0d5a473c31311cd21aea5b8c0890b71004aab424b8496009456d47eb8c3226ca3bcc53d14791b161f08c02849700943bc86c504951f861fb83fb17851de600e802518391b1600e89b0878717f4b758cb483cb0f8c2ff861b07f60f0c31b898903ca536221cc51317010dce1f18b44849730c46088619029f0fdc527401d804a2b6c00e814f0d4618bc1a5852f0b9e3e720a7c025173a00940a7861b0696092c0a7834b003a186cb768895228a1014362414f804a053c2898c30829f00740a78025173a186c21c824b8b9e18ec44a91450ef1053e12585cf004a0dcc2fe96eb0fc2173c01285fd06e6186c31b8897118e144c5c0919d029e327a125c025173a009430d85fd0c72225444b914524463044125814f87420fb40a7424b918e17f412591bb16c1092e1258c028fc3144c66047959cd6225a3bccb9d2446304239eca6526de2a2a092c1251689053e4638b45296e240c6014025829e00941a5471d87ee1bca22fc45f01421b2c264414f804a053a36fca5f26de29ca361c9ab0d86135a012c0250c56256c00e4551912e2c5204dc3e52e1d009604d8025157d007e00f938c8137026c281c51d029f18bc37681118dc65a1a04dc025013658442fd861b0c72225c463831d15ad026eb08861b003a17ec31c8897118e31541f78503029d023e46f8ad4804b023c012809b0a3e271c5cc409b811e009428f85fb2d9e5bb444a8897239a218c463811117c21bb4371809b0aa1044628f8a3b0de22e7c3718795137e04449c6408f804a186c2fd851f0c72226c4588897118e023c30d85fb0a3e18e444a914524461b8c50580e51825023e28f85fb0eca28ec37886ed0dc61c547e1876b0f110096047834b011e0092362d225061a24022a8d1bb172905062059258811f17ec2a8808f0a3a18ec31c8619146d023e450884b011e05042a893ad172d023e047855117311b0e16382f68b8b03d407c80228aa317ec30d8e75112e231c2fd831d0282023c28e87e089f723bc5ff44ed88a651621e1c3e307862e1c69487eb03da4eda1e1d13707c62e1c0f98d28828326c4047c3c309f6007428185512cea18bc202831107b20fbc10c85fb0a3a1b8c2e2861909a218cc44b886309da0314b8692d7058a097407c81410276023c2954551803a0f0c27d850307de59d42fd851d0dc6171430c85510c6517162ed8bde8afb17ec28e86e30b8a154644b88c7148913ee00e83c307de17ec21c84fb259215440a396ea8aa3176c60a44fb803a0f0c21c84fb0b9e17ecb758bfc8a070c4410c853d0c22594c0c08a3d01a20a1407c921105f113ee30d88ee88730c44473418187de594c0c0835a8787007418883c3112a225c8a288c7296e241c5938b3d0c36488c9bf8b3e8787173c28e863a870f4fcc8dd414f8bb62b7a0a6d2c917b501f621683dc803b00745f985fd00f904969b78c0280fb007456d814f003a05341e1834b0c5e14bc1c3862b080e086c03e95cd0ac2557ca8b94f32e1a02f44b792d71ed60e5c608407d869616046188a7b01ce186431c889b11621f5c44b88c7112a47344dd8b45060e1be403e871b0d8615448b581250a061b142be86dd0e62216c41d4387820e2f641c38a6c8787)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x567c08b46778a2619da4fac305162d19d62dc81168b375774933411f823e0c141f285fd07f2107c42488750cea5b5408b846f0b3629fa237c5fd2daa11ba08fc11f06060fe41f2841f109221d42fe811d0cea30e418183f907ca107c42488750bfa5b5408b859b838618ac95589f50b35047e18183f90c5e092c08f86170bfa0f942dc921c963b550ca534b178bfe3aba0a7c21b257e053c1ee4375880e086c1ba8379085a0f749d094fc94470fec5114a378436105406f92c1266e28dc95d4ad5880250ea4a8d4cf03122542559c3db05ed24fe04b8201127d29b611e823f01d703ac02d84468ca3180c3284a0193fe280252cc00b000e077a527c133266d29161f983dc946f4e846c549f7862627da4ffca3713fe0b0251bc49d095212ac7104a219f5a377c0f88edc94273b6c76781eb1b89282e71e968f092e38b2500d6d11c7527ee02584648ea34ee45e2875093ef58d4376805292d70024698412b82564cda133c1e112d509260dd89b082bf09642f185e1243209241e880f71192099c0af49c7873e48fa4d9c32502fa51024d8c0a322d926bea778073098d25362de9404834f069c1cb894c92d717044b548ff87ee23fa4cdc50f2ae11d7e9dc875e9317028c102498787560e1213ec39f04f9260e28c93be87730ee4a27497f89a232024b7c0f3014605ec10148a5874a229241dc30f107525560c2822e92a3071410143c1878247bcb0f493587ce5832497c3b12265246e1c6962091fb1e9c45d48e987f6461a46ec08b004522ee31684151a9d22968b0831f22ee061c1f895db1da9223631080f10781218e051830f027508e60708239040921361cd923c8fa31eb43e8417b82f6062c011483b875658223fec39511e51ede29a85b50f95095e3c3858b0f01095612a825710711e6655681b515691d8e34193688e7b4ff421e94250f4a1ad49dc876906265aca38ec60720e1157e29a855e8ca314d432840878a7a1834313884d2af603f44c2808722ea164238ac61d1b5a4714a40469f935653f234ec61d299919e61f28799107e4f5a338c5190d8e1c5232ec0dd027917761828ad68b7718ac46e45798c1a15e22a8c3cd058a54aa206c3f1276205fc1ad8232824304843d143c3861e36ca165c02123423ec43b88fba858342ac87784a51c7907deb588a3f2c1d053635b91eb05f1020e0418ae282231bbc7e0408395b6020c37687a516e1020e571808315b5023e0a488b281072b5c041808f029a04440fb83f915a105361fd814d03ef181c3719187060a2b420a6c3fb0c0e0f949eb88c5228a255c569828307462b74b5086212b25023e56b83e5011e4f5a088d3fd157d023e468884b011d020e0418ada8217212c47140838106042c52b83e527ae234442588cf0fe650cc1848aaf157e1084206839b07e22b4a085ca570e3a2b52041c3fb0de6295a03dc01f005201ec317824b023e042c2fe86971142212c60893ad183901ee12580290216020c03d93372576338c77b800f13e65c3203dc01f168a007c08580290c5e092c08f8c11072e17f434b8897118e45ac69786790fda45fc0b18da9005e06ac44c87bb0fd2225441885bb03f2586c3ac87312cc6031c03d86dd06e21a7c4dd89548107007c085862f049600a408f888d03b203b460883ad072e3bea014c0ed0216007c1258029029a020c08884150c5a4aec99b97392b6a338c77b8e8b029f154416541118bfa0b02041ccc519b648ac48d4029821a042c00f824b029a053c1e18397035617f434b88a1109622643dd87e9112e231c44a887f106216ec30b81f703f200a44a881110eb22dd450985992cc60dc469787310e6e020a1e1c01f02163042160c5bb0c2e0f0c1f287e10f6d053e6628b8519b6173c1cb83f70cba20f20a6d67d01d9020e35580630936020c3e286dd114903b600f80ed029a092c08b810b0c2e23a4353814f191505360a687fd0c5a1584338414d803e03b4085824b0c5e047c2fe8697112e1fb439e85fd0d2e22643dd87e9112e231c3f6889510fe20c440e85bb0c2e218c9268c8b13ee06ac1cb87590ec625446978da903f20dc42cc816302ce19e439880c70236043c03d86ab0f6a369441d83fd058103b6085824b0ffa03b495d8ce3029916563ac88ba832f0b2c9a6898a829b4cdc31684150216092c3388611140226ac4c584d681db1ff4316810b003e092c2fe810d029a185c2dd8697112a225c44c91cd106221fc3f688c70fd21eec431936f191606ac3b18759072e254469781f902ce058c1b885950b32598c33c87310936256c2ee869d249e065c28986f90a0203b436e8274911b06ac0d48bc287870f0c5e3414d91fa2e12092c0b901b1042e092814d0216092c4468191022e16ec317892e83234aec404933703960d6c0c888c882172234125862f0216045c2dd892f8f4e0d2cb9148e98d4e324a085c14d024a042c338488d829a18b40928219266e0fbc2b08671063e0e842b280bd133625e2338c24b003e173c2fe86ef1f62257c34b8897118e1ce4510414d911a1ff4092801f0fd619c45e383e50d260532338c01f0ffa1fac125888d024a19c496485fd2aae0edc1fd869319b119c63388cda911b007c5ce801f024a1ff41d0888d11d222548a2911b0802185c1f8857d17e523a62fe8696911b092c2e7894310d71bb47d647fd8496007c43585fd0d2e) (ReplayFast.packedGroup 6 0x50821a0c6170b022c846a1403387da10da014c7e51559009600f86170e42007401480250bba2b5c1fc83e5083e21048a28abf0426523411e83f907ca107c424887516de210c3f685fd13b2023c55740258bfa216c0124029868217740198ad700524b2456f40298b6200a21a0c0330bfa216a019cabf0bfa009644d86971142212c8ae8b98803f007401980251746186c1dd801f0dda045c28e925d112e231c371890708123e845a59141026e529a00fc01f15c1009639083bb0bf6278c3e0861b006610240128baf0682586c4638d2f14bd278e01983bb003a0094b3e8b272bf629a2012c033077600941d789e30a050eee019967d0775278e9b98187294e0344069835b1302022c10143bb93c61c842fe83ba93eb023c11e41478802186c2fe81471a1218dc0788897168e2b74b4d8c3893c700745ce48dd812e23724cec4570415137659384dd174125ee03d8b18929b170c61c490ba3a228ca46cc3eb0c363424a6c863710e321c404748b387d61a4a3e0c51f0f8122a62e18a7e8c27186c2fe94db0c6e03c444b952d1871177e05b80228ae7170c5d043438bfe17e459a41e58b862de2074c07b162100ce39080330c2622a42ef84010c36091418288b311b217fc0f283e30ae60d0c20f851d1082210c8a287ed047e44d4b5a80e901de052401785c302ea1f7c51787a891b30c140c8973091670c1401445df8c361c842ef85ff12f60facb878cd68bbf177c5bb4513a442144ca6f4033803a1c8430988a911660fe418288d9023e00cc5ec48d980662cc2459cb2d07d62f1c46d970e915318bc45487a70dda250c7e2460990961822454c6910495226e1828b988e4303b45f544eb8a3e13620d8c3ff0c3617f431b94d91a12225c0d887ed088e02bc6d441ad830e2364a5340ed835a59f400e80ed035a2e4c30d83af07da17f40f084eb0a964a1c59d899d14e20fac2938639112a225c8a287ed23ee0c7c5f683ff0e42023c11f44eb97ee29c4293889b09d62cea44dc3ed0bb62fca279c8a92a4d023e02d808f044906b600e80ed1216184c5c9861b0bfa13cc2dc85cd0b8625341fd83e51d4a08f411f970f034a226c0c781ad074a19ac63641ad83c2016c1f28b5718b2278cb8081ad10861fb4459489b99061ebc44d8c7c929b2d4c1f5970f18c513ce086861b0bfa18dc44b87ed17de2cec4ce83e529b613cc113805b126f02bc223490b9726186c8b08bef07ca1a4c5fb48eb82f60832454c6290a7a4dcc10c86910c2208d4a64834d0bea1174454489b8a2617342e18c6718ba31c45ad83fb072a02941f19707060239ca222c3e50d2500a62fe88ea803b111444d92bb266e03cc12c8029003a27d4623925f18a255746228759034a03842dc8c4d0c32144c2fe8633112a225c44c887f2baa231c3dd9481129a242c6278c490e5e063449b49f5a0b2160a44dc029003a11145f58bef1136274653895fb17e5226e2039141075e0fb410d955d266e18d46b283dd16764b240c394a7163a5c7495392a52bda0ae2222c01d01db03b412585fd00f62bb457983832c221364222863315e2225c96488c713a103b6572801f1895007600e80ed266e0384acf8c050a2618642fe8c0318121be44df85b92e110b8633095f884f309e4170472b8e560ca23f3c0cb180503b600e8ad3003a03b233bc73916c9039e20383d8803b007433b80e689c7138c99d94fc8cef0ec420a9337257603cc12c862d2b6a05ec04b820c8c6b4cdc31684152a264e8489c94fc81cf0074acf89f5022e10548a092bb034a4cdc07083012aba18b4ab080e70b7218bcb548531153a3e72073c5b90bfa185c3f380e714ea1d6433b86330a262ac455340e78bfa185c2938635113622c456886f901ce1c6c3b5950495a313ac61c47e78bfa185c52f8527167e18cc44a887f0eb252043f386f9187127d600e866d062a567c08b862f0f4e16e482e401d805227d400e4ab1acbe50424fac07b082a2ebc56b496f875a0d5a48ac26f2d31137629384ea803b184c316841504364cdc00e92bb2b6a1374b14856503b5039e44a887f1b6a039c61c47e790fe57546da8c388cef225443f8db514fd039e28a80e72ba9184e317866d2a290476a088b08805300a45f584170c5e23f401480ed023a2bea237c39508dd173e1ca8c8a823f18641f185ff0ced04762778afc8053047401485cf0fce047c30982df16ae2d441fb83952b3e4cdc95d8b5d16b203840d286170b721d642848633112a226445088312baa1eec42596d88fcf173c03d8aed15624b2457887e715dd173e2ff85cf0c26567c48a88a1109613e45f64915adaa31e458a8c7e8b9f01ec56845838c5e23f2222c5cf0b722bca21cd3b9135656b2014c0290239064628e8438805300a4317841711f900a6125802900f6105c31787a701be1bc40c884450c2e053a222c24b088a2c620c8c07b04960fe42dc85831631053e1fc89f480534cdc079862d082a56d40148aaf0322097431684152b6a4aec77b8ecd266e0fc4964966b029e5562404c5b90b862e32309d4ed074a0704404896e888b147422243838c2e24520afc3a30705047e8bb94a701a603440af411d823e2fac08e811f14e1047608f811d07ca2fd430c86930c25047659d83e517ea047444b87ed1b4e2fca237c7591b1d047e08f8a73060611bc450884b22b911be2fe846f2daa)) (q (ReplayFast.packedGroup 6 0xcac048801f0b0200741a78be5232a225c463941117410d3e195809101da10042ff801f0b02093c68480f1069e184c60f434f84420cac048801f0b02093c3f288970fda03b420085ff29b2069408e8a2704130ebc10341b188021604127966929b206d453a4091841204740d8809122c22c9c1a7811d078608240488b9f06ae18641f19667172e57f44248875160e2e721e1c34f082e06c408e96a90c5e1e9c275434f84121a4211acb27250e2e62113c0a32a0d083e46288cf228a1fcc11e808fa28a084c11f8255011d082608e81b1041e523c0c783b10146089c1ab823507f6186c1a79135034a08221abc30f07620c7c14196010516592401180f5058a0f0a11acc0d049a308a113c11d041e028c1d881b10c36063c1138209034a08d41fd9135069f45144e54235823a083ca4782350c3617f4191c3bd0c7108d630d8895228a44d411e83ff1819083e0d8820f064608d422243238646225211ac235023a18440c7853d09e50c8e8a2811d0362083c0a0861b06460fec89a81a5069e045c9f48a750bfa24121a7c2350c220ec40c7853d041202a4a934323823a06c41078141250e29dc2fe834e841f0c8c08e81b1012218bc1ab87a7041e11163fd811686af06c41ab811c841f1bb41074323823a06c43178323082e1e9c1abd6a909d50c8e44b87ed112a451408e83b10c360c8c1f6857d112e1fb419186ed112a45140d88091023a083c08b93e9167e29d4add8c1086472d0453b95bb1839083e1d8818f07da1a5c10784452b1e0d5cb64826f064608ec4ca4445861a104c3a387450476017c17b94070db20a148fd420f89b21d1448041b1823a06c422286bd082e083c048862f0f4e06b41d896671ef1111608e81b1030e0fc41d884450ae51bf65d096672ce515ce048820f0ae62f9437e86bc8ae71af41078091023a089c37e820f012215ca0a0c3b107e20c7cb0081410516503401146fd94d2599c21f46bd841e1a4604895111731083e08e81b1041e1af412785fd129a1a44b8188a88d7b083ca888798841f083c20b86bd0c3606c408e862f0bfa1e9c31b8895112e451446388a50dc24fa46d68c3e8dc336b460a4445863e576c58d420f8d7a04740d883f1088a186c2fe8637112e231c44a887f228a047408b820f0762544437e8c208d7b1af420b8629023a104c30d81b10c5e17f43d3863729861e7c44b86fb118e1124acc872f076209bca6846bd823a1ebc30d81b107e217f431b8895112e4514463820f088b523c61085db1839083ea88820e835b0e940d6424f8b72259a113c40b11ad06c604881b117420244370809111662c9a0d8c61b049e04740d88a5f1692523c2228b408363093c2fe81b1044e0fec1f5861b065604740f0894d156e2724752913d226a21c411f422787f60fac30d82130c6e536ca6c889700b61fb44ec8937044d06c6127811d036222a4a47879883630fac30d824f0bfa047431b88970fda231c112878d02c21cbc0d8948f0d7906c64728a7703624f7453a44dd8152082a127c7c109ba04342fe811d0b72216c08b8405049e235e1418a088f8317f426e861b0c6e225c46387c1169250541db93b3168d1f06195811d11ae13742fe861b0c6e22548a28897118e0fb41d881e10f820ffc30d8637112e084c1f5869313b223623e0c61b0afa1f02475cb2707d61b8434948d791ae17f430d8637112e231c35e83e502261a4c5a448d781221b842fe8637112e231c5d09411164d1bf618f8b1b0dfa470242dc79902261fde2e18b488fcb46545b78b48849f1f941ff824f12991f962e18c148f833054a088b3e8d7b3084a088b4089bb024426e4547ad4e2e721a7cc0d12a6307a127c51501ca26f2107cc1f14ee4eccac483b7282a32e20a0c21f0281024699b811d069e024404e824e81230d3c5f3811d01fa05ec31795112ace18b4208964d17c60274a8f8259041e02442a391cb0ed20d6448082a30d790d3e08e83b1023a4cdc07fc0fd01fe23aa19fc34f067d093e9b9824e812355f412c80230122541a3ccc5c318411d8656585b115991bf60d289ce8dc318645cf431da27a2f7a08ec07b0bfa1b84b6a8897118e047456b831d15b51b8603d824b15c11a5e37e8761089918c692595e88be71b8ca4545d58bfe17ec55c41f7ad6207dc51f8a3513f914c624a90da89d718bc2988a9d1f510bee16382fa89b30f5c48a83da80ef0a1404a8076886f1b24365805e8777415c1dd87050e12442a1ddd1150e1e44321a0c26d0dc2112a0bbc7552939051e31695cc823b0caca888016805301cc271402584ba08b200bc01f0bfa005c3fb96d4802f1c8400f802500f6047400e80170052051c2a5840124422aec49584ea802f239c1d0831f07da185c1dd8895112e451400b81770802559411e948d11ae294c0d985f282ef47dc556401787420c7c1f68219002e4d1411a94370249005e1d0831f07da185c2c08b210682225444b914510ee10dc2009565047a17f452e81a50abe005c0b095da823b01ec01283ed003e1c8400e85fd0052100408e854b25921a5c0da8176823b17f42c08b21023a53640da8b090bb62c12014c617158e5c3c28e83eb09b200a2126d3e9036a451444a94212daa1754318824c8d2f247c55a84eb8b7217f446c411d8b022c841a085fd29b2225c3cc81b5118e047221bca55159613ac56343bb94b6) (q (ReplayFast.packedGroup 6 0xb6c0a483f7172e3a5c2dc8ba28293053c5cf898d2279016e0f28149037e016c2ff85fb05be144c5c0405b87f6186c2a581e129b618dca6c889711421fb4425960300b506fe0a78441003e053c5ca83e1173a2e4c28e83f9098105260f2801f048a05242ff85fb16c205640c8863a8293091430d8637112e1fb41fd94d9034a536c2a581e10c5e052402d851d07c206fcb838989226e5ad409fc30107160584062866b0a56028c09f4245829e091416dc5ff0bf62cc2122c14f173a147429c863a82b30f841fd88951142451442591350da2056420f41498c3618dc450884b112e1fb41fd94d9034a536c0f0805b07c206fc368928b226e5ad40b780af0ab21f34018883b1351016e02d801f167a268c89b96b5005e05240ba80af0a9d0796122814f05b630844f3801f03ca0ff43f688971732186c19142db848a3084122801f13ce053c5cc861b0c6e225c3f683fd1681091616d831d0bfe0cec2278c39227a091444a88a117ee451442591350da2069441d8c1486770cec00f85c3180d0cee1f185ff07f6186c41e94d90c6e0e2c0d288970fda4c3c112431d85b61fdc18e4159834a056218ec33b0a050b6e1b6814f07ce0d0c12782db089e0c72222d13d173d0f9e00f85c317750db60a783e706d9110644d8b9287cf053c1a183e6887f30841fed5ff17fd0f9e12782db0c6e18ec28e87ea86db007c5ca433b87f6186c19d839b10790ceeb5681be85b7225c3f695ff1741093e0a78b26837f0fec30d83e1251653644c481a5071a05620d6c0c512710566078883b167d053e0ac814f24be045c317852f069606fa0acc4150c5a053c0d6824f10420564127c62d035a007c317824f088218440c491670692533c023857b0aee14fcb2b9566837f16e47ce4159837e007c1f9814f2576105410d81592b29093e00f83f30c5e1e9c51b41c1838257da0dfd2432581053e0a7955d035a06fc60b81ad029e5ce400e92bb034a4cdc07081bf048e0c5c1c8824f07fa2d2c10883e7296e23148e6883110720db416d8c35137e30ea127d739035a06fc5fc814f835a091cb9c801d2aba10fc222814f049e17f419d8617134d053e30b8b3f181a16e40a74445887e5ce4aae8bec887f5ce4279801c849f4cdc07984150c5a56d40559578837f53ac07b80f30156070c327853d0fb506b60df959f035a0f0a0dfc24f003e301a0d6c1ad257606e499b88c9030a105431695b506b65c340df8582849f06b4aae959f049e18d427581172576069499b80e1082a18b410d801f2abe10fc1f7970d07ba05540ac894e887f111421f44eb8c5e093c0d692bb03724cdc4648185082a18b4ada835b2e1a23f2222c5b10c2e00742fc84eb088a307c1f2830313de4872222c5b10c2e1112275cbf50b62185c00e84458a2a020221fc6170bf229ec2758a7c849f06b495d81a52b3e5ce408b94b30c5e559c3aa8db5110622645b741bf92b6552c07d85e10bd606fc0dc835b0332255401141ad887e11140d6925f184106b60d6824f07860072222c24f003a10fc0d68a7f16922fdc2ff83031226234c61c424f887e06b400f824f1842301c92f83c38d4e045a127c43f035a007c12781c314fe11142ff8c071872234c450884b0da20f0c60a4445887e2d22127c43f035a007c53f8c07049e224a21fc4450ae610fc2278500887f15cc21f801d089f57fc3f688970b86113a21fc573088a070c0d693370bf2165421f95ff0fda225c469894d089f27c43e5443f87c617e400f8c050c32170c227843f07ee0e2c5258bfc8b2b0f8c2be95ff0fde1fb44168843073610741df89348afb007c5394573888a497c2b98b4087871d941e14573835a297c18481ad0bf2297c281852707361084424887511a627aa281c01f167911160d68445022e2dbca5f8896888b06b44048445022d136639f84d88a03007c92f8bfe87870eaca6541adab3e06b42808c3f2b3e5ce41e14501835a5ce400e959f0d4e2e320d6d739003a58742fc959f2e7206b45a543c3803a1404aae85b90c2e140c1e18cc88a0714243e74501aaba33d466184f38b720f0a0d6c1ad2576069499b80e1003a55742d884f309d60f0c5b544f3aaba0f0c5b444eb8b6214242688633112a473443f8501237e36d2222c4450c2e007c0408b3c89b30e44b1544458a4e5b5a1e1c3910b290d3e1c89464841353f40d8d3b92aa106b630b891881e30c1459d40ed94b235bc8f080dc8123062c04f820c811f2e842ed8b9c803f06b4076832b0122007404785fd164e023c1958091003a007cb6a8897118e241c5ce408f8656024400f85b9011d03b68b0811c811f17f40d6811d22c20cac048801f0c2e18dc44b87ed01da1004a6c88951a1203c40d6854b08020cac08e81e1168e0fac04741ad8656024400f86170b020074076811d069e06c45f285fd0c6e22844258b2704122e641fc915d2ce206b437e4209acfa0cac048801d0362140c5ce41b18656024400f85fd0b7206c4104832b012203b4200834f003e185c08e863729b2225c0da88c7078606b43708c0c87872d246d68b4083630cac048801f0b0217f433a832b023a0244076801f041206c41d2831f069e59a452f8a7726f61cbc4a442098656024400f85b9065604742fe809101da10041a7801f0c2e18dca6c8897034a21dc1048161030e157c5a441b1836217e41268c14869f) (ReplayFast.packedGroup 6 0x306218ec31d07f20e1218ec017024e0cac10c955d257610540dc831d110e0fbc22086352c6a1bb41ee96470eb23f0a220c017198e22b4665431d802e557454d8a930eb24a1c1c8831d29822aaa1c1d2bb0372105499b860f0c4e0864aaf9517299e02fc2fa94a3129e1522042c4870109049e1c1812709ca2e4c184844089d71eec260c5bd2b1911061fc80350787181c5ce412789ca0e0c1fd861f0786183c1f484c10312533c93e8309018a141420f8841108e45143eb823d0882049a260c4e507060fec30f83e912ae1304ac2860718ed13965348383082e19b41fd961b22f513061cd84170cda52921e1c01707064b741c2c017082e1e9ca848a89060a00d43038aa487070e0ca588bef070652c45cc838329620e1407183c3299e0c5433686ed24e23aec238c6e318390f0e1c280e30656267c377866d062a3af21c2c383296229da1c1c017070631ac5d892870426187c64285352852180c462882712fe31ea1c1c01704962e9419595090f4e4a1c377873b01c6041c75843438b6a0ef218ec01705df46eca14860719ed092e00b8a828487187cac2407b802e542454d405b90861ee200fc8c72e6d005e00b805b00f6007a02dc05b04960f0a00fc01f00b62b4a0ebc87711721dfa095c6b30709019e03381d6823f26ac2fa411d94b22752074d2e508fe0206037813a803b134434e886109d9005e02d807b0496005c30d801d068604744778afe803b016c08e807b0d4e2b4a00bc05b002e01ec1258acd0c2e2b1c08e88ef1581005eb9c80e9002e18b42b08080802f016c03d801704960e0c00e88ef068503a602d811d049601ec08f973900f6016c00b80e900b601ec00b824b07c2090c1c1831d02560fe42ee921e823f2b1c566811f158103a6586811f01d104ae4778aec81ef4cdc09580f301ee1642040c05b010201ec00b824b15961d841778ac681035ce402d807b0496005c0408ae085df25dc564408180f60c741258383010216c456f408181022b7a00ec05b00f60c74125838305de269a00bc017003a2b02006d4c30df600320e1c1c30409096612c8d88889f1e442d544458f222782220c07928a903a612580e8887f18044c143fd88164c5a1f3c61d13350ef6301855e86db180ca32434f8c424c4a047c011011d0d2e1f0891a8687092c4bd433b8c0a534a191c3e1109904be184812e863b584404142ef80f6175216fc61b2b01090e2fe808283331c8462940178656005a0aec15d0e5501ee0f0807a82b3104c17741498c222642047c0190331016e0a4861b011e016c943801f02b22bd44778b3c82b3052430d808f00b64a1c121801f180646ec467887502b1090e2ff85fb1689064629f874a829f024c8a98022822747fc98a40c9ac6e3f0a047c01f011e301c2fe91bb119e21d489e8c38811f170c0a7808f0c3603241a580808193023c30d814f003e29cc0648693112a225c1db9145118e543c089414f8486023c0a7961d011e186c3fb81910101053e30d801f11662cf2047c05b029e0b7c1f7808e85bf053c47542dba376329a0dfc1bf1769093e4ce820c849b0ecca36424582e60d3a121c05b040f102445a41bf965e58745ea413f82a6077a02dc14f003e04fc60e8b9917fe17ec30d805b14ee147c0df405b848604fc02d82450b72173461182071835091609f801f17fe52dc4678875029e2e6430d8c1d0bf651c2121c13f003e18bc377899f0f4e3f3209fc24d027e052430d85fb048609141fd898c848717ec09f82430291093609f814907f6007c53d8c032c0621048a2950f1861091658a86390a3e29f2121c01f14e65c0c602413f8292016c4ae801f07ca0fec30d869309ca301c8a2818925be44d40d2813f181209342dc8bfd048607941c5835b011625420a4c14f003e2e745ca94b7119e21d40a4420783124e4409f92df08ba03444c0419b839245b209fc1890a7a08c496f8207040a0f2c068808b127d047e30b85fb0a3a269a064c01f0191044e60294291871025e2e2886280b7044c2ff8211012e016c070814f003e236c08f83bd137a18e4b5283ff112a225c8e687ed183e10fc60e8c0d09a227a474b87dd0b1a308a08fc097027d044e5a080978336047c30d805b01c20fec11f91451082044c04b801f2c0629ca08fc14f012e066c2ff811f109221d4222411f829e29a4184801f2c622e5204bc19b00b6025c30d80e107f608fc8a288410bfe59bc00f96031806142460240c99d36301a04bc19b00b6053c00f8b95023e04342ff80e1029e078416680f501f22e7c89e8895112e22848e687ed109644dcb5a95ff0da205bc0b28b9d12da2e845cb89e9137e03240f286f1004628ec04b8ba3073611c46d287d107560a0c6f941e5837626ca0cdc24f0c36016c07083fb047e4514420801f2c062cf202dc14f00b609144ba88db168217fc31c88970fda29dc0f2819b1839091602d8245029e0b6c089857d07f6186c2ff834b0be10b6e2ff8a690a8e5ad43f6889711a62e7a122c24f14be149c5a3862f2a49079600f8bfe837f1e5431c4149962a2e7a02dc1490c36016c00f84fb1839052602d813f829e2e6202dc05b02920f8c2ff83fb0c3618bc0ac8895112e22848a287ed109644d489b96b51a52107c0d2813e82b3497489e8c308293186c00f8b45167a056492e411f9726047c5cf405b80b607940a7801f172a)))) (q (q (ReplayFast.packedGroup 6 0x187c10789068213511c59840779906294462f406d802e0bbc605403f824a045cacf8127024a045c30784f3015200fa02ac791169e1122022c73b148100fe0928117024e0ef40938045024a045c311860f020e104c10c803f00ee071c8fd8a3d0a8616843d186fb086d00fe09380450206049408b862324ce22dc307929902921bbc10c8055007e071c0fe91fb149a0cca01fc127008a040c09281170c46499c307952907be0f2c94c81490dde041c24380e103c2082c1c5806d021200fc0a083fb1a5221044219145118e0c24ac1823f0ba654bc16d41418e762e5201fc6ed09b20a846f18f351cf600fc7e04109824e22dc0b086ef0dda2ffc4cf840b1f8101b62098a3b0eca0e2202ac127008a040c09281170c46499c45b860f0c8e041c166929902921bbc376848704320784547961b0a2a05e474991231cb21e440fe912b1e4a1a6c02a936b0f86456491c8d9d08ee4064876806d23f6167205cc621021101160938125022e183c94c852d024e183c09281172532188c02281490dde01dc05c829d03fa108c15683c9079a0bd4336851303a2050451240b9824a045c02280770392049c311860f253212dc323820d030a260405c93e5079a030c26a92db0d96112205cc6ed043208a490680b9147a280c2a18797169e10da03bc1270c1e049408b9299096e188c32386ed0b5216b42f785430f221e4c3b2807727ca5ae421b4045824e01140928117077b183c2794077824a045c3118205030a086411483bc808b049c09281170c46183c94c807702921bbc02288b703fa223a205cc0d0e861392199c5030a1105e637786ed151e586c68a4149831214f49c881490962169a022c219024a045c093860f0c46191c03b804503921bbc0bc84130aa2113c10694bb0f22102c27884ed0dda3bb488583331fc1145637786ed151e586c8918fc30ee2445a227c60f024a045c10c81850452483450141798432049408b81270c1e188c03b80450392071c18a82bd03fa108c51582b7079249b43d14045a4c60114264920d0b3e28f203bc127024a045c311860f0c8e05e4102820b030a062422793e507920f3428a80772976008c1b685ef0185145633683151cbe144a227c125022e049c1028189030a188c307864702f2086411480d90172120c8b68a19082619b418a8513089e5caa289c6ef0dda2a3cb0d90648a132bdc84690910eea4492281c72f11124234888877b212513ce296929889e31dac010440b9f62102c7dd44ed8eda008226ccde31ec2046c73d44838f261d94a50444f9eb6102e3b88020858328044ff840b0582128485b440b895a5aea1e1c0172a610ef6b6080d9017228621b6c629089d05e60bc81bd04090c9e00b8a9115260db45554077838e11ec03b42bf98e231241b68c5682831cec39c814083a31bbc4cf89e51d6105061938bba824f221c00b8a910e76049408b898f15262a6c55286070a6d04960938141024a0fc48d34141824e52f4092814107e208c444382be824f049ca5881d1024e183c296927c864f0fec3798ca083a30744376890d17fe0ef419394cf018a0d3493083c3172a0fec75680e50de6327a1e1ca8d15161c74b9b43bd83a2049c988890d0dda0494209860f0aa21604a1193d30692138c0c2809f116e083402384c9053a0ab417b87911f861d645fe432783a20a2e48686ed1f5a16d460342358c4e13c20e8c1d12962049a0e8c28b024e183c19381890462533c93e83df018a14140e8823507361cec20583bd06122e5c1fb83c328cd0ef61cd861f0779102e534873b14ea45bc41988c72c361e2a11ac327024e183c93e81d10516088411a8a77181a0c5c1c8916f28a220cc07288c72376181c66b41d1824e533c0c481250b0255ec9e983490a5a4a9c271804713ae15ec0e894c8877b34a45618847034a0c243eb87d8864f049c1458327077a29fc18484e522f60fdc60a43bd87360fa4312812508de363c3aa8eab0de229d4184942f18210c9e1458c2107d2505446587bb09b2303217fc60712ad0a2e093931105160bfc092428b824e1894092840b2846183c2c082192c020a0c1d583270a9217d41de83cb079a0e04145879109050ef630793e5084602ec0c280d88707187c109865085ff062411894cf07960f34205828307560e041068791254e0bfa093c1252966005c09388871521049e09294b30e76005c3d39509154a1b8c554852f0a164faa03dc7a700f5049609294b1024e04941de8581297a311c5428383174e0feca5e86f318950ef609294b1024a16041c18125297a049c1de84ed07ca090c5ca41998b6a06646d644ed824a049ca5e8bfe877b0494a5e812714e50c0e2da8199a48e0ef2092c017024e04940cc81a315110afe00b8a9b09e62aaa092c125266e0afc2cd94a6857f005c0938c0a824b005c0938125057e4a1c62042bf802e0afa0d1c01703450afe15f81a3002e4b2455542bf802e326400b83e51522090c5df4125824e13b40938219060613ec1f78501063e1594a5382bf0249140600b8c0a8607152c10c830307e2061c18f9345074a5564333934b294d13ee00b8c2489e7005c2378a928607005c1fc8a91060654ba276c4ed002e068c5378e9d152513b600b8c8f1d3a2efa272c6e318650c7697e9219079254a2093c581024e0e0c18e44418af646c415b431d802e0c745fd4385802e) (ReplayFast.packedGroup 6 0x46ec59e41ef83b62d04084843d0de21e940f78b4b244a2cfc1ff8ff514be2d1c5a2862101ca2164a8741ef83b62d04084843d284a1ad43d2840903c208dc2c081a90b823c8c6d581d906f2423c1ce8b3d07da24244dc8733274206c42d78a5e83b70e7c47181cf9086231cb9b8b4483630c3428f830d062652c44e88b3a832f398c74181f31d1905fe6ef8e79021e3ab207dc6e317e501863718b9c80370c346b5801b00c2347cb0d40619ad2006e186801b043a0f3c10d85c501f211d400194750086575c0418d331a06078c6a2401b879e469a007c0fb001e101c3159219039a1584ada8d5729e60d841f782190aca1bb403086a307a623241ad858d003608b40a280490a5606c4243951d0afa1bbc7f49065225639647cb901880c3003c37683610aca03ec92f80830c56158420395b51aae53cc2938513072e1ce41c7806108865c341d692a7032d018610c8161064e018412e9095017a0cfa07dc36101cf1594376810d0a5e49d47d040618432097405e92d6803700f401d970c801f101c0078117024a018400d92bb19c651f200dc01b00c2003c08b8125266e4aec03582e70b72076a00dc061080e0fbc07380fb0466006c2f095b481f7073c02180fb02fe0dfa07dc0fb039f01840078117024a27cc2ae40fb801e045c09280430d1a49cc95d4061a5764cdc0078117024a073c041836106a20184b8692a701f5065e7b88ddf03de3b7207dc1dd0742099a030c1cf06a2003c08b812501060d841f7826706820972007c40707de003c2e6806104661784ae692190266039c1ba963a801f4cdc00780fb01a6034446481970b71003e20383ef045a08cc2f095cd243203cc00781851ded0186203836107de173411682330bc2459cae6921900c200f42c681448b9b034c0688978803708b411992130035099e133857d122d16e620383ef0432193420383ef0bc22034995456d8b72020a10bc56d042d170e0d1824a8b730e7c27d4341817a503a164c3410592008a2b8c26f0ae116ce4e68a0d0e161c4c89045b183fe24fa2d6c40f047652522cdc755284916561b08208802f005c96e458f802e2e3a2c6c01713ed020e00b80828b07005caa2457d802e59022b9c0172c89159600b96348abf005c65d4559802e54ca2a7c017199d14e600b8ace8a6f005c5714527802e2a4a28fc01717f5147600b8cf28a37005c6474515802e32fa289c0171555144600b8b228a1b005c6724509802e310a283c01719d9140e00b8ce689e7005c5eb44f1802e2ce2276c017177d13ae00b8bce89b3005c58944c1802e337223bc01719a9113e00b8ca48887005c5484441802e2c0221bc017195d102e00b8cb087fb005c64c43bf802e2c921dec01715790e2600b8ba48697005c61e4339802e30da19bc01718810bfe00b8b6685df005c5c542db802e31aa153c017163d0a8600b8caa8517005c55041e5802e32720e2c017185d05f6a67818903ca03440e288dd0409025e06284510aee06340be809684f3507ca8f91b321b509ae7d88f311efe09ac76d425b81fa096a114c27914c608a4532427984f22dec2888b8084f3146c2868b7c84af379c4988fb4848302dc09496148453146c2838a668413183c8bb803e823f164c3aa8533023e53f20b7c6ef217905960a2813d061e3622077c61d0a6a16cc2368592819f183c9d840b18c160f946a096cb161e466442088430e6a1d0436e86e3103a09543f6917f02ca05bc19688390162033c3e687a90f56228c07783050dee09e2075c0eb047905e663a93fd17b1049e35683fc80ef508c9fe92bb0c6a06e499b841504360f74b238208806b01bc99d401d802e049c1cd801d006a2e448ce814111a22fa44258d40806b049c00e824127fa508c48e862708aa0e6c39d82290c16467401a88cb06020c14416807718be0d2c19c860d0e9a105444880a304c205844a3817884532d74182822884830e6c5a5919d11a2212c6a08ba2845300d43038b8483a33bf42c78020803b049c00e8141002e0e6c084919d11a2212c6a08ba48213005c5a6401d824e1cec1cd8625003a467446288cb11a220c443c87bb1096385c19184c10212508c9fe92bb034a51a462e8d4918ad04261cd919d11a2212c6a0862517420e6c8ce88d110963504465882d0e760f843a685050a522f445e986e309a2581430a83bf066d0076093801d284604245a4846f167d04269fe873b073618344a3828b07f2074200ec39b02121bbc593821307f609042828529168a08a45a48b470c0e0072120c62507360fec12082a10451090630f83fb0e760e6c05286450bee46ec01a88c511960c048a287bb02860514070824104ae1b043878713099a33ec88142a18e760e6c2de86c70f0e22e446394292c3e2e0a114d67316fd042639d839b07c23dbc2948109054216f43638229168904260848b2f09d6232a150c2ff16f50a2e5aa8b570b7a1b1c114d3f32e6d0746182832322f6211c37188b11702110c5bd4141ae7223f200ec6e30039049e604801718162cf4093845528464ff40a0852908fe074437782290e7216d423790e1191a11b46444229994e313c2778ca083a314a49fe86272846115420a93371aca293c0798131015608340bc82a7240a07dc6004179856e11040a4cd0b2525050631394230e9a301c2378bfc824f0a2c30583e503c2152c5ca8c0307f6)) (q (ReplayFast.packedGroup 6 0x11549fe8627039a08b4307801d02f6521a0e6d33701e64aec9fe825928463594acf8627048e1d340e6801c839f58f40e7903b095e40f20e7c4990936415203bc14908e21bb40db81ef266e03cc95d81b911ba567c41584152846189c0ed81cf149e01dca7e951f23660eec24b84991ca1073e87884991c7d01de0a4933701e64aec0dc88dd27fa0964a118d6508aa28b4b2481fd00ee073c1f9422da57606e499b8415043608b421c94fc845b086c89c94a327e107be287851919ad06de0e28149036e306a0e7c35b116d07365279648836f30a40e280ef09de309a0bcc84302a3231cb9b8c26829305443638149080e2ebc00793fd0f4a10f408f949911761d440ce8ff5285a116477a4151880e2ebc95e80f3001e5bfc9fe873d24be0cbc04c87a5087a5094a8594990ea21ad42428657033a3fd423086cd03ee1164a168ef082930c4c1d388c0825b505461f40ef807a1e94077803d0c1a4af431394990c9204cc9fe96b3023d03be9fe8bf701de1bb49fe80fb039e020c2e59118823f10f4973942481df1e9401ec0ef007a4ff43139337257606940a4812d18ce3194634860d02de31842e0850f08da1874070821b18c6134427e886f1106047c2cc4149839e020a096d2bb034a4cdc07980e10c4e1054ada80ef27fa05440b7839f029231bc639861d0b821d34636822d0a0a04b426897370de2164446294fd16aa47343aa926d293a199427e87d31e8a1cc425f414981de054431392bb00521d3436385d10c4e4cdc20a813111aa05247d5416f8c4e35220a8c03d27fa2fda077c03d039e4ff404180ef17ee4cdc079821b0c4e4ff4a79860d253614f42eb8529149e28f441592f72422135c2d3865723660eec1cf85d118da45c40a88b5481df4cdc079821b0c4e4ff40e7803d0106319c306929b0a7a14a45278a3d10564bdc630921109ae169c2e883bb0cae46ca01ec0ef03de073c0bc803d27fa31cc2a58c7908a62bcc2e492bb034a189c20a95b504662d7439c860f081a248c0b7403d83de03bc0bc81cf27fa53cc01e8ae715d6171c1ca8dad0e721b1c9f9403da9e607bc0778179257606942a581cf27fa08cc01e8b5516a2172436383932be100f631393fd082a53cc6b2933701e616ec95d81cd105656d430783d306b614ec1da822f02c2012c01e82bf1c22342c0db89dc84670f8ca3f4179839e4ff429481792532183c04194790a962d645ab850b0dc624b20bcc627082a56d495d81cf27fa2bcc014839f0b9636b439c88cb119e029c43c87bb0fe61e1cae086c116ba1324307840d08a2155c62840ef83de073c9fe80ef15de2d7c12e8dad0e723134465892110f20cec5ac40ef83de4aec0d280ef0de205e2077c1ef01de4cdc0e793fd01c218742a5808304ce5aac1198b5f1b5a1ce462588cb124221e419d8b5684cf21b43f688c72b824c6cb9b8b56845b07cc63640efa576069499b80e10c3a03bc0bc86f103e75aac00f886c82f353f43aa871481df073c04185b70a52141495d81a5266e03842c0854b27fa189c10d8c6d02f203bc6d08881110a133c3f687bd2b820f9c5ab86f10c1e13844ac94fc83df4ff463293fd0e72073c57485cb0c06152c63186e30a161e2449388cb119a14a443c88651529073e22a93fd0c4e567c99b92bb01e606e412c88dd039e22ec3d281ef0a521d344a394ef18ce183c025892f003907be9fe81f317e1073e9fe88bb0f4a152c0e781f32b3e508c313822d0a5207bc119422d98c211bc62b41ef84ba07bc37186030a6a08b44629426845b187428584d11b46209a0e7c1f3257606e499b80f311ba567c22a942327fa189c63f8c730a521d3493594ef18f2320c63484510a16073a0f9d59f03e605e4116425d98ca11bc62d4179a7fa08dc0bc846d18f108ce62c8c6308de31da116c1f3090e567c95d802928464ff411b817918b231e436387590b7a09e4a0441f38a324aec0dc933701e623749fe959f00521054a1186270dc607bc0ed8bf908da2fd20f7c415269e4b2ca7e91392a3e1b9a0edd0d11c66437425784a521ce052484f41cf8dc61804b9b88cd10ca516462d846f18fd04261fd953681e3042407887a5045a042404b8b270c4e03c43d293fb169250943aa83e9039e076c92f9461155d076e5a581cf021203c4a1287551692180ca4193f72375073e04b8b2702120e741c88aaf28462cfa078cb4103b6297c18480f1155e0e7c0e7842083b7025c5938109168e4ff459d8b4109de2d12078c097164e0424a118b3f072a0fdc1f281cf12ca106c59d830927fa297a04bc10903e6025c52f87a501e22d041fd830903de107a078c1090f4a0f945a04097821207cc10986250f4a2d0404b8b430a521d343228b450dda2d242fb97370dc623144668865168e1884285854d21e1025e0f981090f4a2d0431281db155e1b1c04b874d1692171c6d687390c06231446588cd10fe21e43dd88b10efe1e1c3aa838b07360e5459e8b3f0f5e103c1ab8b4b0f464e2c078861f0a6a1bc40d2855b0e3612242c9409783e604243d28b4103b62abc10985050c822d145a397370dc6181c31084d109de2334467881b16762194299843f09d2522c04b8b48825304a412741f3968a1bb45b841ef90824514ac18b4683b7076c5a081ef03e508b6a4f8b3c83e72d0c084843d0de21e945a286070dc619c445788c7293e) (q (ReplayFast.packedGroup 6 0x4bda057c6e3184d025e05781b7012d03ae4208843228a03aa057c10907f202bc8de86eb184d04260578a87082e07140848aeb04122d0c0bc8bab231621048a2958318dd05e60578a87082e07140848aeb04122d0c8de942322e2562c6364109815e46f48c68843118e5cdc63640b5883e210410882550c1646a442187ed228a4d0c0bd8108815f02d404bcb9b012e07140bc80ae81d718841fd80eb287d02d60e293fd14f202d45a195fb184d02d60e293fd082e082456c93d32af6076c61480e101fa45f46008517073215fc3df80b5185508b699b80f30c4e256cacf860f048e08b2121c267224e090c897426784ce1dac3bb911e84cf44a43b6911284871dc488e423994c20f3c5b042298fce29ca0d9c54714d106be0f1808282bb17ac323415982b20ef422081730a2105662c783d305fd05460ae8a44815f0fec1f288f711c6107c5f8838b16860c0461386ed2e6e1b8c7e288c5228a02bc0ac8c0e815f0e349d682331801025e1fd83e5015e025c20f40af815e04344da83fb1082210c8a28c290c4229b204bc30517e20c0411088e3071605443fc8395181e025c912815982b2188461440af87f60f948be8a79083e21048a295831851025e1af8229173630b404b826722fa001204bcc2d082e007404b835f000a0c141ab8bf0800b182c30f83fb04260f9408486eb083e08e48c395d31082210c36e914504aa1fb411e8da9036606bc057802f000a111c3da87b10486039416184d3078e1f74391832d0f65099e30f83e514c645240728b7c84532e6c04183e5073e5cd461641e589a20d3a0dfd35b0185035626b86d505f501f6232971308c500961338377037e01f414d802480fb18a40388d651216056c0ea402580fa0ddc0388295037e08a495091e503aa00640f28143004a0354a9180830dda586c510402580320fc4b60802483cb104c03e81bf06ee01c411481d5043a00648f291e725420a541768e8b03ca03740a2422980fa0ddc1338629082606fc14e821b12b64cdc9ad82ed29fa4b5c2d28341099608a40d1828a845318a44ad929b2636020c1f385cb1f3a3b6c0b5822883cb104c1ee83f10dda020c06d8a212a46586a03ec1bf04ce18a41bb826b0812547414a926b00fa086c4ad933704964d6c176950929fa10b46c5407d86ee1024a8e807123ce075410e81e526b60bb403e87a084d706fc1bb83b4837f099c314829d06ee01c413981a5071607fc135829507660ec40df85a51d564d6c0f2929b0dde0b2a0f2c14320f2092a0dfc3410996567c31481e525324a6c197860f037e169c3aa828f196633445b988ed19210a3e1f283fb083a2b0c420862110620dc465e426b8c5209cc8f491d112160ecc1d895ef06820cbc0f2c47703ca277c28a42678ade0a7414d84cb089601c41bb9213034a0a3c22a862508b2076452c83b307621d3432286ef08c6183c13582671dae00741f3445984e606dc08b926b181e0e2c3ac8371183620d442288de88ab0ddc13981a50716141c28a875906e220dc3ff84551aca141c1bb8515034a0e2c139875906e220dc3ff8455036e0a2ca84862d106a211420984592b8a11da22cc21b00e20ecc21695cd257e47ca22ad3e909e5112e14e829b068110e6276843909e1110e07883758a02540429b41298a5204a21b0c6070be620fcb9b42bf8c160afa1a9c3e509f50d4695d806b266d080e1c4800f01e1061e0c383f1294e0d4c225820301a2034c1e880711d1508ee209823b156505360a684808117022c2d8434186820d841a883751c5d0e9e04c93c282530dfc052812902850c461d3831128ea524c21d443fa0be1c0c8304439aa0214e21f7c3ef102910de352930287ff1a0c1344015940e005476881ed1dc90fbe291804b2dd10fa674490dd09ce426a1f3ca9f16fe57ec67543d382d610da1e7c0cb01e10f0630387c8872701ec066c0cd2e72052401bc5650dda163401b414182d228e2066c4070c5a5ce495d80cd1aca0df4a79955d0ebe0e9c3d18baf178a1d2c28085090a6e1cec2e0839d2115033600780f1080e2ebc1e094fd06260e4c99b80e10aca1bb41a586f9019a418c9428d270b661a540a082b68783101c5d78393266e0384b9c800f0de22f149dc91b90e9603c4066c56506720d2c268850b0c16043469782bf079e231428080cd0d8e473439d83c1038a13fc80c861d014e215c72c43cf88ce34ba1c9d7390a3d0dfe052852902890dd61b084931c910d861a08351095212447184351895a12ac298434194165a3c2578499219d0cfe7dc8de126c63e5219dcfaf1bc207ac782432f8bc617a2090c40f02410c9e1fd823883eb07d478041e394260c9c0f181f11e010c9e6ed81e71b8d0afe3719071120d09e6285914a84730f94aba422587f65ad411280c502c208e409e426796e6334466987b7192109762f2932284b3266494c40878a7a188c20a8087118656d49e48104835b0f8c1fd88c5119e23448a287f3109650fcb5a841f01c206b2119d4bd010503fe11a957b013a03fa117c53d0a8a067a0f7c7a52449076e1f893e5019e4cdc22b92ba82f7187c4fa414989f60c1428f414182624cda03bc077257606e499b80f311ba2274b9c955d1aca16340a0820d00920aca0a0c3b3028101de0a4817b00ed07360e696f11c05073652184a50932409a0bdd33701e64aec0dc88dd2b3e) (ReplayFast.packedGroup 6 0x409a109c2131c0211b481c421388a6122c6ff41f9a0861db482241b78d623ca4158829d036e37c49678dfd071a00e43418e01270e36fc36686850d0e381c705876d1c1a383c0fc87911c1107e612886a500ba1b3c40888170ca64d920dbc29d012e06dc9678fec836f06dc04b848b1e52094496790290d62457c819876d206a1b34342902f270e0a7424980af03f2020c75b83b10f2240c417c86a500ba0b7436788170ca6313a0fcc6b10d9a19648af808307660eac3b485230f4d06de04b92cf206d06b605b9261130a0412020c04108ca06ae32a848082cf041c082806b2dfd058e3d38fd4818f3e0424f8faa8173221c125403d84260ce401e81ad1086231c05c8b9d07ca505461983191822043c08b87590b82031a087c087103e03c2063c31918220fdc1f28339007a29ec0d68843118e50546198213073e21143dd87e90fda210443f8831103a0c243c187370e621cec60192c901e245fc6d48d2f103e059c0b180c7022e276c0d583c503f21b7c0db810f1b4a0b8c367827486330f9419c803d14f606b442188c7282a30cc05c8b9d04260e7c42287bb0612105c3f881170b820c643c1873b18060e8c7b64319882a18943aa87a3266e56947ac40b984260e7c01e8a7b061202e2109c339007a29ec0d68843118e0c2420b808307a60dcc0788213072a0e6c6088c0328461ebc5ce811707f6505405a4213807a29ec1848213173a02e605c8c308427020c20b803d14f60ce41e980f106e606b442188c70fda210441886251376086c20a94232b3e4aec6088117034a0fdc3ac946900420dbc89c951f06360c64a0a9199161e45fc6d48c330e5e1cdc0b0802f0c1a5b240ba82b50fbe1a6436e88a2835b0ce401e8a7b0612105c210839f072a020c60883d328460dccb4e8b9c807b00f40858082807b00f41918bf2807b06b401e8c10835b5ce45ce83fb07f2078419c81ad046603c4265967311e6210c2668c32835b0ce431281e107f25ce45ce83fb035a300c109810d0e7602c4078835b052a1076294868086b70ce430784130c4a300c3c087550eb21e7c3d18c3524fa12fc29486ef0a7a11120d6c8b9117e212c1ad403d86721894085808306462fcc1fc8417007a2e741fd8213021a1074601873b016203c40be8c331b5a180c46581ad0f760a54253441d86ae020a1fcc395073630441ab8c02835b0ce42948c310d0218840d680f08647042c041833906462e74aae841529ca01dc6088c3502de11bc6194323864621048a2922118610c8e18283f902160ce41918c0304660dcc20f410b8216133c1cf841d0c122342085c4cf073e105c01e8b9d083a042c46844cf873e0dcc07884cb1086133c078839f0996210c3f695c11866211c45883730672134c5ce816f1862136e14a84950c79134e1fc839f1a5a30c2267c7ed2b8230cc19c8417007a2e74a9e84cd903e30d2265c0f106e6105c91e8d410995107619c8625082e0f94a0a8c33259235246018295015e1cec3c388bf109648f401e89c117390d6e20e88c70672020c1198c030d8a0c8c3128bf30146505461981890462533c6a4930501a6108c0ab835a883b0dcc20e44cb807a2e7225fc33905aa55b42948c33052a1cfc253c4930f0d0e0e14a8716860705ac18142559ade04f211fc9f923f1088e1f1822282e3374c7b681eb1df502ce24882950cb500c630f860b07f6084c1f2941106060e0c29a85b5118a233c0b884a7228a09543f993db047e36a4059803109b64e02181c303282912be27d83850a120e2447980f0895b1594af944ab9b2211dc1df44a987d603c2253c67f1b5912965358b2d178e0b945e444a392061e820d9c0db0365126e24d8f911f56111c7c044a18942123424b8f9c89433dfc21b8f7c893f0e347cf449d9f6a3e2c24b8fbe8937126c23384971ef5126e7c7844b1efd121e3798b8085a30b44a8744238c1a513212cc623065e249412c415d8bca0572100d02b08ce409a045c2010c1e108c1e588b7026a0344197808a80db14048ce806d250e03c2000c4870001025e25280968933129c04b44978946025a24ac50f012d124e2e380968923149404b448f8942025a246c49f012d122e2558096891316fc04b44778b7a025a23ac49b012d11b624c809688cf125c04b4459892a025a22ac493012d114e2488096889f123c04b444b891a025a223c48b012d11062448096887f12bc04b44378952025a07fc3b101fd10b630385f2803b105c00e405d80ba10da01ec03d01990f9e086859487a7043410443bd8b42252a077c0ef0199083e305820e873302fc36141cf8d1227ea0e6c097039a1f8c0e7438d893a025a1bbc4ed0a724d642784371a55614f4507434f8b92025a1a0d50904950cb6294832f014a0b5494a818508d226ba17fc9610b12161c78a41d183a2291a17dcf1112c2162c82241b38dda06cc0308e78847316cc5068239087d0b0e934929884732834383870d20c508a61148238858308340ee808282af055c0ad81af840a06ba14dd1c309ae02fc09d42958d8e025a0fcc5c1073e07e2147c1eb143a3c62145ce191dd207c484442738582133404b426b8a32025a133c46d012d068e0d195fb089d091e2658341012d07de0fb8096838b114c04b41b78b3217642cb417b817e25ca057c5d1012f025c60d81c50f4a1bb40578fc482f3032ca5541098a7a))))) (q (q (q (ReplayFast.packedGroup 6 0xc0409c86ed055a0ec41f98b030182085c03080f107f610644208843228a1fb48bf8161040a069411e862105dd03066ac8383031a059406081c723f2195417083ef08c1030631182050b5627ec90a94990ad2120c06082a082cb14f42cf9215040904fe0478083027e059409c82ad0762007412a847d10324d3c10b838284ab04e43768217031b0a54728910b08da439a0b2c0a3055a091c23f836304a904fe2c68529011e020c00f82ab02ca047409f41658106023c2c68529014a0ab4123865523ae4be412a413fa5021632047c58d0106007c051808f02ca14a4899820b027e054c52c84c7048e077c3448d99002201ac196865c82cb023c04180a302ca04fe00f820b058201cc09f4165811e020c051858d003e082c160815303be00440c6816524fe35ba0c6c0830146023c18783230dda04dc28282c106260c040999169299e2c0c00e818d062609e437c8bee84f30c4c60f418d84f2452c5ba41858dc63042047c08301460c8c2c6820b05821bb404794990c9614a490a813323fa0ddc72d408f81060c3c05183230dda35642c6820b0582023c0e386230626061430691691a9202ac0c6853d0bea0fcc48580c10906482c1b891f905721954138418581061bb418780a30646163410581c7058206141af9215026647f41c1c3771c96388c24b8e5086ef0ddc85c843f21810dde24c809722150d7e3768083061e028c1918fc30b1a082c160808f037a188c00f810d0a520cbc12e890b0b4e0d5c13982a506be00043e287c3240645641bb832b034208ac004816486ef0ddc0448fd1200200ac1ff4377a0e61d8c7eb435f8dda392c3ba8e1886af4e9425982b8830b0b0493785a5026614a44db84c70d96012c9404133a42a0b4a047c1c70b1a188c051860f05aa06240c284f727ca4ffc29481330dda118c4c083c9011e17bc22287a30b4a0b4a191c21706331b8c01e42ef8dc630c216dc01f0602085c03080f107ca0fec20f8841108645143f6962f04790b4e1678e331c96111c71142cf859e42e4236909e859f025c22790dc84cf0a9c86042139e5e5b4c01c8e1c81ef03dc85184591c4d03de247821281e7082c160827302a6274a00fc0f704ce03cc041810b01ee099c079801f010503ce99b80f32b3e227400e818b2911007e07b83e501de0c044e3801f1085099e527931b0b1903de07b826706260fac0778301183a0b3c60f42a18cae135a13ccd2f119a22c41c140f78b1a0c4c0ed80f70dde267c37682171f81099e18980ef060212a45bb86f904f22dd210bc31308e10846251879e83cb0a547df41a382d605b4595417582ea42fc87c848f1c9d05d60ba90b5091638aa0bac38d012e391a0a5cddd0632376a075c3132745031e24e86410942031a017c3c5005e3e042208f90805f123422a8f7a802f26e405c4005800a13ecaae80eb005e005c07883e3083e0e2442091450a3e48841a5402f800a557427d80eb002e07841af80f106460e2428f834b2c0a48843fc802f12520b4c0f240eb89f6221c1258005131e0d5c00e40b98aca1bb40a49066805f0fac10887ed118e0f1c8bf8da922d65044017814b02ea1cc410b4005800a02e2066c29508ee1e12002c56d019a0014078810d2e7210e43d382a105063d3c12980eb09b254041fe40eb81d63502066c56d019905a61c493430a1103363d383a31ef100162b6800480f7099c1f4400581e20014066807b019a092c1e1842110861fb48bf808302d2068a002c2ef01e2263c00284eb002e0dda002c60b06be0b6c28f8305000a0c9c1df816908150b6e26c82db07fa5abc28142ef81e2170c4c780cd09f60fac0a483890a6e288c28442a7892e111c87342a1854e0bbca8082a082b31bbc0ac819d0afa3b7a014c02911f2138a1e2cf8d1efa112c7cf43999c8e113c86c4393819a092a1b9c2950e350dbe701844f20550d6e23684471bf90806100844b092e40ea19ecf590b0e3d52191c03d09810c6e72a84971c550c6624b8dd485db375c2238dd485c759dc19942c7a3463dd43ba8fb0850f0084ae387750ee63eaa13ad6e90a8215e2128c125022d08d685990d7089e3912109ce370882390a0fcc33d034105460a8810d03f219b2101d5df1bb9046e6ed811b1ced05ee306853d286a05ec2fa41f992c60544183851e82a308dc180815106120e4c92f95c9040607e428083b3234e0f2cb198385062e1d6439d83912a9e52740b0913308ed064630680ab08ba15dc0c8857a83830c244cf41518602243c11a809d00161044a72957b27a6508c31383e70436043418084e304a259240e0845f0732036c1f99523146e19042fa815105e20b1ca7e82b529461b244eb41c184a24f4c20894e509c608d40e0821284a31044a7282352af6508c10d828705e60bb4a7e92010ed209dc3948a448427027415b964924c6126a0e0c4110c4e4864a7282352af6508c10d8d0b0d9a1964a8f868729fa09dc17881c1148907e60868116836f3ca412881b705620a74109827505c611b404b904503f23fbc81386870d524e543a78e7f2082457c32f86e7207e19f498c86cf1a76200c3ab88a285c7084c2498df11bfe383427a876d1bfa382c34493950e9e457c6dc8e090cbe0b8c3738e0685c71aac03182510cfa4c64367880322b226b43ab828084eb084c35782751bfe111c9498dfc84eb1abc23680972526) (ReplayFast.packedGroup 6 0x388c3438e2703361c1471287911c521db470f4199833205bc34486851f050666365846d0d121a2c09e816f03323f6c01587052e4a06dc85d419b82de0ac43448e2b214e1a14344816f033643220dbc80322b204fa0cdc16f0d161a247ee86cb0d1204f40b7819900565c944019159264e39bc1668bc52195066614e8ff9056237d42368ffc82df1b2c0b7844f012e04f414e868b200a3f7c6be80571006456473790df21ca2f143c882cd2c0e438a0b7c2b10d161a1c339816f1bd238dc01c8d7d1016214c717855302fb04dc22d416f853a0ac4365844702fa05bc6fc417d90061a2c6be82b11bd505be365813d00c6111c8ac9327255e0b341588bc51c9903ee36580fa826f1b2c08a80fb81f614b208ac68b01e60ac434482131e5e04f414e82ad0d0a1a1c365867302ca05bc09b817d1c7e38ecb9285531016214c22d80fb022a092c3828e41278a41e20bec16f02ca025c80390f12e4a200c8ac8e6f21e64f1476182150d5243dc3c8817482df059485490ad1c3a3fecb928803101645643e38e6f215e4f14760821527b21aa41a790b325e60a3a0b2c16521523874236909882cb059404b844f2199059671684471c75044608890ac82973fec22790028217042c857413fa64e0b345e2413d8d161b2c15681b71eb104e61b7903a826f390c04b90f482670704547411581f60ab415880f30d9614b40e286890d0a1a1c32a86e3022904b6700844f207104568258e3f02225b6c94e85231d8a045453f40fb81e604b436582b10d0a03ec371811081f704b436582ad0562195407d412d8d960ac434286e302710446868844f1c7d043639d838681f74a740a140f381e61b2c13580f7807a3072079c6cb092a09ac445851c81df125413584911545022ea588c23011603cc4a180ef01062e8c61a83fb078103be07789430dda189407b8d49299e0624118874d01a604d41e4810d019246c494f857a81ef250c4af8110811708b404540f3981203bea5888bd018a308c61a83611875022e0ed94b1184625a4077830507ca48fc4218847118e22c461d84db02de04b200fc0f7011603cc00f830117460fec3758c3481ef03cc04583131845022e2c6813301ee17dc307860d0c821bb407d83131f42022c60f850b1839022e2c6860d0c1e17dc045801f06020f9409b8ba10f1e233c3f995bf1662142c59941378bee23a207dc08b003e0c0403080f1042e04dc09e40f78b1a188c32285290dda0c4c07b847101f503de07b858d0a52022c057829522c904e67d68ddf087e025c2368fb71f06265c7c940fb811603ec057829521120ab488541338266163409c864a827b007c1808ba109ca23a209cc6ed011616342948fb5069e13947e2413782d60c9a099d4990b1903ee0458313073e0e745ff808b073e03cc1898c2301f6022c1cb8313073e303207dc40f01f5042e227848f21a503ee18f830f01160e7c1c5801f062616343b2838127160a240d28b9917de042c25480fb118a451456a8c1e8217183c20640fb86264f5c60e40f7873e022a079c0fb01ee03ec079808b003e0c041cf806101e21084b7a884281f7022c1808133011603ec189830f042e34bc46291452cb62fba07dc0f101e703ec079808b06260c040858bff02670e7cac89688821703ec045839d0b1a170418993430e762d7c61086251a920a543c388b9118e587c60e40fb81e6163404585c1003e03dc1cf8625172a1cec5af8ba11a920a543c388b9118e587c08540f3803e163496480f31742033c0b0819901ef007c1898b9881e703cc2c680cf02c24b24045827d01ee1ce41a186032b6103de1898c2081e7007c030858d019e0584045827d042d03260fb9087031903066a98d4b012e052a052c0f721aa390c22790b08117022c052858d0466020c051819b07564554a4489b122d205840c581a5018214a437682db138a53bc04183ab1b320d5c1be80c88183028c0cd89b129124f8c1d59169018248540fb941b02650306a4489b1034a058416d40a58b1a020c04580a30336029410b86ed081e18941d5830f22aa092416080c1021a1d7c0c695eb039e0b3c70c8e4b0ef63962060c0a30b1a0b0437682171ab20c4c2948d490d021bbc4cf8a2901e606848818e591d260a64152804b20323fa4863805710a102962c686250106007420e80a50106022c00e817d0dda0eac0519155058222ac18c8132814b1634041808b003a05f449180a322aa11fc0fb408fa17642842368e248117023c1c5858d01060c04052808b018214142948137116e4f94a6792150dda0f7c18782ad0706061410b83f708360bbc42388b106e61be407d410da63a507c3d140c1814a49fc2c640a5811e1634041813f018214a43768139014a0ab47db40a5811e163409f80c10a52020c09c813d0dda188c6a480a5021a1b0413993a502ca1c1c72b8fe7277a00020b2ce3f2da63cbc9dd8000827b163429492990c96179c197862306261e5c1b68791037a169c23c830f27721bfc1d883290dae2912060c58d027e188c047838b0106007c189830101824a6c09c86ed01460ab41d8818d04e62c0c37792152752081409e81a525e603849e287a307ea0594022899f2aa6106a0b2d103224610dc88b41398b1a4a642fb838b003e0c0410b806101e20f942108841108645143f680a3044903062c6813f011e0e2c041801f0626)) (q (ReplayFast.packedGroup 6 0x33453b83e500622a04125941511a2212c0928a57041203c49128a75072a3504acf8a68824b0e7ca308755049648949e38a7507ea1bd2066c0311502033453f812514d2092c09e81ef14e904f6301824b296203c425481a714ae52e41228a72824b092c00794f324be12a453a8a57072e166ca304031806229dc09e8a7f024a29cc12594b1297203c452b84a9060504f60188a77019b21f412540b5805a2152018c24b082e04f453983e5019a29a430f934307f6052c52b8a7504120e940788031041e02d453f916b0602063c39785792b1e240429f826f0b5a19b2066c13d14e603341f2824b03b603c452b816f266e038495d824b03b603c41818a7f073e170420a88cb11a21eec425813f0f7248f43978a7514e2096c1d1835c819b04f4539824b284629d41ca875908de29fc0ba88cb0f765aa40664175849604f453981db01e205beb0d8d2e82971d641ca841704961ff430f80f10412295c1dc88fe827b0f840928a770736092c39d813d0412189452b85c12e6a29a420a914f01c204fc45c88c727ae29ea09fc24b0c4a1e0c3aa87a314f629f4378861d03e504f61258625024a29dc078813d233a29d446287fd106229a4a3484152b410496125813f14ae0494078919d119621e470b887d14fd04fe1ce85c10e76092ca58942502ee03c209ec0f1027a540452b413d8496508c53483fb2c0904de1e78c3081f71a5494240d381a60e3424b904881a740a421b902c809b03ec85f804d1c9d01be00f814501a6050c10284f700de2712096d02b103240ea08cc2ff05f5044630786270639042e2368467088e37447ad927b1ea503ce7338e8d03da3a0a031c06309860296356808d805a1b32031ca49014e017602e82a704ce119c84f405da172442c22590dc80733e0c2238f92805b03cc04686890d9600e48f5829f0d0a044414c812d023200b411a87910e0a042c720402d81e6023434386890d9600e48f5829f014a00b43b7813c8073046434580f3011a3cbc01686890d0a1a1c3658655026e41fc8569103201600e49c7880322b2018c240929d1c7e3b14044805d0f223f0a031c02d01e60234342813720fe1a1c881868b1e5e1a248568039271e200c8ac900b0d96044486882af00c64c9c0cd92af02f904de08c808d005a03cc34586890d0e1b2c0ba813f178a1e441668199026e05bc0a54137a03e41bc83a82af026d05be0e081c7055e05bc11a880306ce1aa49a941c78ede41420e0d04f055e02920ccc13f178a0b3408c87910d1603cc0468f2f005a1a2434386cb0caa19cc24096db23f247f4109858100a206640e088111026480c42f8269038e420478b90830d521c7c1b5875a838309ec13f86a921060d9478e413f82ea1a2c079808d1e5e00b434486870d96195433981c109024a748fe8213027e073c10a805d1d7e3b1c6c28e98842b37dc04b900680bb0174720809721e5073e7fd90af00ba3b0209fc811240609a409f8811240609a40e38e15012e41ea0e3c3311f49070607986890d96066c1578164833740a481c8447208d06667fb900f0ede40420bac6730d0e1a24079802d011a1a2c797830102ea200c8ac86550d960acc240811903320b5c38290d3264e40320cccbc50f220b347a1932721ae41d43b790d482eb35f4132813fadf241ba08cc68b01e60234797802d0d121a1436586550232007c0ba82b30902441485a901320a643646be88030e0a456409f910682fb0b345e2910082eb03cc04686890d9605d208cc0f3011a1a243658341023205d614f91eb02e904b6096902882eb0e6485a4119811a00b407986cb0231052e7f8814b055e37da0b7cf2f042602949c7813da0de41d409bc44f1c2904663458f2f0d121a1c32a8673216a404c842803904d2200c8ac8119178a0b3499390d9090205d208cc11901be441c083805d1d91023604686cb0a5902360b786cb011a1e94295408d82de04dc09a808d014604c409e86cb0d121a1c3d3933701ee020c0be80af1efd05f6030808309ce071427285230af6250c93c8489035239920b7c137005a04f4b7786e301ed04f6365852d0d961a14344868b026e0abc14f8655090204c405180831eba02bc85c8fe321ba3b2cb8b9016826f1b2c09b91eb0d120452027c02b009e4e3a09bc655005a1b2c4ee801f0a59045608a8ddb1efe113c7c7411585da025c2368f7a81f703ec2368097214d03ee71c84471c55013622790e4805b066436586870d0a1a2c158816f005a47f409b829d03363eb433980971bda37ec6e58e590072154c22d884f22b201740268e571f861e4472d402d8336066409e829d0d161b2c01680fb012e3cc47a28d7d10061c148ac81c11f5d03ee0cc82b10d161a1c3398dcf1bb6378c2a980391afa202c429817c805b00b40cc811505621a2c34386731bde397472780391afa154c405885301f6116a016c1990d161b2c04b8fe50d96066404b8687223a00b43398d7d1016214c09b8d168337066408a816f270e1b2c0cd80971d51066e0cc811502de4e1c158868b0d0e19cc6de8dc3007235f44058853026e116c2a98dc0833304540b793870d123a8c0cd8199027a0a7434586890d0a3e0c7968f3f00565c9438288031f0a45640e0c79104be08520dbc02b009e5c920cdc2b10d1237520ccc6891f1505be0cc868902de3dea0ccc13d0d0a1a24158816f0332) (q (ReplayFast.packedGroup 6 0xde0b7818e80570004311817a802f52c4000400d8d6e00168fc801f00d20202000c005001a039c12581cf062203c42b28d2f118a451400081a7071247d49118384800b039c1258565001a00040f081a7039e0c44376820501ce092c0e7800d080a007c2b28d6b002e034400281810c221de407c80d4802f073cb298005802e039c00284fb0002092c0cc88e70709005e073800503d213ea006c51f0696069c1c488e10671001620b8001034e0e241a9800523ea0262002c417000207844c7816880031bb42b2805301ce000412582070105000604180e70496007c00292a301e20014073824b00020c4430583850a021cec1c8945302c20932000c00501ce092c000801f001a028c1d982bd04c2102421983df070a140403683170e760e448db400d800a147c0d3838900da23148a2800d034a2b541a5400d81ce26c41254005800a039c07881a70ae600342af84fb0ab20e240588500801b00dc0bb80b90002039c125801f01460ec49e8400180ce0a7414981a7002e000400681d90b0603ac027808302fa3c2c14f8dc90056039c125801f1e1e10241ec80f10d66023420b80ed100e202c41287c7061634fc166805123d103b6b92814104c50036033804f01d6005c14f829d0002069c073824b003e10241ec81590a7a286c142800d23ca020c2b286ed02fa0a2a006c02d009e102400b80670d660004075829d01ce092c00f83d902b214f450d800d0c524aaca1a836d0eba112494292cf07b6442437686d881d707b4027c067053a00040f7401781ce092c00f804f26fe013c033828301ce092c00f87a7002d013e0338283006e039c12588e70886000603386b3009e0234141804f0002039c12580eb0a3e069c1c4806d118a473419c888d069500060a48067053a039c12587a7052607cc0f0801f02c6383c812802b00021f14901938f20d24174076877520d503b6016804f00ce039c125837d2a6a089c9424059827207241ad9026809f039c125804f082e019c14f86b3003e0a4c2049141005a0a74366810d23d20b3402c813b028a03d425e85650dda0b04055857d0dde3fa483290c710463a4a02cc11900ce1acc01686cd01ce092c027801f00b210248a0829d116a04348f48433034e049ca2f80ab0dda03b422b80550c52044ca6a412781ce092c6cf945e8233019c14e829f0415043603884dc80b3039c12593f9009f019c14f80e704960a74149804f0f4e01647ec855f030e05da02cc04f024e00dc2098067005a0a7c0f080e70ade04346e68f1b00b206dc08c8f26824f069c1c48385036a1422086c1a700ce00dc142804f03be054c0864119a5d20704374410d80ce0a7414f820c809f019c149829d005a0a7c0f086b301ce092c00f862901721b343d391d123d20524abf8e0f204a01440388f29286a54d4027906881731e9c0064067821a069c073824b03e6019c01682b1014e1b34066865f0d5a1ac49a780b90232160c0ec84ab1e3e1c1479040b9817204663cd844d0f4d02e60d381d90231019e086806701ce092c01682b1014e04aa033c10d03e6069c073824b01721e9c207802d0562029c91a80cd089a019a05cc0b9021a039c125801f005a0ac405386cd019a049a0f9c0e70146092a05cc1a503e6039c125801f017107ce0d380e70496007c18884031372568c8e7851f01e248941c4808305be100437285008233039c125801f06d204642a7406787020c9403341698a6e05a427d4177834e12bc27d839507090436360817703e607d40868607067104361d98083075a0e2c08685cb06720eb410483370aca1e2446688652ca60314216834a84131cec280410d821a14020fac1f302ee03c41d683b306e907ce01b817701ce092c00f84ad0f4e104ca888311076614041c285372a020664078818101f215940f982f4801b104c00641f3805a05dc0f980e704961e9c1d981f5003e08eca8883d70412150c314875d0e5a109c37793a113f2050c8ff85a6841305dc0f980e704961e9c1d98311034e08162c181d91e0507d6073824b0622069c36486970b0612ac0ec8f1e83e71a149a780e70496007c990823a806f05240738037049507be3d3856d1ef107b607381e9acfa092a0bbc0e70496007c0e7840908660fb40bb82c0839f1e9c25641c982720d6c04b8dfe838f007c0a141c1abce1e720b4c1a702d102660d3838911fe0e1202dc01f0132016a0d3c0e7072500ee00480070076164206cc591007603620cdc43f20790666280838f066d063e6e396fd02e105f61ce83970a3505de15982bb009253120bac5c1022d05be03c817103d207d20afc50d19b2057c54c83d316f20b9466f415f99be143400f80770a520dfc66c931b018a0afc5bc414b843e0874011413f887e025c861413d8636393a095c0cd02561b32092c48b08a60e3470d410f8b4607248f58765130d033601691b280b7011c0a24031849600c454080cd14ee016c52b820901e20f940878a7f282a58744688a7310961ebc27c8a74821f033453b824b00b6295c10483e501e200c4540824b1d2e29d440f885c80b704940668a7700622a041cf813d0a7a0f9402d8a6911c621048a28a7d2aaa188453a8ac3147606941b6405b8496021c3f8810f01e2016c53a413d87ca0e7c53f941511a2212c915857f1a5229d4539815f14d104960188a8104960494a4c8a7e824b) (ReplayFast.packedGroup 6 0x3ac04c4011802203b40648135022602ec049804c817703b404cc0c9026a044c09e813f2226126485f40118022464c32f81350192044c04c808d009d02668c9865f0cae48a400f8135013202ec0648113134211f403994dd23660e0c05880c1021e020a060c1350259004600886ed0226023400f86ad0d62032409a8059011f0b4c38281ab011e111c0df40118022020c37680c1019204d4089801f070602c4027812127c64c74096c7050675048608980c9026a013c8f581570106007c29e859f035e010c0cf8037035e0d1415b40118dda032409a8113009e04b423e931d0caa197c0908010825b044c087c10f002103062fa83d5019204d408980b5018103269ca81132752007c0bd92d90cae464c32a8047026a04b4064870f026a044c9ca817b1bba08147d54215810215a2102c46d1f2105ee96c8657232619549d491f9103204e40bd853d1ae20002096c12b025a3604702905508da081481e412d825611440968e031a0a119c6ff8205a3f2206403981390b3a4aaa096c12b087e11d46bf812d207604e42ce823e83f31bc41dd82150e0240f42368e0483ef044c00541f5a0aa380c23a903a838b04ac0bb40b1816240b482a80971c0907067dc8faf087e37820c4c7e308c2251423186551b1a091a0b2c233044d04960b2812502ca062470f84411c5d06fe2278e4c835706ac86f40d581aa08d20d5c08f012e38d20c5c6af039d06260b28459091e426a0c2c4c303d105e6296810c8213028c08480750a5a07da084c945013a11ac24d409d809202a404e846508c606ac11240f7892e1c2486240c79e923d1c3808f4a8093012405480c727ea03dc0548481050e0b2c1d894f081f702a429640f7815204e429e821703f625c2063c0490152126a024c2b1005a02a436680cd0d620124852906d0eea426a024c0a9005a1b3435880cd0d5a01240fd829f05620aa415780c700421dd47b440c7a076401483b8fdf1dd6437c8718d7722b61a82048c7130e22442a044ce8f1d0a1df4748407d8736173a02ac055018e12ec23d86b126e605a43768207030e04342f3807d2d020a4c2d283b1125e09b4152897d05fa15c45a782c90f2e07e203ec7af018e07d402a9373040e01f48e884130762137414c8129012225f42d280db058a06fcaf1407d818e015425d807d0602343a03ec6ed00aa031c25984bb2b3e343c3d781e1076213742d2801f004201f46e987751bb501f607b805700fa3eb47988f7f1eda3e74502880f011101f63ba8f6b1ece3dc4795807d09be16143f0952e81ef3cf43ba8f44818f0154049c6b101190156063816900aa24bc3f14055805a04e40fb85a7021a4dcc376805500ea024c26340c78272062c0fb85a903f6031c2638074818f1a24102407f82f2218443491450fea0b4203ec07d14f6145c66b407d8a42142c54b401d8272007203ac139011a033457c40718a7a085a024c08d019a27b200ec12b0211004e0f680b70285004600980111315004e051800b002601cc1d8801f23d647e49f182b70caa04e42cf9205068e09c400489a1018e17d2009c01f00fd004600580a3003e082c1d880110caa1afc15b804904e1004600591f90146082c1d983b107160584005801f0022004c0038075056e0984902838308fa04e400e81a10432039c138890d08e2061432b83e1062e135c19a85f5105e14cc43384e501ee1cfc0e286010ac5007609c81b701f64aaa005c0a3003e013c90282bd056e0ec41d583b300160634038921503fa0624334801d08e101de04087a280e3028c027801f240a0adc15e83ab00160ec44c58077003e013c90282b700e201f452c81df08c6055c10e407d80e2013c00f807d008e04ec9ad81c1039a08560c683bb0e1e1c14874846d1ca507060958215038214f4488400b8146007c36d9087269e5a349f680991ad6002c00389d523d25ce410a81df0272159a11acf7f1f1e11047ce42338466114c1c69026846740e422390288083125c02042319d72125c75b422d8d760b8a069c0d320a9089e81d9047088240aa112c6690a7a07ec10e40019f0e0002088c1110001087e4a080008117022c00040c7818e00020c8c191000108762118000842f4ce4000421584ea0002109d4af0001059e0b38000841f0964000415d82ba0002104c5ed000101f603e8000840f0b54000412982520002043c08700010816161800083ef0cbc00041f584ba00020f9d3fb000107be6a4800083db0dfc000411f823e00020edc1db000103fe07f8000819f033c00041e9a4d600020ecc6630001073ea12800083934c4400041c1a41600020dbc523000106d6a018000834f5bfc0004199a4a600020c7d4bd0001061e94c8000830352e4000417da7ca00020bdd499000105de93e800082df22dc0004169a53600020b1d2b3000105669348000829349940004141887a000209cc623000104ae3068000824f189c00041198f4a0002089c52900010436325800081f3191400040f58c860002076c641000103ae31f800081cf183c00040d581aa3e342238f7c81ab114c1c68f7a81a33e3421b8f908173114c2338f9e816302c481584991c0502c621f84971bf90266369829a8083007c5248041205e1c0481840818c4a0002036c0010c4a104c05a4069815e0a547d54067abd624ca029d44b000101467b68efb0b123da2027c4c903ed)))) (q (q (ReplayFast.packedGroup 6 0x2a4006846b013a4b92006c0a30a5a083c04680cd00190236051820f03a2045a039c0cd014a0762033c06703d10036972800c80cf019c05180fa80cf0244033801f00e610c40bc406780e60234033820b27c6007c296824680e704640468073009e023c04583af295a4e9450a96c6811f082400f808f2aba069c0a38407033206e405780992b2e577204cc08d00e6013c033801f04a211a40d08659041a57d49ce408f82ba0234039804f00ce007c128808f07524f84106820b01b60f3402581bb029e030c1868106811f0234039804f00ce073ca8f8213023a0562039c067003e094404c810d096202ac039808f039e0ebc03391d9010207ccb2e40b18cce5892039c42508560ea41d7820900ce02340fe8073090a475c33095f507ba02bc0a381df02b6085ca788242815f007c05e82e702cd02ae04c80670ade0234106820b02a601cc24291d70156077c0cc822c8157100c1c083cb27c102660338431041601cc8eb865f0cc212141068153085e10a42b7808d013209cc07580ed015e077c10d8147134a17d42a4808b01560554b5f40af811a0b641708332813310c4105801f00c6121404684b120f902360e7808d01230464b1c408d81220ea4aae808d03d2000c18682a503621bb4033825101b6041c0408119028206040f98751013205fc018409180ce0c3408f408d83d21abc94940678122019c0c5808c80cf0244057812b011605a429e84b7097a019c2398725036d02be057800303d102be1d986ed015e178c10940af8122061410581bd041a04e405780db008648340c7822a815f02440f484b708e654d404881e9097a061492f81190282060421d8d37054a06c404c817f151e44b204cd61b00c224340718a1709ca3ac42a98ea28123024404c809d08d604e4095808b0a7a4c5433481fb143d026604880a9021202461d98090812f1cec33b40918416024402785a5039d0246105820d02a60244049c12b042502460258119002e43aa047c0a9035d022eb5480090a5a071203dc01f0252002203cc08b022d019603281ac80a302bc028808103dd01460b880af00f212e40288669022d01e60b4817480eb174c4784069a5ae0672006c06901720032034c0d11f1d018e0318a7b0a2e30c2031c50b0a4229f202ec1a3174101660b58b2a809b04e407a40498d3e4cda020c12b04324b7c2fa8047241900e60408210805f000c00f83ab29690046001852c8013002400181c5031100367d584551f39002e1f18ac280130024001800b0d620352005c08d00130024001800d04e50026001802f0016007c00490471d8643bc9e280408013002437680908017004400f8003001600bc35b8039269e0eea008c00300160044240802e8017023400580390006007c35886ad02ca1c2c86f84412175002e00880390016000c00f90a9208e012402686b1219a0aa4b8b8f2e809b0234024c0030072004401784810006007c82390ef0d6e010638490f280230384008403981c2000c00f8143001b028c060400b81c2000c005800d007201041c6843708a63ffc9b18ff88083000c01c8ffb092e111c8049363200500e601c8ffb012e37da01cc38d091637d2006c00300220a7c8f5802e8017000c00589c300160034246803923d6405201cc0e100164d8c008c003038d003600591eb1ff9002e001802f001a002c7fe400d801a000c017844100164012006c003005e002c80340098006007c069848d2055001604c81f480070044089801f000600242359363000a03a4524809d269e03041dd40098012044c001927b03ee01a404140098226126c089800d014a0022006c11300171acc04640098226002c00180090146020c37681310022007c17c800d17ea2fe45f980af00f500360018131003e1d22004c53d00e9000e0088113003e04ec006800300120164376808e8013002c0088113003e001407488050cbe26940364003801a044c00f80030caa1a2434780050071000e0068011003e04ec005811313f611940048007000601240368819008201340464049934a2684a6b865f2d92457c01c4041801a044c00f86ed007307040fc818c801b044c052800d0022007c09d811300720bcc15b9205009d00e60068011003e04ec0898bc5009e481423286b9000e024c4b5400b82260104052800b269e044c04680408017010402480410d82044c005846100ba023c03c8039067e1c147c9403980721c147c284471f5d00e601c8fac80bb044c00f8f550216007c7ac40498022007c9b1938702750106089805d23d611ac376804100161184008801f00c6417c740902d000a02c47f9905509ce1adc09892e5009208c4830814d01060b741a78c7680c701743768041001a46d202ec1130016118424d40418226002c23086ed0226010402e8063070501763878113003e003410040418226007c02087010e1e40c424b83ba8083044c00f805d07060eec07b8040801702ec32a8113003e1bb4002808d0776002c060c0af010502ee00680bb0226029424d40bb8226118c00393090226251400f87e32d1a07340c6870f09ca124c7d5400d8022044c0064099813211b40cd40999bfe119c7024093824e0adc15e828d23d100160088113000901b609c812b24110136008801f02761abc358811329fa01b44b5929f022900460898011019204d409c80932db603ac02640938022) (ReplayFast.packedGroup 6 0x4aec07a933706a21704015803b0186036404f80fd020a3d62015c09106a24cdc95d8087259204a401481cb008213240168037032600ac2bd4037818600da020c45d002600de04f811b1eb100ae3a5853f042d006e0048b990012006c1cf812f1086231c0159737166100ae1cf812f108e22c400e80b303c200ac028804100120fc41e480610dda1c6437880770eca00da028c12b0a0a05da015c01d259200ac020c0f50b820024030886a805700241cf80b3025e211c458802b14761bc403180610e3100ae0f083b5073e0074028807502f90076004802b174200745cc402b803e044437681e103b600ac2e085cb00f213940e9853b006f0ed47b8402b803e4cdc0ed811103c200dc07294fd2c9e00ac7b640378dde3ec40938f5880570e7c1ce8bfe803f006c078401d873e36b4468884b025d006e00d80d31839006e1f5839f025e210c3f680c5007900260048119006e019c0158c1c8013007401b806700560024a3c805b19b100260a08409005600dc00e823728f25404004801f00360bc44d58c0318660fb403680388013002405e8eb4806f007400480bd0c42041c04180970057007400480bb00fe00ac38280e901961f541db80e28057007400480bd0c4203bcb5583b710e62004064401d81e200fc00e8079004617040d48009017a08dc780811f1d51008e01f8082803b007401f808300ce005c00480bd00463aa42e58c208047005c015803f046e007c06d8103033e008c032845708260864073803702164b5a015c009007e02f4310823700a605bc06783df0dde02fc4cf8eb115ae040c05b80650262078a00ec03f0a7a020c033801d008201c200ec219003a01b400b8009017a064c01584711d5900ae11b80db018201ac0154067801202f4310867a801300240788017183e03ac01f8add07ca02ccb4e884711620feca9780f901d654f41cf80f500c6019c67740eb80122ddc1fd812480cf00fc96482ef0dda1c647b886f114760ed2004c009012600240338c3928f22b72004c00907f603ac61840098226088409b812d010639dc09983fb073e088c0f38008826f088405c4135852a04547cf413381a6335a089c0d3012d041e1f180be81c71fb406240d189aa0262046c4d10226041a03ac03f01c603440ea403180ea00c2001c0030119019600180648083000c02041318006467a03fc07f0061036600180d8825f5714018412d826e00c2088c003022104a6001821e824f000c0994125890e00c208dc11b0061020604095768247000c252412182a200c208fc0030c61047649d8030822f000c0d94115892200c2089c3cf0061043e0018228810f000c043410b80061542084c5470061041e33c8030820b264c01841038006040a080c7bf006103ee00195dc81f31bcc01840f7825e00c207ac003022d03be49e803081d719bc01840e9824600c2072c0032b49038e00196c081bf548c01840dd81020ad206dc00324950356001961481a757ec01840d180060d32065d19700610326a878030818b369c01840c38006499a060c00323f502fe8a48030817b039401840bb819600c205cc00301b502d6001810481670c2401840ab860e00c204fc0810006039c0558d6d0b2203f418a40638006018a000c081013e275c26283bd000102c60409337082a012489c89a4809f02040278a11125e02c437789a50acd001604080b5000900c6001803080e704640394007800e0642017c02f257502ae07388a6814f019c0af4025804a561a051c119293d025e0338c1c807f000c0c78067007d01ee095857480eb000c03180752e6e2344425809700f6233204bc3e506122d648c68965010655745b5407b8dc622c432d86c110ca1054b9b88d110960c24303945908a202cc8c6808329ca02a4014804e80eb2ddc4568b5280b3540419580970dde04647e6405180a23db202ac3ed12dd011e03d80588047039c44f401f8006041a009c0470bbd002e05080950045002603a800a80071bb4001800900aa1c447d640038006004c00f81eb001201543888f02803f028c02a80090e22377a001c0a30006004c00f81450286115c51080550e22002202ac01f0006028c0a281431f3a376400981eb03e23bfc22b8ed880130024053801f1eb2000c0a181451ba2004c02a81f108ae3b4a009c0130105028e053800880e701cc36081e480e701cc7df409d80ce020a04cc0810be90246004808101ce14b407c404181020102047c72502c501ee0b68173155901be263812480b702040f940559df207ac7ac400d8152003400980ee801b02a4006402fa9fa4cdc06f83bd017e03b4ace400d801a015402d802e801b07fc006405b802614b202ac01300aa3d5c261852c80ab004c0314043867a0082017d04720921df480f402583f60032009c0030146004c1398025274a002400f81ed048e33ec03d84b5005e08e2012c0030389004e00181c50012007c0f680251316010c00180a300de004c06e40258146007c00180090026050c03d81ed00ce115c012808f0386061c376820700aa26042fb805b074e1bbc048899f08e239647f49117218e406477980570d0623ea048c6ef00f60e2c004801f03da0314048804511e2025a048c07b0716002400f81ed018a024447880f081232e840309117218e1554779408f8006002400f81ed0146050cb308a30811b0ba46b28100801b)) (q (ReplayFast.packedGroup 5 0x74af3951f0dce00ac3c88005025602c406e86af1ebd001600b801d00120034002882b0399001600b801d005600140068791005b00640048351266e00a407d80b5005e2712002c01f0012005c00c801d001a579ca8f92bb082a0d2403180290162001400086af01ba03b47ab402b803e002400e92c12bce584ca85402581da02c404c4023803e002400b808b004603b400a801301525a0c01482771389008e0048017003a0064007808b257606e499b841501620264a51807701ca416a003c009003e005c07a8477257606e499b834901fa0084a8f94a30116001a00fc0172aba002200ec0170242002200dc03f002d006610d80098016003c0048019158a00fc09140198016008c004801900360234599401b80122cc400cc0d30079005e0058082802700540a480a902564cdc95d835129fa00d40dc824700de2714009804b01be0ab48994015826a033405294fd001204540e28ba109263e72007c09d0017002400d8015036a045c005801503ba006c0da802b00b202e41d6800e802b006c08c801503c2005c02d819c802f005c00d40158036005c02d801b07da07845858015003256f401991e480330784585801b07da0e848f2821b028e101c9a480af00d1005612b800b8012006c0f0801f003a0284015800b00320eb400a81c9105201843768109245a03ca00cc00b004a00ac00e80a103c249cc0ce822f01ce02040c340158232006a005c009003a007c01580950036002c0f0801907da015404d83ad06b224041e891e705460aa41488015086a0ccc055879105ee2e4a012c009003e00ac00e80950142052c00d800b004a00b40228edf0012006c00f800b003a0254050814b004a00b400b802b00b900b61f68055075a24041e881190071009600d80170056002c0f0802d033a00941f6832106aa046420482a3086900b6015801b03c20eb400b819c8057024c00d40198012006c0da801f1742172c00581e1008a011c777400b801200ec00e802d00561c9400f801b03c20eb40208747009a002c00c818301aa1bb401b400b8a7a04ac04a80a10296002c02880d100bd014623c876703aa19a2026c1950369010600d803b075a00ac00f9535023200240e481090172022201dc01b005a00ac377812b0a7a00740509283042e046400e81e1009a07243a98080805b006c049802c806f04240308196805b006c015808f08061bbc1f6802d25a60e8408c8297086900b600d802b0dde0fb40478725003e0dec97883792ab100ae0e7801a803b01cc00d400f80360464007801c803f006c08c8147001e084c120812b00b2028c00ec6ed121a043c74a401b83c2007400d801f010e) (q (ReplayFast.packedGroup 4 0xb2a001c019002e002400e80010eaa004c99b841500ee00440548049258203b404c835126764aec0dc80f500860bac15693b905820b1c2b585488003005c00480010116000c0028015021a02a43c880ff0059001600f8009002e00040458003257606e4a5195e7002e002401280ff2a15000e00b80090002022c95d81b9082a4b0403b8013004a008c2a4800727710006010800100220052000c009002e007c00d80052bce547c373928500564cdc07092bb0372069407a80a900021b0435782ad0ed20b043938161001e0684005804b004a009c2da800d01ee000a013c0170012007c99b824f1eda035c03e4025803200240128016801f071425e807a8017002400b800f01ea3074053899f0b6a18040eb918e80030004005400d803e006c00e8b6d10f62d92005c01f0012005caf3951f0dce4a14015879101ea223cad5838b0b6a029c0978843118e5cdc001c0170012006c00e80a7170646a465040018012006400b801f003a002c05492bb266e001400195e72a3e1b9c942802b0f2203840d2812b038a141401480b10002132406e889d0692085434c80ad041a0e2c06395ab04a6080c02b800d012e23d4080812f004e210404288310f8a1f0c3d6915922c60a02006c009003a4cdc070811d0012006c0078030800b007c00b80090032) (ReplayFast.packedGroup 1 0x4004959f002d000600480170032105499b835100021d5403b8013267600440548003009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33708 : (runProg 6 (evenMask 217) (s33708,get4 s33708 0) p33708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h60 h62 h64 h80 h84 h86 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7592,(R u1 Z3 1)⟩,⟨Z605,Z4442,Z605,Z605⟩,⟨(R u29 Z1567 29),(R (R Z5433 u22 22) u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6821,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3718,Z7709,Z163⟩,⟨(R Z960 u20 20),(R (R Z4807 u22 22) u86 86),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1814 u103 103),(R Z5561 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z6976,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z4024,Z7808,Z347⟩,⟨Z1201,Z4986,Z1201,Z1201⟩,⟨Z2001,Z5954,Z2001,Z2001⟩,⟨(R u56 Z2841 56),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z492,Z4211,Z492,Z492⟩,⟨Z1408,(R (R Z5157 u102 102) u103 103),Z1408,Z1408⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7636 u108 108),(R u65 Z32 65)⟩,⟨Z671,Z4536,Z671,Z671⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5457 u22 22) u86 86),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),Z6842,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3764,Z7737,(R u84 Z183 84)⟩,⟨(R u84 Z1026 84),Z4863,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1831,(R Z5618 u102 102),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z372,Z4075,Z7833,Z372⟩,⟨(R u93 Z1286 93),Z5036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2046 56),Z6102,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u49 Z2901 49),(R Z7379 u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z510,(R (R Z4316 u22 22) u86 86),Z510,Z510⟩,⟨Z1440,(R (R Z5215 u22 22) u86 86),Z1440,Z1440⟩,⟨Z2231,(R Z6602 u108 108),Z2231,Z2231⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7463 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7656,(R u65 Z65 65)⟩,⟨Z750,(R Z4623 u103 103),Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5489 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z6859,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7754,(R u65 Z239 65)⟩,⟨(R u29 Z1057 29),Z4924,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R (R Z5672 u102 102) u103 103),Z1860,Z1860⟩,⟨Z2628,Z7129,Z2628,Z2628⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4130 u22 22) u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1345,(R (R Z5091 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6214,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2964 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z544,(R (R (R Z4336 u22 22) u86 86) u102 102),Z544,Z544⟩,⟨(R u29 Z1474 29),Z5247,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2252 60),(R Z6741 u108 108),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3339,(R (R Z7480 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,Z7674,(R u1 Z102 1)⟩,⟨Z883,Z4755,Z883,Z883⟩,⟨(R Z1759 u102 102),Z5532,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3983,(R Z7779 u108 108),Z300⟩,⟨Z1171,(R (R Z4960 u22 22) u86 86),Z1171,Z1171⟩,⟨Z1937,(R Z5726 u103 103),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1362,(R Z5118 u102 102),Z1362,Z1362⟩,⟨Z2160,(R (R Z6341 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u127 Z3042 127),(R (R Z7431 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z565,Z4379,Z565,Z565⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R Z7546 u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7606,(R u65 Z20 65)⟩,⟨(R Z615 u108 108),Z4452,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5437 u22 22) u86 86),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2338 45),Z6825,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3735,(R Z7713 u108 108),(R Z167 u20 20)⟩,⟨(R u84 Z970 84),Z4821,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R Z7002 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4050,(R Z7816 u64 64),(R Z351 u103 103)⟩,⟨(R u56 Z1221 56),Z4995,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2032,Z6030,Z2032,Z2032⟩,⟨(R u56 Z2847 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z498,(R Z4222 u103 103),Z498,Z498⟩,⟨Z1412,(R Z5166 u103 103),Z1412,Z1412⟩,⟨Z2198,Z6534,Z2198,Z2198⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7644,(R u1 Z37 1)⟩,⟨Z714,Z4564,Z714,Z714⟩,⟨Z1641,(R (R (R Z5465 u22 22) u86 86) u103 103),Z1641,Z1641⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6846,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3774,(R Z7741 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1031 84),(R Z4878 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1835,(R Z5626 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z380,(R Z4088 u102 102),(R Z7842 u64 64),Z380⟩,⟨Z1304,Z5059,Z1304,Z1304⟩,⟨Z2074,Z6130,Z2074,Z2074⟩,⟨(R u113 Z2934 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,(R (R Z4321 u22 22) u86 86),Z519,Z519⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨(R Z2237 u108 108),(R Z6630 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7661,(R u65 Z69 65)⟩,⟨(R Z772 u80 80),(R Z4630 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5511,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),(R Z6863 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z256,Z3875,(R Z7762 u64 64),Z256⟩,⟨(R u93 Z1088 93),(R Z4929 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1868 u108 108),(R Z5680 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2664 84),(R Z7151 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5095 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2133,(R (R Z6306 u16 16) u80 80),Z2133,Z2133⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7418 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z548,(R (R Z4341 u22 22) u86 86),Z548,Z548⟩,⟨(R u93 Z1484 93),(R Z5260 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,Z6768,Z2257,Z2257⟩,⟨Z3359,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R Z7686 u64 64),(R u65 Z118 65)⟩,⟨(R Z907 u20 20),(R (R Z4769 u22 22) u86 86),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1763 u102 102),Z5536,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2516 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,(R (R Z3991 u22 22) u86 86),Z7783,Z314⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨Z1945,(R (R Z5753 u102 102) u103 103),Z1945,Z1945⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7243,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4170,Z471,Z471⟩,⟨Z1370,(R Z5129 u102 102),Z1370,Z1370⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨(R Z3049 u124 124),(R (R Z7435 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,Z4394,Z573,Z573⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5298,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2318 109),Z6797,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,Z7558,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7610,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4516,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R (R Z5445 u22 22) u86 86) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6829,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3741,Z7720,(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),Z4833,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R Z7026 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,Z4056,(R Z7821 u108 108),Z356⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨Z2037,Z6054,Z2037,Z2037⟩,⟨(R u56 Z2856 56),Z7334,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z502,Z4227,Z502,Z502⟩,⟨(R u60 Z1417 60),Z5178,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2210,Z6550,Z2210,Z2210⟩,⟨(R u127 Z3242 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7648,(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R (R Z4590 u102 102) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1650,(R (R (R (R Z5473 u22 22) u86 86) u102 102) u103 103),Z1650,Z1650⟩,⟨Z2446,Z6850,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7745,(R u1 Z200 1)⟩,⟨(R u84 Z1035 84),Z4907,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1845,Z5638,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,⟨Z1322,(R Z5064 u102 102),Z1322,Z1322⟩,⟨(R (R Z2081 u103 103) u120 120),Z6154,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z529,(R (R Z4326 u22 22) u86 86),Z529,Z529⟩,⟨(R u84 Z1453 84),Z5230,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,⟨Z3321,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7665,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6869,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z275,Z3879,Z7771,Z275⟩,⟨Z1151,(R (R Z4952 u22 22) u86 86),Z1151,Z1151⟩,⟨(R u45 Z1873 45),Z5710,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z7176,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2145,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2145,Z2145⟩,⟨(R Z2997 u126 126),(R (R Z7423 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z556,(R (R Z4346 u22 22) u86 86),Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z5268 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2262 60),(R (R Z6781 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7691,(R u65 Z128 65)⟩,⟨(R Z934 u86 86),(R (R Z4799 u22 22) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1783,Z5544,Z1783,Z1783⟩,⟨(R u113 Z2521 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z4007,(R Z7798 u108 108),Z320⟩,⟨Z1190,Z4972,Z1190,Z1190⟩,⟨Z1978,(R (R Z5790 u102 102) u103 103),Z1978,Z1978⟩,⟨Z2787,Z7280,Z2787,Z2787⟩⟩,⟨⟨Z477,(R (R Z4195 u22 22) u86 86),Z477,Z477⟩,⟨Z1384,Z5133,Z1384,Z1384⟩,⟨Z2181,Z6390,Z2181,Z2181⟩,⟨(R u60 Z3060 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z580,Z4423,Z580,Z580⟩,⟨(R u93 Z1532 93),(R (R Z5421 u22 22) u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6806,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7570,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,Z7624,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z5449 u22 22) u86 86),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2384 45),Z6834,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3760,Z7733,(R u84 Z179 84)⟩,⟨(R u84 Z1022 84),Z4852,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨Z2575,Z7060,Z2575,Z2575⟩⟩,⟨⟨Z363,Z4067,(R (R Z7826 u64 64) u108 108),Z363⟩,⟨(R u29 Z1266 29),(R Z5023 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2042 56),Z6078,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7354,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z506,Z4234,Z506,Z506⟩,⟨Z1425,(R (R Z5211 u22 22) u86 86),Z1425,Z1425⟩,⟨Z2214,(R Z6574 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3254 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7652,(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R Z4596 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1656 u80 80),(R (R (R Z5481 u22 22) u86 86) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z7749 u108 108),(R u65 Z226 65)⟩,⟨(R u84 Z1039 84),(R Z4912 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,Z5656,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z7112,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z398,Z4100,Z398,Z398⟩,⟨Z1330,Z5068,Z1330,Z1330⟩,⟨(R u45 Z2095 45),Z6194,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z539,(R (R Z4332 u22 22) u86 86),Z539,Z539⟩,⟨(R u29 Z1469 29),(R Z5239 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2248 60),Z6719,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3328,(R (R Z7475 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7669 u108 108),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4741,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5523 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6875,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3975,(R Z7775 u64 64),(R (R Z296 u86 86) u102 102)⟩,⟨Z1158,(R (R Z4956 u22 22) u86 86),Z1158,Z1158⟩,⟨Z1930,(R Z5718 u102 102),Z1930,Z1930⟩,⟨(R Z2731 u125 125),(R (R Z7194 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4159 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5107 u103 103),Z1357,Z1357⟩,⟨Z2156,(R (R Z6330 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3009 60),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z561,(R (R Z4352 u22 22) u86 86),Z561,Z561⟩,⟨(R u93 Z1494 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3397,(R Z7521 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7699,Z141⟩,⟨Z955,(R (R Z4803 u22 22) u86 86),Z955,Z955⟩,⟨Z1799,(R Z5553 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z332,(R Z4018 u103 103),(R (R Z7802 u64 64) u108 108),Z332⟩,⟨Z1197,Z4981,Z1197,Z1197⟩,⟨Z1989,(R Z5802 u102 102),Z1989,Z1989⟩,⟨(R u56 Z2797 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z486,Z4203,Z486,Z486⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z6434,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3067 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4434 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5425 u22 22) u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),(R Z6811 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7588,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7597,(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4443,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5434 u22 22) u86 86) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6822 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z164 u20 20),Z3719,Z7710,(R Z164 u20 20)⟩,⟨(R u84 Z967 84),(R (R Z4808 u22 22) u86 86),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1815,Z5566,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6987,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4027,Z7809,(R Z348 u103 103)⟩,⟨Z1209,Z4991,Z1209,Z1209⟩,⟨Z2002,(R (R Z5970 u16 16) u80 80),Z2002,Z2002⟩,⟨(R u56 Z2843 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z495,Z4215,Z495,Z495⟩,⟨Z1409,(R Z5158 u102 102),Z1409,Z1409⟩,⟨Z2191,Z6474,Z2191,Z2191⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7641,(R u65 Z34 65)⟩,⟨(R Z692 u16 16),(R Z4556 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5458 u22 22) u86 86),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6843,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3765,Z7738,(R u84 Z184 84)⟩,⟨(R u84 Z1027 84),(R (R Z4868 u102 102) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1832,(R Z5619 u102 102),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4079,Z7834,(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),Z5037,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),(R (R Z6110 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2913 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z511,(R (R Z4317 u22 22) u86 86),Z511,Z511⟩,⟨(R u84 Z1441 84),(R (R Z5216 u22 22) u86 86),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z6609,Z2232,Z2232⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7464 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7657,(R u65 Z66 65)⟩,⟨Z767,(R Z4624 u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5494 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),Z6860,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z244,Z3868,(R Z7758 u64 64),Z244⟩,⟨(R Z1065 u22 22),Z4925,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1863,(R Z5673 u102 102),Z1863,Z1863⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7145 u108 108),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4131 u22 22) u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1346,(R (R Z5092 u22 22) u86 86),Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z6222,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2965 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z545,(R (R (R Z4338 u22 22) u86 86) u103 103),Z545,Z545⟩,⟨(R u29 Z1475 29),(R Z5249 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2254 60),Z6745,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3351,(R (R Z7481 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7678,(R u1 Z104 1)⟩,⟨(R (R Z904 u20 20) u22 22),Z4758,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R Z1760 u102 102),(R Z5533 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2513 113),Z6912,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z3984,(R Z7780 u108 108),Z308⟩,⟨Z1172,(R (R Z4961 u22 22) u86 86),Z1172,Z1172⟩,⟨Z1940,(R Z5727 u103 103),Z1940,Z1940⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,⟨Z1363,(R Z5119 u103 103),Z1363,Z1363⟩,⟨Z2161,(R (R Z6342 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u127 Z3043 127),(R (R Z7432 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z567,(R Z4385 u102 102),Z567,Z567⟩,⟨(R u29 Z1503 29),(R Z5287 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3418,(R Z7547 u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7607,(R u65 Z21 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4479 u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R (R Z5438 u22 22) u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6826,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z172,Z3737,(R Z7715 u108 108),Z172⟩,⟨Z979,(R Z4829 u102 102),Z979,Z979⟩,⟨Z1820,(R Z5589 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R Z7009 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4051,(R Z7818 u108 108),(R Z352 u103 103)⟩,⟨(R (R Z1222 u20 20) u22 22),Z4997,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨(R u56 Z2033 56),Z6034,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2850 56),Z7309,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z499,(R Z4223 u103 103),Z499,Z499⟩,⟨Z1413,(R Z5167 u103 103),Z1413,Z1413⟩,⟨Z2199,Z6538,Z2199,Z2199⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z7645 u108 108),(R u1 Z38 1)⟩,⟨Z715,Z4567,Z715,Z715⟩,⟨Z1643,(R (R Z5466 u22 22) u86 86),Z1643,Z1643⟩,⟨(R u109 Z2421 109),(R Z6847 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z189,Z3823,Z7742,Z189⟩,⟨(R u84 Z1032 84),Z4884,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1836,(R Z5627 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,(R Z4089 u103 103),Z7843,Z382⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6134,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2939 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z522,(R (R Z4322 u22 22) u86 86),Z522,Z522⟩,⟨(R u84 Z1447 84),Z5225,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2238 u108 108),(R (R Z6650 u64 64) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7662,(R u65 Z70 65)⟩,⟨(R Z773 u80 80),(R Z4632 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6864 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z3876,(R Z7765 u64 64),Z262⟩,⟨(R Z1091 u86 86),Z4930,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1869 u108 108),(R Z5682 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2670 84),(R Z7153 u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z414 1),Z4147,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5096 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2136,(R (R Z6310 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7419 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z550,(R (R Z4342 u22 22) u86 86),Z550,Z550⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2258 60),Z6774,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3366,(R (R Z7486 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R Z7687 u64 64),(R u65 Z125 65)⟩,⟨(R Z908 u22 22),Z4773,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z315,(R (R Z3992 u22 22) u86 86),(R Z7786 u64 64),Z315⟩,⟨Z1184,Z4969,Z1184,Z1184⟩,⟨Z1946,(R Z5754 u102 102),Z1946,Z1946⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z7258 u108 108),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z472,Z4171,Z472,Z472⟩,⟨Z1380,(R Z5130 u103 103),Z1380,Z1380⟩,⟨Z2172,Z6362,Z2172,Z2172⟩,⟨(R u60 Z3054 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z574,Z4398,Z574,Z574⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5418 u22 22) u86 86),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),(R Z6799 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R Z7611 u64 64),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4517 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5446 u22 22) u86 86) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6830,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨Z176,Z3756,Z7721,Z176⟩,⟨(R u84 Z1019 84),Z4844,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,(R Z5599 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z7028,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,(R (R Z4062 u22 22) u86 86),(R (R Z7822 u64 64) u108 108),Z357⟩,⟨(R u84 Z1244 84),Z5007,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 Z2038 56),Z6058,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2859 56),(R Z7336 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z503,Z4228,Z503,Z503⟩,⟨Z1419,(R (R Z5208 u22 22) u86 86),Z1419,Z1419⟩,⟨Z2211,Z6554,Z2211,Z2211⟩,⟨(R u127 Z3244 127),(R (R Z7456 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7649,(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R (R Z4591 u102 102) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1653 u80 80),(R (R (R Z5474 u22 22) u86 86) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2456 u64 64),Z6851,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,Z7746,(R u1 Z207 1)⟩,⟨(R u84 Z1036 84),Z4908,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z389,Z4095,Z389,Z389⟩,⟨Z1327,(R Z5065 u103 103),Z1327,Z1327⟩,⟨Z2083,(R (R Z6174 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 Z2950 60),(R (R Z7406 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z530,(R (R Z4327 u22 22) u86 86),Z530,Z530⟩,⟨(R u84 Z1456 84),Z5236,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2244,Z6682,Z2244,Z2244⟩,⟨Z3323,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7666 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5516,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6870,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z284,Z3881,Z7772,Z284⟩,⟨Z1152,(R (R Z4953 u22 22) u86 86),Z1152,Z1152⟩,⟨Z1894,Z5711,Z1894,Z1894⟩,⟨(R u113 Z2713 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4155 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨Z2150,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2150,Z2150⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7424 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R (R Z4347 u22 22) u86 86),Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z5269 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,Z7501,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7692,(R u65 Z129 65)⟩,⟨Z936,(R (R Z4800 u22 22) u86 86),Z936,Z936⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨Z2522,(R (R Z6937 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z328,Z4008,(R Z7799 u108 108),Z328⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨Z1982,(R (R Z5791 u102 102) u103 103),Z1982,Z1982⟩,⟨(R u56 Z2790 56),Z7284,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z478,(R (R Z4196 u22 22) u86 86),Z478,Z478⟩,⟨Z1385,Z5138,Z1385,Z1385⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R Z5422 u22 22) u86 86) u102 102),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u109 Z2326 109),Z6807,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7633,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4527,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1628 u64 64),(R (R Z5454 u22 22) u86 86),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2386 45),Z6839,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z180,Z3761,(R Z7734 u108 108),Z180⟩,⟨(R u84 Z1023 84),Z4854,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,Z5610,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z365,Z4070,(R Z7830 u108 108),Z365⟩,⟨(R u29 Z1267 29),(R Z5029 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2043,Z6082,Z2043,Z2043⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7369 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z507,Z4236,Z507,Z507⟩,⟨(R u60 Z1426 60),(R (R Z5212 u22 22) u86 86),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2215,Z6578,Z2215,Z2215⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7653 u108 108),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R Z4599 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1657 u80 80),(R (R (R Z5482 u22 22) u86 86) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6856 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7750 u108 108),(R u65 Z227 65)⟩,⟨(R u84 Z1040 84),(R Z4913 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1854,Z5658,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z7113,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4104,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1336,(R (R Z5088 u22 22) u86 86),Z1336,Z1336⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7411 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z541,(R (R (R Z4333 u22 22) u86 86) u102 102),Z541,Z541⟩,⟨(R u29 Z1470 29),Z5240,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2249,(R (R Z6733 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3333,(R (R Z7476 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R Z7671 u108 108),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4743 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5524 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2509 113),(R Z6877 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3976,(R Z7776 u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1161,(R (R (R Z4957 u22 22) u86 86) u102 102),Z1161,Z1161⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,⟨Z2734,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R Z4160 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5108,Z1358,Z1358⟩,⟨Z2157,(R (R Z6334 u16 16) u80 80),Z2157,Z2157⟩,⟨(R Z3025 u63 63),(R (R Z7428 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z562,Z4370,Z562,Z562⟩,⟨(R u93 Z1496 93),(R Z5278 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3399,(R Z7524 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3713,(R Z7705 u108 108),Z146⟩,⟨(R Z957 u20 20),(R (R (R Z4804 u22 22) u86 86) u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1800,(R Z5554 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,(R Z4019 u103 103),Z7803,Z334⟩,⟨Z1198,(R Z4982 u102 102),Z1198,Z1198⟩,⟨Z1998,(R Z5818 u103 103),Z1998,Z1998⟩,⟨(R u127 Z2828 127),(R (R Z7296 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z488,Z4206,Z488,Z488⟩,⟨Z1402,(R Z5148 u102 102),Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6454,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3068 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z593,(R Z4435 u102 102),Z593,Z593⟩,⟨(R u29 Z1556 29),(R (R Z5426 u22 22) u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z6813,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7589,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7598 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4444,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R (R (R Z5435 u22 22) u86 86) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),Z6823,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3721,(R Z7711 u64 64),(R Z165 u20 20)⟩,⟨(R u84 Z968 84),Z4813,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),Z5567,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6991 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4028,(R Z7811 u64 64),(R Z349 u103 103)⟩,⟨(R u56 Z1210 56),(R Z4993 u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u56 Z2844 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z496,(R Z4219 u102 102),Z496,Z496⟩,⟨Z1410,(R Z5159 u102 102),Z1410,Z1410⟩,⟨Z2194,Z6494,Z2194,Z2194⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7642 u64 64),Z35⟩,⟨(R Z694 u16 16),(R Z4559 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1637,(R (R Z5459 u22 22) u86 86),Z1637,Z1637⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6844,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z185,Z3767,Z7739,Z185⟩,⟨(R u84 Z1028 84),(R Z4871 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1833,(R Z5620 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4080,Z7840,(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),Z5042,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2049 56),Z6114,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2921 113),Z7389,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R (R Z4318 u22 22) u86 86),Z512,Z512⟩,⟨Z1442,(R (R Z5217 u22 22) u86 86),Z1442,Z1442⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,⟨(R u127 Z3300 127),(R (R Z7465 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7658,(R u65 Z67 65)⟩,⟨Z768,(R Z4627 u103 103),Z768,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5509,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6861,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3873,Z7759,Z247⟩,⟨(R u93 Z1082 93),Z4926,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),(R Z5674 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7147,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4132 u22 22) u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,(R (R (R Z5093 u22 22) u86 86) u102 102),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R (R (R Z7416 u16 16) u80 80) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z546,(R (R (R Z4339 u22 22) u86 86) u103 103),Z546,Z546⟩,⟨(R u29 Z1477 29),Z5253,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2255,(R (R Z6749 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3352,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7679,(R u65 Z115 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4759 u102 102),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R Z1761 u102 102),(R Z5534 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2514 113),(R Z6925 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,(R (R Z3989 u22 22) u86 86),(R (R Z7781 u64 64) u108 108),Z309⟩,⟨Z1173,Z4966,Z1173,Z1173⟩,⟨Z1942,Z5733,Z1942,Z1942⟩,⟨(R u62 Z2751 62),Z7227,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,⟨Z1368,Z5120,Z1368,Z1368⟩,⟨Z2162,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2162,Z2162⟩,⟨(R u127 Z3044 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z568,(R Z4390 u103 103),Z568,Z568⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5292,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2315 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3420,(R (R Z7551 u64 64) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7608,(R u65 Z22 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4483 u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1591 93),(R (R Z5443 u22 22) u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6827,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3738,(R Z7716 u108 108),(R u84 Z173 84)⟩,⟨Z988,(R Z4830 u103 103),Z988,Z988⟩,⟨Z1821,(R Z5590 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z7017 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z4052,(R Z7819 u108 108),Z353⟩,⟨(R u84 Z1232 84),(R Z5003 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2034,(R (R Z6042 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u56 Z2852 56),Z7320,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z500,(R Z4224 u103 103),Z500,Z500⟩,⟨Z1414,Z5172,Z1414,Z1414⟩,⟨Z2204,(R Z6542 u108 108),Z2204,Z2204⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z7646,(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4572,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z5467 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6848,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z194,Z3826,Z7743,Z194⟩,⟨(R u84 Z1033 84),Z4904,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,(R Z4091 u103 103),(R Z7847 u64 64),Z383⟩,⟨Z1317,Z5062,Z1317,Z1317⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6138,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R Z2942 u125 125),(R (R Z7401 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z524,(R (R Z4324 u22 22) u86 86),Z524,Z524⟩,⟨(R u84 Z1450 84),(R Z5226 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2239 u108 108),Z6654,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7663,(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z4651,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6865 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z265,Z3877,(R Z7769 u108 108),Z265⟩,⟨Z1148,Z4931,Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z5688,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7157 u64 64) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,(R (R Z5097 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2138,(R (R Z6314 u16 16) u80 80),Z2138,Z2138⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7421 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z551,(R (R Z4343 u22 22) u86 86),Z551,Z551⟩,⟨(R u93 Z1486 93),Z5262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),(R Z6778 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3372,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,Z7688,(R u65 Z126 65)⟩,⟨(R u84 Z923 84),(R Z4775 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1770,(R Z5542 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z316,Z3994,Z7788,Z316⟩,⟨Z1186,(R Z4970 u102 102),Z1186,Z1186⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R Z7272 u108 108),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4193 u22 22) u86 86),Z475,Z475⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨Z2179,(R Z6374 u108 108),Z2179,Z2179⟩,⟨(R u60 Z3055 60),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z575,Z4399,Z575,Z575⟩,⟨(R u93 Z1527 93),(R (R Z5419 u22 22) u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6801,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7568,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7612 u108 108),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4519 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5447 u22 22) u86 86),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2382,Z6831,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z177 84),Z3758,Z7724,(R u84 Z177 84)⟩,⟨(R u84 Z1020 84),(R Z4850 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1825,(R Z5600 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R Z7030 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,(R (R Z4063 u22 22) u86 86),(R Z7823 u108 108),Z359⟩,⟨(R (R Z1251 u86 86) u120 120),Z5014,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2039,Z6062,Z2039,Z2039⟩,⟨(R (R u56 Z2861 56) u64 64),Z7341,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z504,Z4231,Z504,Z504⟩,⟨(R u60 Z1420 60),(R (R Z5209 u22 22) u86 86),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,⟨(R u127 Z3245 127),(R (R Z7457 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7650,(R u1 Z43 1)⟩,⟨Z722,(R (R Z4592 u102 102) u103 103),Z722,Z722⟩,⟨Z1654,(R (R (R Z5475 u22 22) u86 86) u102 102),Z1654,Z1654⟩,⟨(R Z2457 u16 16),Z6852,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z218,Z3854,(R Z7747 u64 64),Z218⟩,⟨(R u84 Z1037 84),Z4909,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1848,(R Z5654 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,Z4096,Z392,Z392⟩,⟨Z1328,Z5066,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2953 62),(R (R Z7408 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z531,(R (R Z4329 u22 22) u86 86),Z531,Z531⟩,⟨(R Z1462 u124 124),Z5237,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2245 60),(R Z6686 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7667 u108 108),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4734,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3946,Z7773,(R Z294 u86 86)⟩,⟨Z1154,(R (R Z4954 u22 22) u86 86),Z1154,Z1154⟩,⟨(R u109 Z1917 109),Z5712,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨Z2151,(R (R Z6326 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2999,(R (R Z7425 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z559,(R (R Z4350 u22 22) u86 86),Z559,Z559⟩,⟨(R u93 Z1491 93),Z5270,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3393,(R Z7511 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z7697,(R u65 Z130 65)⟩,⟨Z953,(R (R Z4801 u22 22) u86 86),Z953,Z953⟩,⟨Z1788,(R (R Z5551 u102 102) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,(R Z4015 u102 102),(R Z7800 u108 108),Z329⟩,⟨Z1195,Z4979,Z1195,Z1195⟩,⟨Z1983,(R Z5796 u102 102),Z1983,Z1983⟩,⟨(R u56 Z2791 56),(R Z7291 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z483,Z4198,Z483,Z483⟩,⟨Z1389,(R Z5139 u102 102),Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z6414,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3062 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z585,Z4427,Z585,Z585⟩,⟨Z1553,(R (R (R Z5423 u22 22) u86 86) u103 103),Z1553,Z1553⟩,⟨(R (R u109 Z2328 109) u125 125),Z6808,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,Z7634,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4528,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5455 u22 22) u86 86) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z6840,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3762,Z7735,(R u84 Z181 84)⟩,⟨(R u84 Z1024 84),(R Z4859 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1829,Z5612,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z4071,(R (R Z7831 u64 64) u108 108),Z366⟩,⟨Z1278,(R Z5030 u103 103),Z1278,Z1278⟩,⟨(R u56 Z2044 56),Z6086,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7375,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z508,(R (R Z4313 u22 22) u86 86),Z508,Z508⟩,⟨(R u60 Z1429 60),(R (R (R Z5213 u22 22) u86 86) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6582,Z2229,Z2229⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,Z7654,(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4602 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1658 u80 80),(R (R (R Z5483 u22 22) u86 86) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6857,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7751 u108 108),(R u65 Z232 65)⟩,⟨(R u84 Z1041 84),Z4916,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1856,(R Z5664 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7115,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4123,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1341,(R (R Z5089 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z6202,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z542,(R (R (R Z4334 u22 22) u86 86) u102 102),Z542,Z542⟩,⟨(R u29 Z1471 29),Z5241,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),Z6734,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3335,(R (R Z7477 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R (R Z7672 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4744,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R Z6882 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3980,(R Z7777 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,(R (R (R Z4958 u22 22) u86 86) u103 103),Z1167,Z1167⟩,⟨Z1934,(R Z5720 u102 102),Z1934,Z1934⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7197 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨Z2158,(R (R Z6337 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u127 Z3037 127),(R (R Z7429 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z563,Z4374,Z563,Z563⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5279 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2306 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3410,(R Z7530 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z159,Z3715,Z7706,Z159⟩,⟨(R Z958 u20 20),(R (R (R Z4805 u22 22) u86 86) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1812 u103 103),(R Z5559 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,(R Z4020 u103 103),Z7804,Z340⟩,⟨Z1199,(R Z4983 u103 103),Z1199,Z1199⟩,⟨Z1999,(R Z5823 u103 103),Z1999,Z1999⟩,⟨(R u127 Z2831 127),(R (R Z7298 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z489,Z4207,Z489,Z489⟩,⟨Z1406,(R Z5149 u103 103),Z1406,Z1406⟩,⟨Z2187,Z6462,Z2187,Z2187⟩,⟨(R u60 Z3072 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z594,(R Z4436 u102 102),Z594,Z594⟩,⟨(R u29 Z1564 29),(R (R Z5431 u22 22) u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6819,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R Z7590 u108 108),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z7605 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z614 u80 80) u108 108),Z4447,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),(R (R Z5436 u22 22) u86 86),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6824,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z166 u20 20),Z3733,(R Z7712 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z969 84),Z4816,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6994 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4032,(R Z7814 u64 64),(R Z350 u103 103)⟩,⟨(R u56 Z1211 56),(R Z4994 u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2031,Z6010,Z2031,Z2031⟩,⟨(R u56 Z2846 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z497,(R Z4220 u102 102),Z497,Z497⟩,⟨Z1411,(R Z5165 u103 103),Z1411,Z1411⟩,⟨Z2197,Z6514,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,Z7643,(R u1 Z36 1)⟩,⟨(R Z695 u16 16),(R Z4560 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1639,(R (R (R Z5464 u22 22) u86 86) u102 102),Z1639,Z1639⟩,⟨(R u109 Z2412 109),Z6845,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3773,(R Z7740 u64 64),(R u84 Z186 84)⟩,⟨(R u84 Z1030 84),(R Z4876 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,(R Z5625 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4087 u102 102),(R Z7841 u64 64),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z5058 u22 22) u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2050 56),Z6118,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2933 113),(R Z7391 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,(R (R Z4320 u22 22) u86 86),Z518,Z518⟩,⟨(R u84 Z1444 84),Z5222,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2236 u108 108),Z6618,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7466 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R Z7660 u108 108),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),(R Z4628 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z249,Z3874,Z7760,Z249⟩,⟨(R u93 Z1083 93),(R Z4928 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),(R Z5675 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7148,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1348,(R (R (R Z5094 u22 22) u86 86) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R (R Z7417 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z547,(R (R (R Z4340 u22 22) u86 86) u103 103),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5259 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2256 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3357,(R (R Z7484 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R Z7681 u64 64),(R u65 Z116 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4760 u103 103),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1762,Z5535,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6927,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z310,(R (R Z3990 u22 22) u86 86),Z7782,Z310⟩,⟨Z1177,Z4967,Z1177,Z1177⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7231 u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z470,Z4168,Z470,Z470⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨Z3045,(R (R Z7434 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z569,(R Z4391 u103 103),Z569,Z569⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,Z7557,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7609,(R u65 Z23 65)⟩,⟨Z618,Z4487,Z618,Z618⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5444 u22 22) u86 86),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2359 109),(R Z6828 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z174,Z3739,(R (R Z7717 u64 64) u108 108),Z174⟩,⟨(R u84 Z1017 84),Z4831,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z4055,(R Z7820 u108 108),Z354⟩,⟨(R u84 Z1233 84),(R Z5004 u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u56 Z2036 56),Z6046,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2853 56),Z7332,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z501,Z4226,Z501,Z501⟩,⟨Z1416,Z5173,Z1416,Z1416⟩,⟨Z2209,Z6546,Z2209,Z2209⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,Z7647,(R u1 Z40 1)⟩,⟨(R Z719 u80 80),(R (R Z4589 u102 102) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1647,(R (R Z5468 u22 22) u86 86),Z1647,Z1647⟩,⟨Z2435,(R Z6849 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3827,Z7744,(R u1 Z195 1)⟩,⟨(R u84 Z1034 84),(R (R Z4906 u22 22) u86 86),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1838,Z5633,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,(R Z4092 u103 103),(R Z7852 u64 64),Z385⟩,⟨Z1321,Z5063,Z1321,Z1321⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6150,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2946,(R (R Z7403 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z525,(R (R Z4325 u22 22) u86 86),Z525,Z525⟩,⟨Z1451,(R Z5227 u103 103),Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z6674,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7664,Z87⟩,⟨Z776,Z4652,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5514,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3878,Z7770,(R Z270 u22 22)⟩,⟨Z1149,Z4932,Z1149,Z1149⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1352,Z5102,Z1352,Z1352⟩,⟨Z2144,(R (R Z6318 u16 16) u80 80),Z2144,Z2144⟩,⟨(R Z2996 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4344 u22 22) u86 86),Z555,Z555⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2261 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3373,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7689,(R u65 Z127 65)⟩,⟨(R u84 Z924 84),Z4779,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1782,(R Z5543 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z317,Z3998,(R Z7797 u108 108),Z317⟩,⟨Z1187,(R Z4971 u103 103),Z1187,Z1187⟩,⟨Z1949,(R (R Z5789 u102 102) u103 103),Z1949,Z1949⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R Z7275 u108 108),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z476,(R (R Z4194 u22 22) u86 86),Z476,Z476⟩,⟨Z1383,Z5132,Z1383,Z1383⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨(R u60 Z3056 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,Z4402,Z579,Z579⟩,⟨(R u93 Z1529 93),(R (R Z5420 u22 22) u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z6805 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7569,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7613 u108 108),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4520 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,(R (R Z5448 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6833,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z178,Z3759,Z7730,Z178⟩,⟨(R u84 Z1021 84),(R Z4851 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,(R (R Z4064 u22 22) u86 86),(R Z7824 u108 108),Z360⟩,⟨(R u29 Z1255 29),(R (R Z5021 u102 102) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2040 56),Z6070,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7345,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z505,Z4232,Z505,Z505⟩,⟨(R u60 Z1423 60),(R (R Z5210 u22 22) u86 86),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2213,Z6570,Z2213,Z2213⟩,⟨(R u127 Z3246 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R Z7651 u64 64),(R u1 Z44 1)⟩,⟨Z724,(R Z4595 u102 102),Z724,Z724⟩,⟨(R Z1655 u80 80),(R (R (R Z5476 u22 22) u86 86) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6853,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R Z7748 u108 108),(R u65 Z221 65)⟩,⟨(R u84 Z1038 84),Z4911,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,(R Z5655 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7108,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z4099,Z395,Z395⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨(R u45 Z2090 45),Z6190,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7409 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z536,(R (R Z4330 u22 22) u86 86),Z536,Z536⟩,⟨(R u29 Z1468 29),(R Z5238 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,(R (R Z6716 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3326,(R (R Z7474 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7668 u108 108),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4736 u22 22) u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z6874,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3973,Z7774,(R Z295 u102 102)⟩,⟨Z1155,(R (R Z4955 u22 22) u86 86),Z1155,Z1155⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5717 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4158 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5106 u102 102),Z1356,Z1356⟩,⟨Z2152,(R (R Z6329 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u60 Z3003 60),(R (R Z7426 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z560,(R (R Z4351 u22 22) u86 86),Z560,Z560⟩,⟨(R u93 Z1493 93),Z5272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,Z7517,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R Z7698 u108 108),Z139⟩,⟨Z954,(R (R Z4802 u22 22) u86 86),Z954,Z954⟩,⟨Z1789,(R Z5552 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,(R Z4016 u102 102),(R Z7801 u108 108),Z331⟩,⟨Z1196,Z4980,Z1196,Z1196⟩,⟨Z1984,(R Z5797 u102 102),Z1984,Z1984⟩,⟨(R u56 Z2794 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z484,Z4202,Z484,Z484⟩,⟨Z1394,(R Z5140 u103 103),Z1394,Z1394⟩,⟨(R Z2184 u108 108),Z6430,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3066 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4433 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5424 u22 22) u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,Z6810,Z2329,Z2329⟩,⟨Z3460,Z7580,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3542,Z7635,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4531,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5456 u22 22) u86 86) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6841 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z182,Z3763,Z7736,Z182⟩,⟨(R u84 Z1025 84),Z4861,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1830,(R (R Z5617 u102 102) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z4073,(R (R Z7832 u64 64) u108 108),Z369⟩,⟨(R u93 Z1281 93),(R Z5031 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,Z6090,Z2045,Z2045⟩,⟨(R u49 Z2895 49),(R Z7378 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,(R (R Z4314 u22 22) u86 86),Z509,Z509⟩,⟨(R u60 Z1432 60),(R (R (R Z5214 u22 22) u86 86) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z6590,Z2230,Z2230⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7462 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7655,(R u65 Z64 65)⟩,⟨(R Z748 u16 16),(R Z4604 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1659,(R (R Z5488 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2469,Z6858,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R (R Z7753 u64 64) u108 108),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z4922 u22 22) u86 86),Z1042,Z1042⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z7120,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,⟨Z1343,(R (R Z5090 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z6206 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R (R Z7413 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,(R (R (R Z4335 u22 22) u86 86) u102 102),Z543,Z543⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2251,Z6736,Z2251,Z2251⟩,⟨Z3337,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,Z7673,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4753 u22 22) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3982,(R Z7778 u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨Z1170,(R (R Z4959 u22 22) u86 86),Z1170,Z1170⟩,⟨Z1936,(R Z5725 u103 103),Z1936,Z1936⟩,⟨(R u62 Z2742 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨Z2159,(R (R Z6338 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u127 Z3038 127),(R (R Z7430 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z564,Z4378,Z564,Z564⟩,⟨Z1500,(R Z5285 u103 103),Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6788 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3412,(R Z7532 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3716,Z7707,(R Z162 u20 20)⟩,⟨(R Z959 u20 20),(R (R Z4806 u22 22) u86 86),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1813 u103 103),(R Z5560 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6973,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z4023,Z7806,Z343⟩,⟨Z1200,Z4985,Z1200,Z1200⟩,⟨Z2000,Z5838,Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7299 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4210,Z491,Z491⟩,⟨Z1407,Z5150,Z1407,Z1407⟩,⟨(R Z2188 u108 108),(R Z6466 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z599,(R Z4439 u103 103),Z599,Z599⟩,⟨(R u29 Z1565 29),(R (R Z5432 u22 22) u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z6820,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7591,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33708 ok33708)
