import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1753174) (lf 57349) (lf 57349)) (node (lf 105014031999119) (lf 118760544075846) (lf 105014031999119) (lf 105014031999119)) (lf 1044953874296258756) (lf 1112522164304265398)) (node (node (lf 110510650499207) (lf 10403020812) (lf 110510650499207) (lf 110510650499207)) (lf 3154485265) (lf 119311441649815) (lf 3391797)) (node (node (lf 1140973581) (lf 1071946881670430756) (lf 1140973581) (lf 1140973581)) (lf 9076626847213796245654) (lf 193520556769360) (lf 5829873768000938803216)) (node (node (lf 118209782145171) (lf 1107960283043332104) (lf 118209782145171) (lf 118209782145171)) (lf 12819292319) (lf 1080992019110461640) (lf 86871887822876))) (node (node (node (lf 2483134469) (lf 131952938975276) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 129757942218856) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1495254455284170764) (lf 16443613405)) (node (node (lf 13624254603) (lf 738675560569667598) (lf 13624254603) (lf 13624254603)) (lf 12282388627) (lf 5973401625) (lf 3293511)) (node (node (lf 1543675923) (lf 1071957876786708536) (lf 1543675923) (lf 1543675923)) (lf 106115288703129) (lf 133056612319460) (lf 105562780467216)) (node (node (lf 48929945346057) (lf 140746884251660) (lf 48929945346057) (lf 48929945346057)) (lf 15302459589) (lf 16175177957) (lf 95667980976156))) (node (node (node (lf 1105927) (lf 8855337974269622157364) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 1107993268392165444) (lf 11745452171) (lf 11745452171)) (lf 5436416017) (lf 3547567)) (node (node (lf 95117487743109) (lf 891797948303196180) (lf 95117487743109) (lf 95117487743109)) (lf 103916265447589) (lf 778323) (lf 3318163)) (node (node (lf 99516071190675) (lf 118753162035227) (lf 99516071190675) (lf 99516071190675)) (lf 1564827) (lf 16443547845) (lf 8855301925681393827856)) (node (node (lf 119307280490633) (lf 107762206408726) (lf 119307280490633) (lf 119307280490633)) (lf 1646665) (lf 7584211053) (lf 6715389548831227346974))) (node (node (node (lf 11208351879) (lf 131954818023496) (lf 11208351879) (lf 11208351879)) (lf 1062952877763674252) (lf 5973254165) (lf 3522845)) (node (node (lf 87420906365063) (lf 13288824902) (lf 87420906365063) (lf 87420906365063)) (lf 93696104730989123407855638) (lf 15101304989) (lf 3309935)) (node (node (lf 47830836387863) (lf 101164197019656) (lf 47830836387863) (lf 47830836387863)) (lf 12685058221) (lf 15638257863) (lf 131951596797976)) (node (node (lf 10478020865789331144716) (lf 12348686392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 57729259970569) (lf 16443662515) (lf 105564659515436)))) (node (node (node (node (lf 1138821) (lf 7379481350381815316524) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 15570108496) (lf 999903581552459918) (lf 999903581552459918)) (lf 1044953874296242312) (lf 7986815065)) (node (node (lf 110511187370117) (lf 882790748511567884) (lf 110511187370117) (lf 110511187370117)) (lf 7583686673) (lf 8191327264458147414166) (lf 3424567)) (node (node (lf 5435957263) (lf 882796796832153638) (lf 5435957263) (lf 5435957263)) (lf 35737953558581) (lf 1153045214564942040) (lf 6641530507245635469328)) (node (node (lf 118209782145159) (lf 82472767504396) (lf 118209782145159) (lf 118209782145159)) (lf 1441187619047702584) (lf 7449976939) (lf 86871887822876))) (node (node (node (lf 4630814725) (lf 7896026214343152943150) (lf 4630814725) (lf 4630814725)) (node (lf 1324114369164140550) (lf 130857722298476) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 16040845511) (lf 140753327849660)) (node (node (lf 1155085) (lf 85221681266702) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 729113) (lf 3440973)) (node (node (lf 12013723795) (lf 972885282054144068) (lf 12013723795) (lf 12013723795)) (lf 105565532881048) (lf 7047258149) (lf 6420241635954756255760)) (node (node (lf 48932092846101) (lf 135249460641806) (lf 48932092846101) (lf 48932092846101)) (lf 15302434948) (lf 1080994218402152620) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 1153049061109858372) (lf 3020251173) (lf 3020251173)) (lf 62128917192777) (lf 3293449)) (node (node (lf 702640716170477700) (lf 10403102742) (lf 702640716170477700) (lf 702640716170477700)) (lf 134702591025301) (lf 1827037) (lf 3473761)) (node (node (lf 99516071190661) (lf 130852286480464) (lf 99516071190661) (lf 99516071190661)) (lf 855787295240175770) (lf 1892455) (lf 8855401004873196158992)) (node (node (lf 972861642219094152) (lf 135249997512726) (lf 972861642219094152) (lf 972861642219094152)) (lf 40136939708425) (lf 7584194665) (lf 95668115193886))) (node (node (node (lf 13356032135) (lf 10402988040) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 1531287650886516756) (lf 3178789)) (node (node (lf 10671497359) (lf 15838961772) (lf 10671497359) (lf 10671497359)) (lf 105015777091751) (lf 6510338079) (lf 3424633)) (node (node (lf 84023517546404981246148614) (lf 118756383326216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1548461) (lf 16040911015) (lf 7084360455804573614104)) (node (node (lf 121506572181645) (lf 134152767569976) (lf 121506572181645) (lf 121506572181645)) (lf 57730333745161) (lf 2007157) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 7896026213243641315372) (lf 1204363) (lf 1204363)) (node (lf 1315106069726666756) (lf 16509747280) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 7315480645) (lf 7852466233)) (node (node (lf 900799099506311300) (lf 1044920335097200652) (lf 900799099506311300) (lf 900799099506311300)) (lf 7583834129) (lf 9076798001593970114710) (lf 3408193)) (node (node (lf 5435957257) (lf 1044926383417786406) (lf 5435957257) (lf 5435957257)) (lf 3825655833) (lf 843877) (lf 86871082516496)) (node (node (lf 7896026202252887867526) (lf 108861046964236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1153027620231151800) (lf 16040943787) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 105564793733166) (lf 13221568645) (lf 13221568645)) (node (lf 100067236438150) (lf 17181884534) (lf 100067236438150) (lf 100067236438150)) (lf 130856783528134) (lf 17248821441)) (node (node (lf 3020038157) (lf 1098963530759962638) (lf 3020038157) (lf 3020038157)) (lf 64324987297813) (lf 123709622509769) (lf 3424597)) (node (node (lf 1220629) (lf 1107993270875504708) (lf 1220629) (lf 1220629)) (lf 516147) (lf 6778560549) (lf 7084333429808762830864)) (node (node (lf 10330573028832560971784) (lf 107762072190996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12027736550504451858438) (lf 132507192090799) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (node (lf 7315234829) (lf 1044953867785797712) (lf 7315234829) (lf 7315234829)) (lf 1728595) (lf 3211535)) (node (node (lf 774704907479523460) (lf 891797948437413910) (lf 774704907479523460) (lf 774704907479523460)) (lf 9002857885867424759956) (lf 1827027) (lf 3178857)) (node (node (lf 810733705035423890) (lf 1071975468972752984) (lf 810733705035423890) (lf 810733705035423890)) (lf 4362575901) (lf 7047274535) (lf 6420169582758764707864)) (node (node (lf 1269787) (lf 101166210285606) (lf 1269787) (lf 1269787)) (lf 57730333745223) (lf 141303419363565) (lf 100066161770526))) (node (node (node (lf 40133852274697) (lf 85221278613512) (lf 40133852274697) (lf 40133852274697)) (lf 131403384938639) (lf 65426915254295) (lf 3162407)) (node (node (lf 11745222795) (lf 2097307) (lf 11745222795) (lf 11745222795)) (lf 135802102669479) (lf 1827031) (lf 3416479)) (node (node (lf 87421443301511) (lf 7969876220142187741192) (lf 87421443301511) (lf 87421443301511)) (lf 4362592303) (lf 9076870068535266164902) (lf 100065759117336)) (node (node (lf 990895282651873420) (lf 13153992772) (lf 990895282651873420) (lf 990895282651873420)) (lf 110514274869385) (lf 134706416615604) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 8855337969871575646252) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 130856380121176) (lf 125905692565637) (lf 125905692565637)) (lf 7315529741) (lf 1693417238545760312)) (node (node (lf 1138699) (lf 1107970729880502284) (lf 1138699) (lf 1138699)) (lf 3691421747) (lf 5973401625) (lf 3547567)) (node (node (lf 79724123619464) (lf 140748629696550) (lf 79724123619464) (lf 79724123619464)) (lf 4362543129) (lf 1990885) (lf 94567664025616)) (node (node (lf 13745439023113) (lf 135249326424076) (lf 13745439023113) (lf 13745439023113)) (lf 1613893) (lf 13429734148749317144620) (lf 7379472334386467536924))) (node (node (node (lf 11074183301) (lf 131953073193006) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 8707836081472738623544) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 130856783495310) (lf 3195139)) (node (node (lf 86321394720907) (lf 738675560972320788) (lf 86321394720907) (lf 86321394720907)) (lf 101716973740197) (lf 123159866687688) (lf 3424599)) (node (node (lf 1946361877) (lf 1071965573368102982) (lf 1946361877) (lf 1946361877)) (lf 1548459) (lf 15638241445) (lf 7379508356586416799760)) (node (node (lf 101715094462601) (lf 17181081620) (lf 101715094462601) (lf 101715094462601)) (lf 118210990497927) (lf 16040943791) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 8855446067257749012544) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1108013059601662032) (lf 130303739076749) (lf 130303739076749)) (lf 16309182611) (lf 3424537)) (node (node (lf 25840603750407) (lf 11007123492) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 1728667) (lf 3342697)) (node (node (lf 1237015) (lf 140753461534830) (lf 1237015) (lf 1237015)) (lf 12953559221) (lf 7986798631) (lf 98966247473176)) (node (node (lf 1302683) (lf 127554489745446) (lf 1302683) (lf 1302683)) (lf 57729796874309) (lf 140753663541480) (lf 123155906297886))) (node (node (node (lf 9740205143286557491204) (lf 140747891343368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1071961176664260750) (lf 119311441748167) (lf 3326247)) (node (node (lf 11745353871) (lf 891802896575283236) (lf 11745353871) (lf 11745353871)) (lf 135802505322647) (lf 1585320401457315920) (lf 6420151563962208682000)) (node (node (lf 118207768879239) (lf 7969885227341442498568) (lf 118207768879239) (lf 118207768879239)) (lf 12953575607) (lf 132506789404873) (lf 8265105198911463276568)) (node (node (lf 52228882882575) (lf 134153572876356) (lf 52228882882575) (lf 52228882882575)) (lf 128107668906181) (lf 135805189939383) (lf 117660629778496))))) (node (node (node (node (node (lf 90117) (lf 1835104) (lf 90117) (lf 90117)) (node (lf 855771350710796430) (lf 127556637229126) (lf 855771350710796430) (lf 855771350710796430)) (lf 972888033719779464) (lf 135805122822326)) (node (node (lf 110511187370119) (lf 738675560435449868) (lf 110511187370119) (lf 110511187370119)) (lf 7583686701) (lf 135804250415255) (lf 3424565)) (node (node (lf 44531361898509) (lf 1098968479434702884) (lf 44531361898509) (lf 44531361898509)) (lf 9076653869361651826838) (lf 141302345490649) (lf 85771570872336)) (node (node (lf 100615985488007) (lf 8560262102494514708488) (lf 100615985488007) (lf 100615985488007)) (lf 12819226783) (lf 128108541542600) (lf 6641539521041959993372))) (node (node (node (lf 4630618117) (lf 98967723868206) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 130857453863016) (lf 1368103) (lf 1368103)) (lf 16040681671) (lf 140753864851676)) (node (node (lf 11476787339) (lf 747682759824424974) (lf 11476787339) (lf 11476787339)) (lf 16308953267) (lf 6510288969) (lf 3342663)) (node (node (lf 10134659219) (lf 1098979474550980664) (lf 10134659219) (lf 10134659219)) (lf 864792845495992472) (lf 7315726437) (lf 109960827043856)) (node (node (lf 48932092846103) (lf 1153040261258608652) (lf 48932092846103) (lf 48932092846103)) (lf 13423386756) (lf 132507057823917) (lf 7379508363183486566428))) (node (node (node (lf 1006706695) (lf 109963242962996) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 8560262135479863541828) (lf 15772016811) (lf 15772016811)) (lf 7584096337) (lf 3178761)) (node (node (lf 95118293082253) (lf 85222083919892) (lf 95118293082253) (lf 95118293082253)) (lf 103916265447573) (lf 778315) (lf 3375457)) (node (node (lf 99516339626131) (lf 118757658394704) (lf 99516339626131) (lf 99516339626131)) (lf 1466539) (lf 16443547813) (lf 105562780467216)) (node (node (lf 119309428007061) (lf 108861718052886) (lf 119309428007061) (lf 119309428007061)) (lf 44535120453701) (lf 62129856913489) (lf 8855211861385427648542))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 8707709974640019669132) (lf 7852302357) (lf 3359007)) (node (node (lf 96216999387271) (lf 1269840) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957927) (lf 1810589) (lf 3342703)) (node (node (lf 30238247673863) (lf 107761266884616) (lf 30238247673863) (lf 30238247673863)) (lf 12685058205) (lf 15638257831) (lf 1245208)) (node (node (lf 1279038238836817932) (lf 118759604551736) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 57730333810761) (lf 16577880243) (lf 109962706092076)))) (node (node (node (node (lf 1204357) (lf 8855220876281263800364) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 15838576720) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1925323) (lf 7986815033)) (node (node (lf 110511187435657) (lf 891797947766325260) (lf 110511187435657) (lf 110511187435657)) (lf 4362444817) (lf 9076798002144061571222) (lf 3506491)) (node (node (lf 1140957193) (lf 891803996086911014) (lf 1140957193) (lf 1140957193)) (lf 3825655861) (lf 140752589668572) (lf 7084252365015470014480)) (node (node (lf 6715326495144419672198) (lf 91268860657676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 141300197744825) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 9463472261) (lf 100067235512366) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 135255768875116) (lf 100617059360903) (lf 100617059360903)) (lf 14966907023) (lf 134156258083004)) (node (node (lf 1946263563) (lf 972862741193359374) (lf 1946263563) (lf 1946263563)) (lf 31339638579237) (lf 6510288969) (lf 3178833)) (node (node (lf 14161207443) (lf 1044942876092203076) (lf 14161207443) (lf 14161207443)) (lf 516157) (lf 7315693637) (lf 7084324422609508073488)) (node (node (lf 48932092846089) (lf 17181032462) (lf 48932092846089) (lf 48932092846089)) (lf 1630279) (lf 13503521126143666995246) (lf 105563585773596))) (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (node (lf 4094009381) (lf 972886377069412422) (lf 4094009381) (lf 4094009381)) (lf 53331750363153) (lf 3326217)) (node (node (lf 774698310208405636) (lf 738675561106538518) (lf 774698310208405636) (lf 774698310208405636)) (lf 134702322458773) (lf 1810643) (lf 3490145)) (node (node (lf 99516339626117) (lf 134150821412944) (lf 99516339626117) (lf 99516339626117)) (lf 1548349) (lf 7449944167) (lf 117657408552976)) (node (node (lf 972878684850667668) (lf 11006509092) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933703852103) (lf 7584194641) (lf 7379508364282998194206))) (node (node (node (lf 7305658333200028598407) (lf 738675560167014408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 1761367) (lf 3195173)) (node (node (lf 11745239183) (lf 15973179502) (lf 11745239183) (lf 11745239183)) (lf 105015777091735) (lf 6376054815) (lf 3449251)) (node (node (lf 87421443301523) (lf 127552476479496) (lf 87421443301523) (lf 87421443301523)) (lf 1548445) (lf 16577781959) (lf 7379508360984463310872)) (node (node (lf 846763051944411276) (lf 135252279214136) (lf 846763051944411276) (lf 846763051944411276)) (lf 99135754527527676485861384) (lf 958517) (lf 109962840309806)))) (node (node (node (node (lf 80273610948740) (lf 100067101294636) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106070263537668) (lf 2097232) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 5033730061) (lf 7047159865)) (node (node (lf 900803497552822404) (lf 1062934733606715404) (lf 900803497552822404) (lf 900803497552822404)) (lf 1369155862459154448) (lf 1777753) (lf 3440961)) (node (node (lf 79724190736521) (lf 1071947981182058534) (lf 79724190736521) (lf 79724190736521)) (lf 35737953542169) (lf 876645) (lf 6641539514444890226704)) (node (node (lf 7896026205551489900678) (lf 9395896332) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140750441922748) (lf 1071986469458493610) (lf 1277980))) (node (node (node (lf 10000375941) (lf 109962840309806) (lf 10000375941) (lf 10000375941)) (node (lf 126456052433063) (lf 1153040263003439142) (lf 126456052433063) (lf 126456052433063)) (lf 122059348295822) (lf 141303419248833)) (node (node (lf 1946263557) (lf 1107970730014720014) (lf 1946263557) (lf 1946263557)) (lf 93091568025198314593337380) (lf 123709622509721) (lf 3490133)) (node (node (lf 15944596496403) (lf 140750642962500) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124558540946620442) (lf 15906709733) (lf 8855220860888101011472)) (node (node (lf 84122774184073) (lf 9932767252) (lf 84122774184073) (lf 84122774184073)) (lf 14430052551) (lf 16175194343) (lf 94568603549726))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 1062968266563715152) (lf 59926403915789) (lf 59926403915789)) (lf 712787) (lf 3244303)) (node (node (lf 1171471) (lf 85222218137622) (lf 1171471) (lf 1171471)) (lf 9002839869819446395028) (lf 1827019) (lf 3211625)) (node (node (lf 810731505810817156) (lf 1071984265065775208) (lf 810731505810817156) (lf 810731505810817156)) (lf 4094074925) (lf 7449927751) (lf 7379400274593406222360)) (node (node (lf 237595) (lf 107763280150566) (lf 237595) (lf 237595)) (lf 48933166964745) (lf 141303419363561) (lf 105563719991326))) (node (node (node (lf 9739988966106397196292) (lf 1044920334828765192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 855780147877691534) (lf 65426780905495) (lf 3211559)) (node (node (lf 96217938911367) (lf 747687708499165220) (lf 96217938911367) (lf 96217938911367)) (lf 135802102669463) (lf 14967038111) (lf 3383707)) (node (node (lf 100615985504407) (lf 8560172030501967134728) (lf 100615985504407) (lf 100615985504407)) (lf 4362592287) (lf 1908841) (lf 7896071238244798824472)) (node (node (lf 8117414155484147122316) (lf 118760409858116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 128107668906183) (lf 2023543) (lf 1474612)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (node (lf 98967590576260) (lf 134154915053656) (lf 98967590576260) (lf 98967590576260)) (lf 7315431437) (lf 17248985325)) (node (node (lf 1006739467) (lf 140747891376140) (lf 1006739467) (lf 1006739467)) (lf 12282405043) (lf 6510288983) (lf 3162439)) (node (node (lf 9731948684) (lf 882806692436803640) (lf 9731948684) (lf 9731948684)) (lf 106115288719541) (lf 1925351) (lf 95667175669776)) (node (node (lf 31337759301653) (lf 17181016076) (lf 31337759301653) (lf 31337759301653)) (lf 598085) (lf 16175177963) (lf 94568469331996))) (node (node (node (lf 13221666949) (lf 7084369478396991160372) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1153040264211398712) (lf 11745468587) (lf 11745468587)) (lf 1071978770662473870) (lf 3219847)) (node (node (lf 95117487743115) (lf 747682760227078164) (lf 95117487743115) (lf 95117487743115)) (lf 101716973740181) (lf 123159866687640) (lf 3391835)) (node (node (lf 3556974613) (lf 1098987171132375110) (lf 3556974613) (lf 3556974613)) (lf 1548443) (lf 16443613413) (lf 98965710602256)) (node (node (lf 119307280507017) (lf 8707691946493453205524) (lf 119307280507017) (lf 119307280507017)) (lf 15503909063) (lf 16040911023) (lf 105563719991326))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 1071986461069115472) (lf 846771849111306380) (lf 846771849111306380)) (lf 133055269986450) (lf 3375389)) (node (node (lf 9961448974183116652550) (lf 11141341222) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 31339772698647) (lf 1663131) (lf 3195245)) (node (node (lf 17044108140563) (lf 140753998405750) (lf 17044108140563) (lf 17044108140563)) (lf 12953559213) (lf 6912794663) (lf 100065759117336)) (node (node (lf 1269907) (lf 135251071254566) (lf 1269907) (lf 1269907)) (lf 44535120437257) (lf 140753663525096) (lf 131951999451166))) (node (node (node (lf 9740205143287027277830) (lf 698136016963354636) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1071961176664227982) (lf 119311441748119) (lf 3178801)) (node (node (lf 6420178585566483398790) (lf 972867689868099620) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7010591510958326464662) (lf 1585320401457315920) (lf 6641512492847125954576)) (node (node (lf 118209782161559) (lf 8560181037701221892104) (lf 118209782161559) (lf 118209782161559)) (lf 12953575599) (lf 132506789388489) (lf 8855401009271242670104)) (node (node (lf 10551960965571011592206) (lf 135253084520516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 119310502109321) (lf 135805928259798) (lf 1572928))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1966192) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999886538786652302) (lf 135253218738246) (lf 999886538786652302) (lf 999886538786652302)) (lf 1044945627757707400) (lf 7986913385)) (node (node (lf 84122371432581) (lf 747682759690207244) (lf 84122371432581) (lf 84122371432581)) (lf 4362461201) (lf 135804116066455) (lf 3522869)) (node (node (lf 1140973577) (lf 1107975678689460260) (lf 1140973577) (lf 1140973577)) (lf 9076653868811560468630) (lf 141302345474265) (lf 6346382602065745772560)) (node (node (lf 118208171532423) (lf 9076842994153359736840) (lf 118208171532423) (lf 118208171532423)) (lf 864796144030826654) (lf 131957033582792) (lf 7379409283991684235292))) (node (node (node (lf 2483200005) (lf 7084369475098456277038) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164197927) (lf 134155988795496) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 13624729743) (lf 140753864851644)) (node (node (lf 13624270987) (lf 882790748645785614) (lf 13624270987) (lf 13624270987)) (lf 16308920467) (lf 794713) (lf 3457353)) (node (node (lf 12013707411) (lf 891820488761327684) (lf 12013707411) (lf 12013707411)) (lf 101717040857240) (lf 7852597349) (lf 131951059927056)) (node (node (lf 31337759285257) (lf 101164599672846) (lf 31337759285257) (lf 31337759285257)) (lf 125357748953220) (lf 16175177901) (lf 8855247889082935050268))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981860438154) (lf 1153040265016705092) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 6510223377) (lf 3211529)) (node (node (lf 95118293049477) (lf 972862741596012564) (lf 95118293049477) (lf 95118293049477)) (lf 101716973625493) (lf 680011) (lf 3408225)) (node (node (lf 86321931657349) (lf 118755510911056) (lf 86321931657349) (lf 86321931657349)) (lf 1466523) (lf 15369543845) (lf 8855337954478412857360)) (node (node (lf 119309428007049) (lf 10066984982) (lf 119309428007049) (lf 119309428007049)) (lf 48933166964805) (lf 7584211049) (lf 94568603549726))) (node (node (node (lf 11208417415) (lf 85221547401228) (lf 11208417415) (lf 11208417415)) (lf 1062952877763625100) (lf 1531272257321074708) (lf 3440927)) (node (node (lf 9731956871) (lf 14496784472) (lf 9731956871) (lf 9731956871)) (lf 101717107957911) (lf 1826911) (lf 3482023)) (node (node (lf 47832447000599) (lf 108860778528776) (lf 47832447000599) (lf 47832447000599)) (lf 1548469) (lf 16577847527) (lf 95667712540696)) (node (node (lf 1279055281468424212) (lf 127555697705016) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 48933703852041) (lf 16309182643) (lf 131952938975276)))) (node (node (node (node (lf 1138823) (lf 95669054717996) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 15972810832) (lf 1351717) (lf 1351717)) (lf 1663115) (lf 7852597337)) (node (node (lf 684626317392527492) (lf 85221547048972) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583834157) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 44531361882121) (lf 91269867634726) (lf 44531361882121) (lf 44531361882121)) (lf 35737953558553) (lf 140752589668568) (lf 7379400270195359711248)) (node (node (lf 7895918115861830975622) (lf 101164465455116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115624304824) (lf 15906726059) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 8265006131814288850990) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 135255903092846) (lf 127005875364007) (lf 127005875364007)) (lf 16040648847) (lf 17248952545)) (node (node (lf 24740957921293) (lf 1044920335231418382) (lf 24740957921293) (lf 24740957921293)) (lf 31339638464533) (lf 53332287234073) (lf 3244369)) (node (node (lf 14161436819) (lf 1071964473856475204) (lf 14161436819) (lf 14161436819)) (lf 499763) (lf 7315693605) (lf 8855211853688846254096)) (node (node (lf 10330573011789929414664) (lf 1153040261392826382) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1468220762355195910) (lf 13503521126143666995246) (lf 109961632350236))) (node (node (node (lf 2617368583) (lf 109963377180726) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 1044943972181082182) (lf 3020201997) (lf 3020201997)) (lf 62128917192721) (lf 3195149)) (node (node (lf 774704907479523466) (lf 747682760361295894) (lf 774704907479523466) (lf 774704907479523466)) (lf 6936804533563976614036) (lf 1810635) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 135250333057104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575925) (lf 7986815079) (lf 123154966773776)) (node (node (lf 972878684850667656) (lf 118758262374436) (lf 972878684850667656) (lf 972878684850667656)) (lf 57729796874311) (lf 7584161873) (lf 8855247890182446678046))) (node (node (node (lf 1122313) (lf 747682759421771784) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 65426915254343) (lf 3227941)) (node (node (lf 96217938911371) (lf 16510050422) (lf 96217938911371) (lf 96217938911371)) (lf 135802505339063) (lf 1843423) (lf 3187075)) (node (node (lf 100615582834835) (lf 135249057988616) (lf 100615582834835) (lf 100615582834835)) (lf 1564735) (lf 16577781927) (lf 98966247473176)) (node (node (lf 990878240020267148) (lf 17181376568) (lf 990878240020267148) (lf 990878240020267148)) (lf 119310502125765) (lf 16443662517) (lf 1425454)))) (node (node (node (node (lf 1089541) (lf 8855301941074556616748) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 127557845188696) (lf 99517413499013) (lf 99517413499013)) (lf 7315529797) (lf 1693418338862825528)) (node (node (lf 900803498022609030) (lf 1071941932861472780) (lf 900803498022609030) (lf 900803498022609030)) (lf 1369155863667130384) (lf 6510288983) (lf 3506497)) (node (node (lf 79724123619464) (lf 1098969578946330662) (lf 79724123619464) (lf 79724123619464)) (lf 4362543157) (lf 1892581) (lf 7379409277394614468624)) (node (node (lf 7896026205551422750854) (lf 118756651761676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140750441922744) (lf 1941613) (lf 6420241642551826022428))) (node (node (node (lf 11074117765) (lf 117659421818926) (lf 11074117765) (lf 11074117765)) (node (lf 126455515504774) (lf 7969876246530466807864) (lf 126455515504774) (lf 126455515504774)) (lf 130855441318030) (lf 141303352131776)) (node (node (lf 3020136461) (lf 698140415546802196) (lf 3020136461) (lf 3020136461)) (lf 93091568025198314593337364) (lf 119311441666201) (lf 3539285)) (node (node (lf 29139004465171) (lf 108862053679174) (lf 29139004465171) (lf 29139004465171)) (lf 1564861) (lf 16443580645) (lf 95667175669776)) (node (node (lf 101715094462613) (lf 118757188632596) (lf 101715094462613) (lf 101715094462613)) (lf 15503794375) (lf 132507192058031) (lf 95668115193886))) (node (node (node (lf 4765048839) (lf 109964048269376) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 1062977062656868432) (lf 95119232770189) (lf 95119232770189)) (lf 16309215443) (lf 3211543)) (node (node (lf 25840603766799) (lf 1071941933532561430) (lf 25840603766799) (lf 25840603766799)) (lf 9002857884217955877012) (lf 1826971) (lf 3228009)) (node (node (lf 810733704834072708) (lf 1099009161364930670) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094074909) (lf 7449927719) (lf 85772107743256)) (node (node (lf 253979) (lf 11140726822) (lf 253979) (lf 253979)) (lf 57729259986953) (lf 141303419347177) (lf 109961766567966))) (node (node (node (lf 79791760533807327459983364) (lf 1071941932593037320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1071961176664260774) (lf 103367511432038939215151174) (lf 3227943)) (node (node (lf 10671480967) (lf 828752501791981604) (lf 10671480967) (lf 10671480967)) (lf 135801968418967) (lf 1826975) (lf 5756068777307456864272)) (node (node (lf 118208171548823) (lf 9076680864566774104072) (lf 118208171548823) (lf 118208171548823)) (lf 4228309023) (lf 7584161865) (lf 105563317338136)) (node (node (lf 1302559) (lf 127556503011396) (lf 1302559) (lf 1302559)) (lf 119310502125705) (lf 7986667575) (lf 105565330604086)))) (node (node (node (node (lf 4630585349) (lf 8855401020266358947884) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 135254426697816) (lf 125355869642884) (lf 125355869642884)) (lf 1495239061718728716) (lf 17248919773)) (node (node (lf 9597722763) (lf 698140415144149006) (lf 9597722763) (lf 9597722763)) (lf 12148170899) (lf 53332287348761) (lf 3211591)) (node (node (lf 9731948680) (lf 891813891691561016) (lf 9731948680) (lf 9731948680)) (lf 101717107974297) (lf 1990887) (lf 98965710602256)) (node (node (lf 48929945346069) (lf 1153029266142167052) (lf 48929945346069) (lf 48929945346069)) (lf 827461) (lf 132507057873069) (lf 7084333436405832597532))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 972885277557784644) (lf 11611234443) (lf 11611234443)) (lf 6510223433) (lf 3227907)) (node (node (lf 95118293049483) (lf 828747553519894548) (lf 95118293049483) (lf 95118293049483)) (lf 134702322573477) (lf 119311374549144) (lf 3440987)) (node (node (lf 3557007381) (lf 1107994370387132486) (lf 3557007381) (lf 3557007381)) (lf 1564851) (lf 15906676933) (lf 100065222246416)) (node (node (lf 119309428007063) (lf 1098959680724140052) (lf 119309428007063) (lf 119309428007063)) (lf 14430036103) (lf 1080995317913796782) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 8781713156148537688168) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5973368901) (lf 3391773)) (node (node (lf 87420906365067) (lf 12349300792) (lf 87420906365067) (lf 87420906365067)) (lf 65424633159703) (lf 999920077649821850) (lf 3162479)) (node (node (lf 30238247673875) (lf 76974940848136) (lf 30238247673875) (lf 30238247673875)) (lf 12953559197) (lf 16040927463) (lf 105563317338136)) (node (node (lf 1269899) (lf 107764488110136) (lf 1269899) (lf 1269899)) (lf 57730333745221) (lf 16577896691) (lf 95669054717996))) (node (node (node (lf 9740205143287027277828) (lf 698139315498287116) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8781505959233624260750) (lf 122610110881991) (lf 3211569)) (node (node (lf 1187857) (lf 1044925283906158628) (lf 1187857) (lf 1187857)) (lf 9076653869361651925158) (lf 193520556818520) (lf 7379382255796850196496)) (node (node (lf 100615985488019) (lf 972852292208951304) (lf 100615985488019) (lf 100615985488019)) (lf 12953575583) (lf 1080992019110461640) (lf 117657945423896)) (node (node (lf 10551960982613777399830) (lf 17181474884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128106595131529) (lf 135805928259766) (lf 117661166649416))))) (node (node (node (node (node (lf 1106053) (lf 7084333445201925619756) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 14496235600) (lf 999903581552459926) (lf 999903581552459926)) (lf 1044953874296258696) (lf 7986913337)) (node (node (lf 110510650499205) (lf 828747552983023628) (lf 110510650499205) (lf 110510650499205)) (lf 7583834159) (lf 9076798002144061571270) (lf 3359031)) (node (node (lf 44531361898505) (lf 140748495478820) (lf 44531361898505) (lf 44531361898505)) (lf 1515577) (lf 123709958095064) (lf 6420169578360718196752)) (node (node (lf 118209782210711) (lf 78074720927756) (lf 118209782210711) (lf 118209782210711)) (lf 1581121) (lf 131957033566408) (lf 8855148809891132719132))) (node (node (node (lf 4630683653) (lf 7379517380278345973806) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368627269638) (lf 135255500439656) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 16040681615) (lf 140753864720572)) (node (node (lf 7453250302387237781643) (lf 891797947900542990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1089971177462849682) (lf 6510288921) (lf 3391821)) (node (node (lf 14161191059) (lf 107762542051396) (lf 14161191059) (lf 14161191059)) (lf 105565532897432) (lf 7047258181) (lf 1179664)) (node (node (lf 48929945329673) (lf 9530114062) (lf 48929945329673) (lf 48929945329673)) (lf 125357748953220) (lf 15906676909) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 9076843027138708570180) (lf 1417261) (lf 1417261)) (lf 7583965201) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 1071941933398343700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 134702591025317) (lf 12765696389844098957338) (lf 3440993)) (node (node (lf 99516339658901) (lf 127553751547984) (lf 99516339658901) (lf 99516339658901)) (lf 1400987) (lf 9003074085041038983332) (lf 109960827043856)) (node (node (lf 828746454143238280) (lf 118757322850326) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729259987013) (lf 7584211025) (lf 8855220868584682405918))) (node (node (node (lf 13355901063) (lf 698134917183275016) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 1531287650886631444) (lf 3522847)) (node (node (lf 96217938927759) (lf 15570526312) (lf 96217938927759) (lf 96217938927759)) (lf 135802102669491) (lf 6510338135) (lf 3252619)) (node (node (lf 47832447049751) (lf 9127460872) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 16040911047) (lf 6715425574329711493144)) (node (node (lf 1279055281468424204) (lf 130854232637496) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 57729796874249) (lf 1108019665060905138) (lf 1409068)))) (node (node (node (node (lf 1204359) (lf 98967589650476) (lf 1204359) (lf 1204359)) (node (lf 1315079681447600132) (lf 16375513168) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 5436432453) (lf 7852597305)) (node (node (lf 7379382255801213173892) (lf 972862741059141644) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7583670289) (lf 9076798002144061472918) (lf 3375425)) (node (node (lf 5435957261) (lf 972868789379727398) (lf 5435957261) (lf 5435957261)) (lf 4362543159) (lf 140752589652184) (lf 85771570872336)) (node (node (lf 7896026205551489900690) (lf 107761535320076) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1153027620231151800) (lf 16040943819) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 8855301942174068244526) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298439) (lf 135256305746036) (lf 127005875298439) (lf 127005875298439)) (lf 16040845455) (lf 17248952513)) (node (node (lf 1946296333) (lf 1071941932995690510) (lf 1946296333) (lf 1946296333)) (lf 64325255864357) (lf 6510288921) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 1098986071620747332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1007677) (lf 7852564517) (lf 94567664025616)) (node (node (lf 10330573028832560988180) (lf 101165002326036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1468229558448218118) (lf 16175194347) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 117659958689846) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 8560262136579375169606) (lf 7315234853) (lf 7315234853)) (lf 12396716473473078722576) (lf 3162383)) (node (node (lf 774704907278172292) (lf 882790749182656534) (lf 774704907278172292) (lf 774704907278172292)) (lf 9002857885867424759972) (lf 1810587) (lf 3539297)) (node (node (lf 702645114753925252) (lf 17181139024) (lf 702645114753925252) (lf 702645114753925252)) (lf 4362575917) (lf 7047274567) (lf 131951059927056)) (node (node (lf 972878684850651272) (lf 135250937036836) (lf 972878684850651272) (lf 972878684850651272)) (lf 44535120453641) (lf 132507192107241) (lf 98966650126366))) (node (node (node (lf 13745036271621) (lf 882790748243132424) (lf 13745036271621) (lf 13745036271621)) (lf 131403384971407) (lf 48934106488855) (lf 3309861)) (node (node (lf 10671480971) (lf 16509788278) (lf 10671480971) (lf 10671480971)) (lf 101717107859607) (lf 15101321375) (lf 3219847)) (node (node (lf 118207768879251) (lf 882780299124572168) (lf 118207768879251) (lf 118207768879251)) (lf 4362592311) (lf 15503777959) (lf 7084369463003828371480)) (node (node (lf 990895282651873428) (lf 108864805060676) (lf 990895282651873428) (lf 990895282651873428)) (lf 128106595147973) (lf 16443547829) (lf 105565196386356)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 129756868477016) (lf 125906229502117) (lf 125906229502117)) (lf 5436383245) (lf 1693418338862694456)) (node (node (lf 900803498022609028) (lf 1098963530625744908) (lf 900803498022609028) (lf 900803498022609028)) (lf 1466419) (lf 729175) (lf 3522881)) (node (node (lf 79724123619464) (lf 1107976778201088038) (lf 79724123619464) (lf 79724123619464)) (lf 3825639449) (lf 1925349) (lf 86871082516496)) (node (node (lf 1253401) (lf 129751768203276) (lf 1253401) (lf 1253401)) (lf 140750441906360) (lf 7584194605) (lf 7084324429206577840156))) (node (node (node (lf 13221601413) (lf 123156980039726) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375686) (lf 972878680488017976) (lf 126456052375686) (lf 126456052375686)) (lf 130856783528078) (lf 3162371)) (node (node (lf 80999653353768227677749252) (lf 10403086356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 93091568025198314593222676) (lf 123709622395033) (lf 3359063)) (node (node (lf 29139004497941) (lf 1044943975603830854) (lf 29139004497941) (lf 29139004497941)) (lf 1548467) (lf 15638241477) (lf 7084360451406527102992)) (node (node (lf 119307280507029) (lf 135249863294996) (lf 119307280507029) (lf 119307280507029)) (lf 13490512007) (lf 16175194287) (lf 98966650126366))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 1071984262045827152) (lf 130303739125901) (lf 130303739125901)) (lf 14430134419) (lf 3408153)) (node (node (lf 25840603750411) (lf 1098963531296833558) (lf 25840603750411) (lf 25840603750411)) (lf 9002857885867424645268) (lf 1728715) (lf 3309929)) (node (node (lf 810733705035423876) (lf 1108016360619688046) (lf 810733705035423876) (lf 810733705035423876)) (lf 4094009373) (lf 7986798663) (lf 86871619387416)) (node (node (lf 1286299) (lf 118758396592166) (lf 1286299) (lf 1286299)) (lf 48933703852101) (lf 132507124990184) (lf 117658348077086))) (node (node (node (lf 9740205138888510980100) (lf 1098963530357309448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1071952929991475342) (lf 103367511432038939215151126) (lf 3309863)) (node (node (lf 11745222791) (lf 882795697320525860) (lf 11745222791) (lf 11745222791)) (lf 105015642742935) (lf 1843297) (lf 83572547584016)) (node (node (lf 100615582834823) (lf 891787498379329544) (lf 100615582834823) (lf 100615582834823)) (lf 4228243487) (lf 13282160193960349040712) (lf 7896107267041817853976)) (node (node (lf 34636696838159) (lf 129755526299716) (lf 34636696838159) (lf 34636696838159)) (lf 128106595147913) (lf 135805995245751) (lf 1490998)))) (node (node (node (node (lf 1409392645) (lf 117659287601196) (lf 1409392645) (lf 1409392645)) (node (lf 125356406513796) (lf 17181638744) (lf 125356406513796) (lf 125356406513796)) (lf 1495254455284219916) (lf 17248919741)) (node (node (lf 11476770955) (lf 10403037198) (lf 11476770955) (lf 11476770955)) (lf 16308936883) (lf 5973401673) (lf 3227975)) (node (node (lf 9731932296) (lf 972878684984377400) (lf 9731932296) (lf 9731932296)) (lf 106115288719513) (lf 1990891) (lf 100065222246416)) (node (node (lf 31337759301641) (lf 972854491232206860) (lf 31337759301641) (lf 31337759301641)) (lf 125907571875973) (lf 15906726061) (lf 7379481341585722294300))) (node (node (node (lf 7231862348606289805445) (lf 105565196386356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 1044942872669454404) (lf 15772000427) (lf 15772000427)) (lf 7583965257) (lf 3449251)) (node (node (lf 86321394720901) (lf 882790749048438804) (lf 86321394720901) (lf 86321394720901)) (lf 134702322573461) (lf 123159866572952) (lf 3490139)) (node (node (lf 86321931657363) (lf 140750777180230) (lf 86321931657363) (lf 86321931657363)) (lf 1564843) (lf 15906676901) (lf 7379562399781945344016)) (node (node (lf 101715094446217) (lf 1153040261795479572) (lf 101715094446217) (lf 101715094446217)) (lf 1035945575462789254) (lf 1974385) (lf 1294366))) (node (node (node (lf 10134610055) (lf 117661166649416) (lf 10134610055) (lf 10134610055)) (lf 1062944631225090188) (lf 7852466245) (lf 3440925)) (node (node (lf 9731956875) (lf 13154607172) (lf 9731956875) (lf 9731956875)) (lf 93694038668630720082395158) (lf 1843421) (lf 3244399)) (node (node (lf 30238650343447) (lf 78074452492296) (lf 30238650343447) (lf 30238650343447)) (lf 1581245) (lf 16577798375) (lf 109961363914776)) (node (node (lf 1286173) (lf 108863999754296) (lf 1286173) (lf 1286173)) (lf 48933166948361) (lf 16443662547) (lf 98967589650476))) (node (node (node (lf 84122371432583) (lf 698140415009931276) (lf 84122371432583) (lf 84122371432583)) (lf 4362461229) (lf 135804250415303) (lf 3244337)) (node (node (lf 9346855575561) (lf 1062939682415673380) (lf 9346855575561) (lf 9346855575561)) (lf 9076653869361651925142) (lf 193520556818512) (lf 83572547584016)) (node (node (lf 118208171532435) (lf 1044909887320621064) (lf 118208171532435) (lf 118208171532435)) (lf 12819292335) (lf 131957033582820) (lf 131951596797976)) (node (node (lf 10551960982613777399822) (lf 13288210502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107668906121) (lf 135805928128694) (lf 1638472))))))
set_option maxRecDepth 524288 in
private def p21090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c5aa4b2580ce2c9216bc1c505ad2bde02a8b4084a714b41294abd80aa2bda548c37b152129960eb8a64825f076c09741eb83ae07aa0f6c1d703d907ce0eb81f2840b0764102420b83b2082a101c1d9040512162b584849543019455e46bf80d22a822d6c343067e0bf2289c16b0025037606e801284cb144c2d6425f84be0ce4132468b899a10da199c4c706661a2c35f4b8d81d6046a5c5c3f508fe2caa5c4c4c9099a10ca5c3c53d05e52a0e1bf8a828d171b343454b858552054a5c1c2e3069117ee2b285fa95c709ac2e28ae296232c441014b81965e15da5bfc4d709212df62b6823296f7120425e4b798d8a1abe37886ae954f15b41788aa682572b3426e812b08b52cc659885fa96ef0d941a44b7581fe01da5b9c54f075d1bae00c81a700f11af607880128d7311bc1d8447588ea131c35c86eb0d792dc61778a9c96df154459f4b498a4e152c2e2857680fb17742a0807c8c9715b45a442bf8c960afc2bb4b6d857e192a5b5caed00e52c8e0338b228db710ac26e448580ce12141df44398dde1b6a21ac43509a610e2327c6ed0c9d1b7e37386de8dc7120c14942c3837a0b0a346c1c1005a024a33cc5ad0cf21a343714aef8a6e2bba5b4c19709792d2e2b08b4a8b3316242cc4b678bba17ea5b2c5330b16173c2d446a38c961a3435183ac967301545a08b390cf12d8e29a8b618ba62b525afc3af169b036c329869e95c3157c2bf467189ae134c243448395c219c21d2c56307fa2d32179c03707490b0e24182f3031d0aee16182bb06912cee59d807896bb0b240a84b5b8bc617f2103c20716112c8e2b083f316450b96172834888e70b742398b41166b2cd43504b598a6600dc5abc3ef07492d2e29b8b4a9573157c1f98ab896ab154c1d74b538bc20d225a8c51115bd2d3e2b083ef169b14dc2c1407d859217c203dc07b000201f25a5c3ef0af92d261788236968f156c56f4b4581d604725a1c24306912bbe01d8aee9683156c1144abd8ac62af2577c3f9074d067e0cf82db15de01ea59fc269044d2cf63508b35044d2cee3258b398d1a1a8c57b4b378592054a59ac6c10ced2cce2b28a931663147c2de4b2f95a61b4256cc26b044d123e1f88ad8891b1234268848e963b12fc1d984ba8aaf0b7458e44738aae11cc1d846498d821922596c05901252cae2b5830380ba0efa180c301067a0c0a594c02b0226180a593c191031e002c074808e8ca71b9c3294b258a3a2c8e24083be9643002c003818a963f001c0c64b1d8aa2014411442d787fe0252169c2d7066e0b4a58dc4f10766121a54ec0691539064e276850a831f064c007818e963300d410d4b1789be18b428540a5887210c405280fa818f02740634b1581de004a589c2ed05ce0d22588c381070608e2587c37f05f52c36091818c8db3145428b85bc857f1a3436c414d857e0532129c02104a60842585c12302a52c2604e80fa8c07027406545ff8bfe14743014b0786f62a8a287c4c9099a10c2103c4f5040d143628784c90a191a263758688960b15041d44b0384ba099411e80c884130e0c10441f183ae07c2580c09d01912bfe0ee81d701912bf611e801295bf012456f4afb86f60e3257cc0e502392bde2ad83ae95eb01541d84af385360d22578c5690a412bbe1148aed94e6190a23dc12b08f6116a575c4ed08652ba62b4805b04692b9e02b8ac895cb01dc335c66b0dde191233fc6e70cfd2b8e2bb822714e61b42570c6ed0cf51aae56986aa95bf0ebc03b869b8d361bb43214add847609ca358c6eb0d612b6e1fd8ad980620e9a56bc07f023d2b562ae857e8dd30d441c4463f8c7e1ba2569c6ed0d352b4602b805d08652b3e2ae857c8a0f13b42834acd8bbe1372565c2ad0a5200941094ac98476028c07d4ac7958e043c08089a6958f261c084899281a3048c0a740cd819a00240684a79870229e2562c1d506ea057c0fe4ac38d961b3434a4ac183b2081a1cbc477153219920abc6270c52177429d852082a305440058156872b00bc2a182c7043d025e1cb83350729025604b8007012918ee01d83a28c73001431d86388cb31bac32c4abf8a6e0e8255ec2ef046d2aee2948210957311fc1df4ab785460d2255ac03d00252ace29e83a88dbb1bb436e48af915e1372558c545007a0e92557c6ef0cd52a9e2ee86008ccf04941a440a783ba029a320c66709fe19043674663954e198a556c12903152aae091818a94cb13845324aa981f209e2553c6f30d852a9607c8aa3847609e2104c4f503b203e41044aa18ade08e254fc35f07251a163208684953b15bc11b46b78de61ada54dc65d0d892a6631f86b8952b075c54a4a9786b62a32341c6830dd6197a54ac4e306d607c2512c23b04e9161e2c3860d0c1e278a2c3c9e50c2228522c2c5850a2a161a4f4c9e91436184c5124a938aca17f2548c35b07192a3e1908a6884fb0d0c13e4a8d84760982545c6910cbb1bc432e46818de21a02544c49708a6119a543c45308ed2a1615c8a8095070a6c540c23b06c20d2253fc363028e07ba53ec1f103da0d8c0a94a7b86e20dbc4134a7983b205cc1034a778a820e9a53ac66914e71bb433846978c821a5a538c123002529be0ec820894db1a3c535c6f30cc529a61ac838c94cf0d8412e4a6586ce07c20f7c1d703dd298e0e9835103c929860ea84e906e607f252fc40b0861) (ReplayFast.packedGroup 6 0x93c4414cdd82c207ea615c56f00d230aa66dc0b503cd163e2c784dc99b32a540198ca499af05fc0c2801299ab12fc2464cd3848209e2668c5a10b361482667c5ed0bde1482666c38109e6061c5604ccb89ce215a664c51d0a2a17c2663c38102e6080a662c4f302ea0812661c4f302ea2b020c1c3810306080a660c0ad197f2a6c27e4cbd815a32ee54d84fe997307fc65bc66309f92dfe2788b7f087502b61ab80ad03cd32d627487d2996703941de843499630dac3134caf88a612642334c8589c63212652c4e3194909ee2718a7e84ef09ec19f8276992b0d8c64a4cad81d616dc13c4cab959a116a654c1790399329e2708a7e994b0dac0f74c7f89be31fa651c457025d32861af86311895327e0308230993b137c0c94c9b953a10d264cc1410292004a64bc40d014d32560a381ea99270dec5474c378a7630dc2d44c9189c2141a555c2ef00ca2aaa620c5e31881323e26f863103250b7e19682de991b0d741c84c8b8aca16f2644c62f012d321e2528466990b0dac3144c8386620ad2640c5b701d610da63fc62d03251ad620686b4961f08ac587459d8b4616742904c7d810a047a5e5c379179531ee17d82fd02f61b2a638c367018607ac09f814500fe2bf46384c7786d231da63cc0c10176004a35ac0df014d1a1634286b494cb138453281ef006602f409f80128d131a243324c7789be31da119c569046531ce1b38c728cc3198435a4c778c5a319263ac62d0a1931ce2708c5298e3030c0f5826104b60514637c53f043d31b630d825c98d7030c54a4c6987761482633c4b30a0d18ce270863298cb169431446338c66064a631cacd0be1318609b81e498bf0b5462ec34304b90e4e1bd839298b713845d54c5982ca0b8262bc353016a078609e81e098ab18fc30c4c53818607c2534c379063629a2628c0390435313e0ac85f305fd1f0e3e180b50f0d313627081f098970de418f83908d37011c1e9855b00f21a6c1d84c4983662c325ccc3f71731311e021810500e519ae0d280270cd601ea0dbc123036e00cc0a941e9806605540eb81e909b929c602f8a70988b156c1134b778be20a6c5bb4c4397ea042c5724c41824a0a9a61fc01b02162b946114c3d821601ea61dc5510a5217342bb46b980c21ae261cc0331622055261bc51f0be130d601a821c986714bc1588073186319ac1094c0f8072303a5c2c531170930be2798a6e985b047406645e18bc20a9a615c545007a2f7a614c0390a860b2c10f447589ce114c23a4c27806e0e8a612c3ed074d308e2948bf49843151401e83a8983f19fc1494c1d8a9e0f5400d8529057d091612283488b2316441224c1b803a01e228bc51f0a2e17c260cc5290a9617145f38bf496eb005c0218b74982f12041f686f08b87005c2a5810d0b860afe15f807688fb11f423c84dc9703152c5c04c158a620844123860297c300f45f04a77807629da609c24d052530462978bf496af14dc5ab46db884a1b6a56cc55515b1303e29c82c5043d302e1578c0a981b14d42be4c0b8a5e084a156c2ad0fe130262a98017021a2b7a603c29b05fd30160918ac0980700dc5ca4c0180ee2bb41134bff8ac20fcc2c14bfd8ac6160a5fdc56f04692fe602d809297ef17341e6857697eb00841268210804f009c5f9c2ad04252fc62a1821e97b72f6c3694bef85360dfc17f4bed86c22a325f5c16f025d06e602c81b901252fa629c821c97cf2abc369857697cb14dc2474be3957a19a25f0c5630a722f7e11b8235043e2a0c10e4bdd8a8a08725edcaaf04252f6602e83f701212f5e01883fd01212f5601485290aee1b4c557821117a7091c5944b8580522e141094bb18aa22ec25e8c4f70c692f3e2ad805504d62cda5e6c56f01d608d2379c271047315a411c46b984e21bca029c0530d712f2e18f838c969b0de41c744c789fa131c3624b41809e2d041368b4c97930a6c1664bc78ada08d25e2c2430a412f0e26884d7086d2f0626a84db08652efe1d58434977b164404f824497772ebc59e4bb98aba14cc2e7857e976f14cc2bf4bb58cba298a5d9c33903e12ec629385cd0aee1b445398b5497030ebc2e18b80975f1b4455ecad3157917ee2ee85fa800b001406d4bad8abe160a5d5c35d03dd2ce61c0820285b70b6c59c4ba9886e2e9e05080c8974b0a740974ba380b602425d0c55f16cd2e7e150812e800b194c0024b9d89de08125cdc03107452e6602e86ee972f00c45cac537074d2e4e47c84dc972313d41024b8f8a6616062e785808eef126c257877696df103421b4b55809a2dba59fc551044d2cf62938576966b159c1df46ab8a9e17341d786ab089d2bde59a8af693d3013c4f44b37967a2af2598c53d074d2c9e26884d708652c4605c801295c713bc5374a7d89c207b24f4cabd0ab609a459e46f38ad208d2378c56f077d1bbe2b083be8ddb017c59346e783ae29f2372c55115c51b360ec8b108d97159459845878b0e27a2360c1c3166d1aee0218b6e8d33011c59f447380aa11ca0a6c125029907960e981e483ff07540ff41e783a6079a0f0c1d303c1078e0e981e283fb07540fe41fb83aa07ea330c6990cc11ace36686ca8d5b1b3435946a18d821a82352c6e50d49131e37884c68d4f1bc435346878de61a1a326c6e70d5918f6377864c8c6f1bb431b44c78d76131a002c63d000918de31b80049683)) (q (ReplayFast.packedGroup 6 0x1cb613f82870e591ca63948733051a1cc2459c55315bd22ae00d80171105074609981d10782219444ec53d0741219643283e111fd219643883d910dd1d2608f80fa88eb02d439442f192a22d2449441d1913a21a4178813303a233d44558865111e22342e6895b16820eac441852900362d7432386490c9a1b5c2bb854b0a9a2254459847f166a0fb42168889089e046420784750e9122ae43488ab11a6232c2e688e291a707740ed88ab156a04cc4348cf5113a234c5b08aa70b9a249c4a784630c36252a553c6f30e49234e178886919ea22ac46985cd113a047c39248d59126233a469c1dd03b62ad44a188d3124d22ae4348cf505e22a9c5ba88d911aa22aa44ec86905e204cc2df8cf516be005c44e88cb19c62dd626d84d5099e13645c98c3f1832011c021893912161ae4453494d924a248c47b48cb802e33d40ed81dd156a232c67189249197005c20b89350a9e0124555489d90d204cc1788b5f03b6077444e8943115623ec55a8417125122ae61f8c190086254421688aa913b04cc178886916be235446c8573026621a41788b5f113a17642df8cf511aa076c0ee8ab5002600e4469892d117e152c46585770a4a24bc30d81329197005c36b8649187a09440cb88931195234e00b894d0dae19245b08417187a09440cb889311a525365a48417129122762df8cf511aa076c0ee858b0ba2159c44e86490dae241c29f8ab516c214844998417167a118c2a6894b0bba25325b0c1db03ba2ad400980391186105c45f48cb83b6077446588d3156a105c467489d802e30f45ba8077032e0114449889c91ab308c61f8c190cde010c0228649187a065c44988d5113b10b444e4b5f99ea16fc447895b1682220c294801b16ba192436b8b5f0aee22242a5854d07da2254459847f16692d7e2df833b099e2d2459e88950a9215342c585d102ae22ca5aecce500ee065c0228b5c9683256c0ed81dd0a7e2ad40098889002a00e443e8b4119ca09440cb8b5d912621fa5a0c6490dae118c5a48b3d112e22542a685510b16226444285dd15e1256e0ed81dd1116256c2a78049156a222400e8aab99de2cf2553c01719c5256e441888b1247012460e48dd80ee012447048d789b6135421848b180aa1b9243bc09b02022d02379c42d023118260278b5e88bf11fc55342f18266117c178860d10ed0bc609981db03ba184c306860910f22ad445988d7112e248c4818c3f1832011c0218955122a22c417886f2916722644828c3f183201240218957127a10b445948d783ba076c55a861b1136241c61f8c19008e2ff243cc92f0c3624ca22fc1330c1a117c43bc8770c3621e222fc1330c26117c304860d0c921b5c5a4849711ae154466f895b082e225a46bc6490dae2d2446e864315a62cf41d885bf0b9a235c5b048dd92b2186c4aa48d78ace162c32486d71692190c5398cdf008e089c13385bc876301241d8445f803a118422f88dd1556042c61e8077032e235c02381d7122a2d7445d48d791ae2aae0eb887d112e0b240a88197036a01e4022887e91af075c0ec810b187a01dc0cb81a1009233c455581510592235a678c8c116e222d2672c07b187a04444464cdf88be252c4adcbfd0c36256a5fec53b0bba186c4ac89191703162c5784b61927e186c49d48f583b6075c0a7489383b60764240818c8e0b085412d45c387820e9a295c049035601e217ec1db06820d140ec818d032a06f417e42538a6e0fe45fe4133826623a2128c045033201ca099cce1026621a412880310836237a128cb8110cd04ce440852b02160944036825319c2005419d834704c2170c20c8ce5128e24d401e89cb184619a43378649085a046445480430266311a31bc3e7085a24da2e1c52b19c20124085841919ca251c01e85c9183a272a295cce10b8614aa099c01503ae1c1420c8ce5015600ec31b81331185170e29680150832339455f83c107de310c02489348a57094c0ed81dd19e22ad429c8b61083624ca129c5c304ce338447a82531702219c087887084a7005466f85c104a6219c018802f1112224c441852b05260844679caaf0cf9094e2e08251052619f4557841b04a633cc01e803110d533ce437802f11ed337e44a88750062337a47ac5c304ce338400a8cf3112623d429682110cda19fc67a82930b82172c4a44cf58222042c4464b2185de2c82679c1dd03b62ad46724cdf883624b247accf11105062e0ed81d9032e06940cc88f511960bbc0c545c38b86337c46c4cf18832272a677cb6d00ed337e677886919be170c47588930b82094c336867f02160a4c13588db09b613545fd843099db13a465c4cdf8b8623ac2e0889306760d1c1308cdf0fca33b44424cef99c22e060188ce48b87170c47546798ac608d22e1c1dd03b62ad4670802f06760d1c13085890b82170c44488670a5619e444282350ade158c4458891079201245c0888c8b87106c2e14ced846a158c2eb45c384a221bc66f8909046a15bc2b18925125601241ea85230b86249a66fc26b0fb9120e1358555008e0a4c241822691ff0f9c493467984d615540238679044d224e47f8cdf112523fe126825111fd22be457826d04d2244a457c4db09aa133c26c88a304d622ba675c90904d22292674caed00ed339e1b9838899cb339420c841511113396446841b124d338e2a78ade99c3076c0ee801299bf) (q (ReplayFast.packedGroup 6 0x4d42ab86770c9201dc03d80170032065c47a887c8aaf1d0446288d30c6e1c94474858b0266017c03081350676133c2ab854f15be005c44c856511fa055a2abc741118a234c31b872511d204cc02f8061121623442ab893d0aca23f449f472582660184020826701c61c9449b890b11022cfa392c133008204d439288911222005c2ad8c008e4b04cc0208135111a173439248818266010409a86770c92220403b488d911a243400b8ce9167d18de31b894707aa24d244cc89110fe221444c83d508e5234e4698881802e2202469c13502661d04462806111d2174449f891911a62d1c48849198a9e0f5409a8ade91fb162c2e885bc9197232c1ea88d3879e251a465c93707ce24d2462c741178121d64888913169224223a0c13300c601a409a806d0e8221d44628063076e046439148c587ce243413488a88e830d040998063068e01a4139813500da1d0245ec3c11561226e01a889a8fd714cc3f548ad8366023244dc53f04b20872199c007005604ca0fcc4db09aa2b4409941f783ee07e4199488994ea0842441c3470676075c0ee80c9019a00d412e487383b60774034801290e314c40148ae5042118de1e7863690db148c2bb486b90ca2aac493480992922b6448647e594da0e223f1c06917f51aae1e686aa8f17136c26a84368e93308c379ccf305251b8e13586e315b11a6e0d0846f0d3504d609988810202042c44f805710d104ce09a81db03ba1bcc099888d0e921e2c35c88a9020204d44368927068e0cec0eb825b10123384438839b0fc51e66611852917cd04ce0998749026a21b43c58569046a2204087834703b60cec0ee8013005e096c3f28417005e075c3cc88710fc51f962e683d90b6e1e643f24133826604d4436878b1772220420b892a8f1f0e1c194478b90d604d43a4834703b60cec0eb81dd10e61e3c4468949128e171446b8bfb0026099c017825b1396308c3c5866d015e307a3c7c13503b6077437981350e9221ac4368ce1002a00b446b8bfb04ce1e3c0878417125623dc49688d319e6308a3c7c89111120f643c74873910621cc4044883805e3382439c86d0f3221cc1ec8891049a23f2439c86d0f32076c0ee867d115a004c00a802d082e1e3e0eb88831122225443e853116921184369888f155e0fd4109813d0f1d21ae26d81350e9204cc26a85330ac621ac2184809911a09344e547998f3222223f5c5d50afd1d261a3833b06821d2412d889b0fd609d4404486b87ee160a404c7dd10d622023f5c7eb026a238c4048872915b136c26a84cf09b2222c1268b9291371fac40488e3026a21cc43dc8db04d623aa439c42d1116105c43689248fd7238c09a88730fd621b420b8cea90eb22b413489108fd7238c4398341068e09cc19d874904b604d4099886d0fd621d43ee824d11ee0f6447e487589b6135443a47eb91c621cc0878341068e09cc19d874904b604d40ed81d703ba1fac009487596ca10da3f5c8710fd521ce1a3833b0e92096c47181350266136c0ed84d503ba221443d8437002600c4444887316ca2ec4448487391122d941ec889090130cec1a3874904b6238c09a8133101221b420b88de90e3021c437c703016a1c62436c03119c121ae12688d8901320244424867975e30ea404c1db03ba20244448031002520262ad83c3179e22545b288910b9a2eea3ccc24d11ed1d260ee81db026a1bce01780128dbb0d1c1a081dd03b203ec21682748cfb0eac46b467b81d604620e8c5330b9e2b3a09ac1d1026a19ec09984db09aa2ee4218467b912221cc4a3893719ea01241e7801703b6077420b892b156a23f45a88c42826b074409a88e684cb099449483db128509961ef83e5124d04d65a78133026a175444d894f082e24ca09ac1350ade2edc09941ab918a06ac45e413583b6077409a886710e221b408786f310ea09ac2aa85c710de2ad44358021049a0a4c33e867b155e1b7413282108de71d241e086f30ac21e623a4c13510e2219c0ed81dd10122ad43a4480982661bcc40485cf0b1614cc1a3833b04b616a2404c13510da219c379834703b60cec1a081dd04ea21d4135886f156a0fbc12d886b049a2022437c87110ce1d2620b886e826b33d43798133026a2214023874911961cac03b864314e62b645dc889491971d2409a8885008e33d40ed81dd156a232c455889511ff01dc5768ad88e9304d4442888d19ea1bcc0ed81dd07b60f94444888f156a232c5778b231156225443e887f0332206209ac1350de615843a448cb8de6232c09947498782136c1a384d5068207740ec879904ea1d2421b48d3924e23dc2e38c129033011c5b58ad88f332e3c099413599ea1bcc09981351772005c3cc804700ee190c5398ad91292105c4964799921a105c484413599ea1bcc099834703b60cec0ee8ab507de096c4658135008e1e6209ac1dd03b62ad409a8799921a244c47985c7049a20642ea8918826b005c03b864314e6191455781dd03b62ad40eb8ad9120209341078799002600ec4638135015618e2465c5cf16951bce0e8834703b60cec0ee889110e6251c488810b1196254c20b892b156a096c47e824d0de61c62465c0470216005c0ed81dd0b8e09ac56c86750cee19fc324829300ee09341ed88fd156a24aa3a0c1150e351cce4428913121621dc451472b802e007444447298e521cb439582830e81) (ReplayFast.packedGroup 6 0x23a403e81330316009e2c585cf0aba009a0c5c049026a01dc3218a7311d201f4299818b04ca158c56f85530afe17544ac426587561ccc4578c448317012409a80770c8629cc099806111d62b6446d402789b613542de80f70865005601388d700fa00542b1802711d2136c26a845f04e210ca00ac015004e001c0998035006e23a403e834703ae0d0448488f3121601241e488d70aba117c486827301d604444388247019900560238027002a23a403e818b11ae157422f826704ca09d449e89350ab2044460042758ab62cda132c8e9004e01f40c588d70aba14cc2c58521000e04cc0198037002a1774132811111c509965a389251182118c49d418b800e04cc01b818b07920f6c49a418b924a0f3c4934027800e04cc01b807d11d20d1c1a08561004e088c0c58ab916460fcc5c7827504ca238c1ed88de84cb0d141a08223060a21ec47688c905ba209a0c5c0470ac200d40198037002a001c474853304ca062c26c88b91186044403b88710c86091c5398ad916ca231a26cc03704ca011c01a801511d213643218a7315b2155c088846111f62544438824716c9155e230894289b301dc37581111285117e2c585cf0b79062e132804711d222fc47b89271252062c08886eb103230cc321892d125e29cc2c585210bba24c42ac8699085a2292013c07d0ac223a401381110fd6253a013c8e900fa001c099803508be236c26c80370aae1aec33581a700f61914557802708c2246a013c007026600dc01a801511d2009c47b84631206186c483402791d2009c60588788cd724a447d891f0a6219aa013c531004d1b7636e86fb02721c2236ec13d02761bd235dc00711d20d1c0eb834117722a743f18279179a1c0c09c813d0dee0c7438e4557800e04cc01988b689b314cc5ff445f80fa001c099803711d214cc5ff82648317069c22f892880fb01b4474807d03160f045c3886511cd117e0cb819911a90e6601a80128317062c47342f18a7a06ae01b83a8831701f447481d703ba06ac0c580150036033c12c89ca831706ac26c807d03160bc41cc86ba85e301f426c81ab03160bc41ccc873006e249a178c4d90356062c1cc81db03ba0bc455a89cb12922434294845e85e324241788047114a041403b88af0db90e6602080690aad062e0d584d903160e64020855780c6155c4864399831606ac26c83990d772434023842d0aaf22a40828ce90d750e660c58527073206ac26c82f1115e155c02186dd0dcb041403b46dd8c86192453986d7167e21d22abc8a31292117e02386e485e301b436e894901fa152c2e2890d008e21aa0c5c1ab09b201f40c5845f01fa21cc01a81d705e21b4c55780cd048e2aec4e5445f885a0ac608288a883171364439807d006600d4293818b035601b40eb82b10c8a2abc178842d13962aec1238c2c856321cc01980350a4e062c03b82b1085a0bc65a489488563010c45441ab89b201f43928557006e00cc01a874102221734158842d10fe149c0c58b49167a2404463854d0cd6255c4908b4908c611844aa845f05e1062e00381d90da61b5c557864900ee01ec0228197031622d459088930355062e442818a90ff076447b88bf0a5224b42a585770da61b5c5578649159601ec128891b032e2c8446742b18b9a00dc0888035006623a444088f7117e2294294804300ee19143248aaf0dae084c2bb82b10a9a152c497893110fe24b2440c5cd022200d4019806d11d2075c08e80cd048e22343228649155e1b5c55d8b49167a22e42a684631101223603b8043113d221609d821291032404482890310ff162c2ee853b15e11d06088807d0aae00cc003872509b21d0403b807b008e01140cb88bb119a224c0d3890e8e8301f42ab8035006600dc26c86490dae1d0443f86490dae23a44848875117617342c5856708c62cf448a854d0a76245c2ee852090ff192436b8c3a8e8323dc47985270b9a15442bb455789b221cc392807d03ae07740678aff048e03f42ab8abb0cde192403b804711b5155e57f80fd11d207740eb80cf04b2091c43988f30b9a011c37180771202190c53986bb0aad1c9603e872511d1155e216855689b301f447488d709b21c9600a801d0036075c0ee80cf04b22acc47b44d983ae077439284d901fa032226cc4d919c624d226cc7250222136432288dc89b3044447484db03ae135426784d903ba2abc067824704b22aec6718b928e4b23a42c58725006a001c12380c10e822abc55d88d88e831d0434e8b7311c11d060ee81d90092011c021890b114e09c407d4725806a00cc01b81d703b2033407e87250c8a01dc03d8049008e01140cb8925118223e448588d10a4e19ac590891c8e4b23a45578725117e253447b85bf0a52084c2d482b10a7624ba392caaf11d2149c67188c111f2118c109893b055204ec29d807b0be216a432485dd0b7e1b5c49e854d167918de12380ce8aaf075c0ee88a1033f0964067407d82661d0446280610aae232c03e88851216244c604890c80fb04cc46280610aae1d04465863700be010409a85510e4a1cac00b8019111621fc44c889510fa22c40cf8525110e01f444b47258266010409a80770c8629cc59f826b0aa204d456f89388c6f04cc0208135112224444a9801711fd155e09988c500c21d0409a86370aae24dc4488911002e2d1a2abc741118a18dc0998041000e)))) (q (q (ReplayFast.packedGroup 6 0x179422b82a696730c24564468b89921a2a22cc4590bcd2cde22c812e8d0704f43414b218056032258ac161035d2c3e09e85eb056908362f4820c95ff177466485fc92ab0df426a465f92aa197a137c3150711028e13780a295cb096c10fc53f043d2b46115827285670a841a4421f805e087a106c20d05652b3e1aa813d03c92b261b7838890fb0dd443e46898cba0792170c16709d60b8434481fc871f0dec1c746838d060ad255cc26104ba2ad601a8bf0955700cc16a4aa9806a00cc1664aa786f6135254fc19503912a1e003814e80730d9466782d100720b3a542c00d000e032a540c579076a101253ac35915f529b644a852094cb0ecc46fc4f111bd291664d827693a3090464b45b98b7216ec29045918b220194139492b806600d41694591925609e2051c0a30b21271e32e80ac92b717d462c495988ae137246bc4f511ad255e33289558cb206ba4a9c437086a102c63449518976271a4a7c2cd0a860b424a6c659129706bc4a4c13119490e5e2758499072d228e167853f114506b603681ac928f1f8c21a494389ea29e223bc5f508a6125c0b38476927f15b42fe493d86fa2a3a49dc5a50c6924e65458388926f2c240038b0091d7243401588ea926b138c65282c90c5524ce0b88b9092630d44497c13903c924b602b805b04e524ae2dd823704e505de0bb8b0e857b0d0c15e825c92530d84165825903e5249e1b0888b04ba133c163862a924b04e465748e986c20854474492186c2085447b439186fa0e4248fc5690b792476269891b817a029a48cc0f51721245e1da8434922b16742c9c5930a410e5e229839692270a6c17d4911897e0e6c522490f86c2052c06281ea840f07641038202921b00ac046490b8992133421d48ff86c223fa484cac916120982483c4f1086124161a1825a9207257c08889a6920300ac04748cf89e2233a47fc2170a6a0b3a47ec0570122002407d48fb88b6137247cc17311f20bf2469c4f51582234c53748f985fe15b411a8061040523de015825a91eb085c16e48f380b608da475c00d019108e602d823891b308ec46c486b87062a022d1c5a310d523661c188d891d3031412d48e789322a1a470c06516fd237e593848891bb0dbc186838891b70d0c16a48d98b6e2aa246bc0f514dd2356278806891a705ac07a48d1999e090e1218592919f227c24448cd8766100a465c61b05a1231e1a88274918b0ecc21a48c382f20ee4246451382e2144a460c057012103d607a8b14917f0ddc0ff46bd81ee1af245dc1db053a2a02076c0f301d922e610a814905a5221e06a8377110d22d64d28c9f13a1220626988809163085458048af8286052c00948ab8bd2185a454c165035d03b60768012914f050400948a5853e179a451c2cf05a200e410e45938816164a450c29d0025227e26b843091332f141a4464b80c2192a44bc1f103de00cc3014895853e0d22300c5190a2a180243dc87b05a9224e1a4823f0a41222e1b0888a9123016c118488f84760d8400a8a8504b5223610a825e9117097415cc2b90691221e27581fe910308fc2c9487f86320e2243ec16709d607f235dc6bb043a00bc204487b8686098a43cc5af0b66148243ac36303dd21b6278843690d70d8410b8865847609722d8c5b10b6a1482413c57f18e109961e382648d57042435548098aa221b2295c3d30a551e2e2a78bf68eef0f645d847418a820e82199c4e706651cb6142872c8e6713ac66e425180320942395c35518c11c9625587768e3b0d5c66d47038aca23f237dc06711251bde02c8c488deb0d9c62946f180763092375c067182d154e1be8ae283f317042a9826d03f1082e27a820a844314fc11041918a82064235dc03d17b91a662718cb080d301a4378467d86fa330a335c44309fd18de1c48a8b19b518461aa84af09fa2a6c63045ab95622e1c12d458983e23364065420b870603e4105458186ce29922bfc0c3192915f60af8a608ab3139c27e4557830e2ce21cbc39703f9136e275816103f9136624e850089ab18bc54f449589ea117e0748a6e8667125454342fd82e60e0417d42dd86c2317416742b18c8207fa13ac0af03cd088601a8259044109c629d8b8084cb00742a784a900f2190c5698497076107e62c485aa83a3011c59f419f955e2e120c8c03b0751062e02c81230366064203ec1db03ba0e62020c067090a120417e4015802a010402e833319c1010600a833303f2010457f405580aa09d2020c4db09aa044c2194015802a21a2013c0290a62084200ac8e900fa009c1e081d111ae00540ed81dd0082018c0094041804e0f04474807d0ac214cc2c0878a804f009c0c588e0804f00540ee81db0026009c03e88e916b20054439804100c6099444d819e84cb158429985cf076e15f20cfc26504e2067c4938809003a33a2138c1d703ba2404496863710e1067e0eb81dd0b8e18dc37188f310e22422013c19f031604cc09a804111d201f4445801700ee190c5398bc100c2242c56c80271271067e099807d00c623a45dc878a8317005403e81db03ae062c00b8019033e1cac455887d15de303c447888702aa0b2c3088896833f23a403e80150316006c00e8533033e0ea447b419f91d200540eb81dd033d062e0c5867c84cb0444158418b802a062c474807d0b9e157457f88e90b160eac26d84d50b7a03ac219418b8756) (ReplayFast.packedGroup 6 0x90c1d148db8a4208fc48a48d38b4a158421b84cd08160802458c515077d1eee1ab81e48dfb0d94315441b8502205a162c28b101906f614f8878828f051c0e740cb8022002c06540fb8836264a063c62f018d03e6093814e818f031c07d80f90ba20d842d785b3032a333c5f48bea81f703e41b080c7085e16bc2d9842d0b6e174c2e880d3126a258420281bd01f624dc08580d3058a1bf43dd41bd86c213dc49a88b1067e2b0446981bd097d22c61b0825d11620982469c361126a249c66788db042a234c4ca48db86c2236a4cac255021626524b0c36118420974581833f007625825f6c4e30c552fae0858726832b138c0ca49958dfa26525f4c92b1601227e030889e8dfb12ac25786fc97b70f8451e463786ae18da063c62f018d2f1645781ee93af12ac3ff47bb93ae281a063c0f90b4a031c06987bb04f62f145ed82c501f7124c4eb80fa97b70d84078823b17b62fb2162c3611212002402f82c516052f1627b87bb04f603e42d28361018e03bc5e284b919860cfc1308bdb84ba00d40644bc581f216942eb80c701f2169455f8ab3894a2f3250cc35103cd1eee07c85a5018e1eec4f3c4f7097e129450347bb89ee12fc2eb8abf094a1eea291ca0712d228541f3852293af111421e871517721cfa3cec45717891e5e3ce8797050a1e523cec28b05021e7244fcc9f178e301a44bc89f09211c6655883a10c76150416940f9912e034c066810b094a18bc5fb80f90e31225e1b184e3112d14e629a8539059d2026503896914020f3c50c4603952a33643014523942a25a450b89d7139a148c404801b17b523ee1b28c21059d1ab6356869491a304e40d7487b8e5e1cd413f8742848700f443d414b8fda2fec3df40c7818e090c0a585a50bae0d842d2850f0c5617b42f78579057a2344580836104c20cfc1a38c4891a30d84287862b057a17b42f781d710ea0b2c12e833f18910af61b082bc818f090c0a5850f018e10141b28ab30c5617bc1d440c7848623ec0a585d50af218bc063850f17d20d9431588d118a123ee1b182430296143c30181f08e4316942eb46bb89fa315436342438296001c1218405006e00ec01e862f0d760b4c30d85d68d770d94203849301a6175c085861b05aa0a6c14f832719a212d42ff8571046203e438b8bb90e85090e0a5850f0baa15e435d824304011aee287800909ea10ae52f820186ca0656667862a82970654472814b076610ac21283650402175c2ca85a50b42187430d8015043a23ec45183a905aa070c204420187e62d3c5808c18832b23941d9806300160524100835906422f2c54781c706fa0652100c8e50292052c1d9842b084a034c1b282010bae16542d285a10c3a186c00a80cd11f60b5435d849317ee03e408587198e322fc4390420191ca052400583b3076a018c2ea83f3039e072418e819501f208045fb8961842a249c11f8ccf187523ee14e88fa91cb10ac21283b309ee2c742528a0711ca25844f34ab38b420ea2472ca0706ca239400589610bae102430e861b007600f447d82d492c317545a787ba91f70a7c47d414b84f613dc58e814b12c2279e2eb8ab3081125861d9842b084a17541b1896109c6050c43a414b89ee2c740a5836313ce175c20482f103d5279e0058363076610ac21285d512c3075c4b084e3195618aa4b0c1d709c6137245acaa9019d20961938483904a25744b089e7090622d25e2c29d17d51eee50b841513e507ee5e287bb09d232dc0fd47b5820a04244b347318c1e278207dc5010d8a19743618a6b01a61ed427481ff06560dcc1bb879d04ea1cc2004c009000e03ea628c25f17ed31261b08892966f073c0e68141032905b60b68b36914f00cc4534c45963a047c17884049887197438e4a4b949629441ea897c987b06441674c3b86c2317a619c1270db530b650a854f14012aae55580ce984b00b44538092983f0a7416a4bff940e28044f9896907b62ffa60ec02d05a906ae08f81ab0805286650c89d7179e28025ffc01d15bd25763dd830f0f7104364128bfe82070434081899301fe259a081c103020e25724d3c05d130f00bc048495f8cc607f2086c9a7130e04344af4c19894a265260bc4e9196e07f2460c0b50e010b0601788c085730b0415c42c583920b140e6475b8eb60c3c3ae4c13895e12ac3af487b86c200dc01d887a8217304c4c9810b12cd304e087811112b9303e1df851d08b5236e581825f04ba00cc46d4c0b82ea12d42444995932a281c20b89f29813017c030891297ef30043f047e991420d2238fc30f0e3d1f863f48bf70fc130063ee871a904b33b45dc837706ea20923dac7110f760a143da4bff978a1eea5fec4e906e60ac25fdc37719d92fde140872097e32ee45f3c28b0e212f76061811e979b27cc50b8415140d2f165dc8bbb8f6a1ece13f87b2977313a41b98cb8976f135c21d471b976e1c6a3eec28b050a1f725dbc27f0e312ec60748cc497270e0424a4b7f999216f259ec5eb1679117e27a837d08bd2c6658c8c5103d52dd61a482e304e52dae271815696c3031417ac14503d504a617a812896bf00bc0464b5d885a1002094c1290bc60a9a170c37505c107861aa81e096b3019455642b5869a0ad2035c3bd00d524ce07a893300252d466528cd902a52d061b48348967b0d5459e4b3f8aea282259ec683159d22a625088a88bcb)) (q (ReplayFast.packedGroup 6 0x16943124a3786d2319251ac5a50b11275e567866108cd27461cd89f090cb169443249c386362d324cac3c912d50b8614c830b0bea0b824c3c321012d25c62798c0a926b0a6c18d837905f524ae38e89159536140247dc6c509f123d61be8c2e91cb0cfc12d46ab86f62b72296c52d0d551ed626481ee86eb13a41ba87b48b0f161c28042db85b627aa46dc38314dd1e3627684dc883310644fb42e985d22e0a28dc5150a3616a207fc78d02721d62039c0ff00e522d6021810707ce01da237c5290aed0e4e1ae839288db11b44e18471140911b6237846d139122b6294878a885f137c2174873807a21cc615489787f22ac237ec5510222173437e4875838a024a412c0591159074613581d09013013c5b947218596088238cc6a116e51bf62bb8b6d0a45143e57b850e8ddb0f8460d448f8a8a123a35dc3f5090206ec376442f86be10ba355c24f0421197e02d89868b0f2b0c564457b8272197c4974579861e2b222adc4ef06fa2b022a3c2c7156914ae00d80768a47011c03b450f8ab62bd2267c445087a1d12241c00f150d11de1af862488b312bc280415f82be0dd460b442f8c62189a16ec35b179509be1c48ac30a01052e1a6826e821b139c24d84fc81bf018433c40c785ba10d2051c0df06c6028c06385d51269031e06f83630146031c2e88934818f037c31780c7014604342eb861b0296275a215c4eb08ed09960248264868f013c355433b803614aa175c0f113a10a96152845883ef0d1c00a8595067609820eac1d503ed06ae0148c14829702fc05c85d706c60c9c44d829b05aa04740a1814981ca004a0a3cb1d0291037e08680c701fa037c08f80c10b4a051c2e985b70b6616bc0a5811d085a101c1d184a5185a2ffa0a5c4f709262c741008b8901a603a40a54147818e037c27b85a5021a047c06087210bae051c175857b11ca06aa175c3a3156509561a8889681bf1294063810d09ee047406f80e501d6047c0518255053610ac17585d30cf2051c4048b4f17990bae267829b09ee16fc15485d70b6616bc216842f0d722ef424182ed05d6148c25d849109960802267c035019d120e1b28349099e3382215c3650c36226c55542558c5e043419380a2837b095415c4149880a12fa051c0c701462f740a485d1018e028c086811f018210ac007814f037910ae25280c7014605242e985b309ee0434317811f017603041b085d10b5e1fec3b18ccf11420c6447d8995146e28d420a8a38832b03a408e4149894a031c05185a50bae13dc317872101d60524086811f01820ea407480d3048e03f42df8825179a120c58e84bf09e2143c2bc842a829314d447a40a3829217442d985af06ca06540a485d10b5e16cc2e980c711b6037c0518547023d019e2408066853f0dc41b7882a8293031c0a4811f023a039406f8365053e138c5e2429f853e186c49580ce853f175c2b08365019e22d449585ef053d05260a4810d018e1aec2ea861b0b0d1aee2eb850f0dfa14d41b2811f086a037c07280e901fa06ac38c86bb0e4b22bc43a46bb916a0a6c14f8aad0a92233c3928bfe839f25c41ec898282930524063810d09ee175462284be8293043427b85d7028f2c7428784bf09761bf42bc857b09e217b452f8520821b031c08685d10b6e16cc2d7814706420c740a4811d01d2039406f8385124e333c08f88a704aa30ea0a4c10d028e16dc06388db01a603a4190831d0d75051e08688db028e174406380df01ca32640de4147922a051c063891511b6037c4eb81cf0292033a4ebc11f018d06f62d785b30379151e1b288b5019e0cf4267c365006e080401a8ccf099e151c5364915821a236c06380e90b6e034c249814a91b70474063479d8f5607ee38e8816821b07ec13d810d063a073c0a0829b018e0474072811f013a0d9463c88b4821b031c08e80e5023e1e7429c8c790c5e09ec0fd80c7023e047404e80eb01d2034c0678037021a1754559410d8812275c08648979272079a3cec62f03f6031c08f827b023a027407480eb070a03940698b370f3a175444b80cf124e095446d88a71875236e08f811d01d2039444b853507522aca44bc00b00662a7a3cec5d70b4a1aee252810c8a7305043ce41fb86ca031c08f827b023a02740fd829b063a22d42d285d7063a0d9414d8539090612d40bd88970b05120e27b8365053614e42d284b907e615e428788da83f718bc063811d01d603a4069849303f6169408641fb8c5e031c08e80e901d60e1407280d3023e124c0fd81c309061e7435d810c912f13c42b0855f112d1aee0608afd124d120e18385d709ee12e458183f30a1e1bf42f4857309261aea0fdc0c70c5e047407580e501d2124c241811d01a6047c04e88a7038e1e740ac8c7903f5120e06385d70c5e047407480eb09ee034c07e84b9092616fc241824709260fcc48a80d302192c0e27484e70fad265658e84bf080a308461e82cc92c303545fd495f89d21c5a49bc37309b5234e38b88d309d232fa374c3730dd1234e397871d0e1d031e06388bf842e1c9a440c0d5117d1c8639089150ba61a2c2b085d511a6220410048db91b6147c10049158ba610d2481c4f1091121b62688bb680cf019c1df47b592be13fa2c9c4e90cb6197453586c503fe042427f42dd90da0efa14fc343053e164a10bc7b5120506f6667836105ba0b4410b81bc8487) (q (ReplayFast.packedGroup 6 0x1444d4842d145a09ac03980fd02261d244cc4073809a27ec108896d004228140188aec80a308444b68021140a01344fd8be5144e28442e683f104d22d5456881090cea266433f8b870526093c515404d942201344d48021140a026402689a9042225b40108a050aaa171c0288417133200ac0898bd5144e0fdc16b40518b8e01cc02689a900422814108896d07820f641eb8a27143a158403389c900a21b8c123824d16522662039c04d135208444b680fd1422043c4cc802b035601344d48021140a19a45398073013310b45164073942201344d4821112da0084502855504d6313456c822507ae014416c8a1d0d762722026c04d02122842026c21112da089c4cc802b009a09a40108a0500ba28443bb8a270ac20fdc063852b004e19a4336864f0cfe2c4414980990b7e172c5158533181a01cc15280128a570084502821112da0fdc2b0824f171e28aa063c021140a08444b683f700ba1584508804d01a628b406385c708161b8c123824f145614cc2d485d51461089e20b8a10842308444fd8867044e289c10889fb008e2844088852b10e228b420a824716ca28aa113c21113f614c400d83e10df908460238021140a089c513855104222b645aa8a2d0ce710b44d44211803619cc5398aaf0422308c29683c113322e1c51542278036011c0108a0507de1bc440c89a904d21b943228643155e29cc2968227145614445c38bf5133120660108a05085a28442958a2c8de3008450283ef0a6e15840238819135210b45088a2d02220f9456c8a1d0cee1bc40338649136e09444e44819903228741f28a10903304140108a0507de14dc2b0801b0de2019c4db89c904a206643228819155e28b45a5852d0b9e28aa433c3db14210086010886712da0f3c50848678042219c4fd83c31421219e01083c1172e219a010cabd004225b255eca11003627a60888b4690cf289c294886713d225b400d86fd8dfa28424f4c867004300845084867944e0f345084211803614a432186690da201dc108828f0aed00860108867144d1e665d7878a804327a44d48057004226640158abd022619a40d58bd713f500865e78a2d082e27ec1fe8be3004215742968c11145628bc2e78c0c85b717343cc42d797b20b5c02c809085af281416d82d7143a3166246846d0ff90b6e16d89c8989b2f3c502852b12da171c2aa80fd0212043c4d4899900562bb44fd8bd517b2289a576c05d07e20242295c1110a562bb46264c558b8a152c08883e711660afc502804516e22722309c61313d52fb620a89fa8c470dac5f645358a6a14cc3114bf9805e2fe2171c2ef05c604ba629c1db18f207da5f8c7f30f26200c40087630e562a6c2ad42b386fe08ec139822b06d22fc463c81db05652fc61b4837f047607dc55b8bf083cb0c5452f419d86a21a3c3488a6b0cba29840ce81e498a304f451c486b83b221aa626c04715b12096016882490130f344044b7586fe2dd24a9c4f112a5090e44e824292b70c444ad48a9862222a21bcc37909a9179e15185e694bf297c27e4b3786ce2cda4e8c43f13a121961b488649893028c401427586aa09d258dc3b316353116258850692730d4449c4be989422fa2621c4e303d92fa6275816117d114fe1bf823b04f2075c1b3834905420a8c29f8c3d817a03140094c3b816202bc3cd4b8184f22e041394c2f81da09e2616c00d000e03223f2c7e503f9306e14d831d05a1306620e84c508c930560b0849d182d2e460748b9098170e0c07382029813111427f49fd873627f25ffc4a509f9220625f8a1e8aa70d742708c4d0aa607ba233c5eb08cd156e24e85588aa7156c53885528d6313a444044db995e1ac426d4bf78766240a29fc23b0a7d2fc611d8aa30a7f09cc546853f04b503c611d80bd01e2325a5f5ca6b14c12fa61b9895792ae07f24ebc351063224e649c892e911304f44eb439782c20e5a358c6b10cc908a600d8047111208a2041c0890106004a58dcb27163529c604e803314e12b8e537833503e1162e26f84ef06d607bc6268cd915c62b0404e8a7082af1594314858b02ad22160128aaf11091b9602186e48acf2d545768c4680e7162c2b38520802f010c00b8072820f28444d4810712d92f7601b82f107522f1e2a0862a83672f1c17f823080f3006c0228078833f048c0d9802d033d2c4608480da8a57011c2954adf8222248a568c1010e91164e1b983510b26079a554c13903c51fbe1bf823b05362a0c45d81dd03ee2aa40098c0915a11d761a1833905991d2612687488eb302fc58846098c121d7418a87588c130c5c18c87ee81ff04ec07f453f8a7e2e0203ec07d0265000e304800315bd2c7e0058b1e979b0c745f74bc58d2e15e61a88578977b039c66346a98d621aa25dacbb50d892ede1a6831307112e0e1a78ce696db105c4f7431b86f20c6a5a7c4af15652d361bd8a24966f030c12d44598cba1b1422c431b8636301a4e3c9c70d892bde2748cc095eb12bc27e4add86ba2f2a561c08b023d2ad60e081ee863f0c7c54849c386b2270a559c9150e55236e07388da932f105c20a8996955702a408c40fb93e203ec5054a9f811604724dfc139137d2a261ae838c8823104426344cf8886133a543c49d09f624da536c5eb19060e2252fcac30711198e62186c489f7198c27d4a398bd62a2251ac4e306d628d4642462586d2) (ReplayFast.packedGroup 6 0x27ec01180291332273c44d8a2b008f28440008bec804b06944db4019946200644b6800113f6000c513801d008e284420b8999082a28ac03a804d140a149c03c8a2d0a9615dc36886d714e6192445a89a900c6027402889cf044200d412c80cf115e07444db802513b50146557800113f6000c5138527042617ac0284079800227ec00c8a11082a28ac03a804d140a10b42e88107023a1d1203ac003009e289a026c003144e00044fd801912da149c1328a1d009a153c02486d10dae2b4c32483b10dda11ac5b440478da6191400089fb003225b400e8003144e149c5a486e5145a26a4216804d1409006600089fb0006289c2938019140a011c369804d8f162842023c00113f6011c02689db00b61a344db8003144e149c21c8aaf08c628bc03a89eb038a0e543af8885139d01d602d800113f6000c513852711da2b2c4e78a31005e150c10e8bdf048e15a4516861b0b8a16645154047943a011c0018a27003231640dc8612803301344ed806900ea120454e87e30032273c017865f17f203ac1598bcd0435006603a804d13b6016c34689b70fc62a74034848100322664015887513d62fbc1564075943a011c02689db00d2235402d800113f62a743f18093012205ec5e6848b08ae118400989b718720baa023c00113f600b402340738542328a026c04d140a28440018a27000227ec2938798809b00844e7800113f601341138998809b000c513800113f6269c0898a110eee26a200bc51f0b51000e00189db009a2844000801713f5014e00089fb08c2105420b89b714561c844cc404788c226da00dccc9181900665088001082e27ea00bc415082e28ac44d89988007284400089fb0ac6105451587eb14610006001896d0002289c03983a513b5000600b89cf000625b40238a1107f628741e08019140a153c000801b0da22b4c0298809139226a453882db1331006e00b89cf142200644568a04802f000400b8c29145d005e023800312da0fec00b4019800625b41f88046800701d400180010032289c5778a1d00762d5c5028191145e006c4f58537074e0f0455089c908da068402486a300f1006e297801b06760abc61840199422006403acc21139d006600c8a050b9a2b7a039cc21009b00844e74019808e0fb450e801903220002023c63b0001005e3068a1c800700844ed40018006273c2a2800115b6005c5138001143a000c4e78047072a0062023c075144d00663068a2e8003000c4e780011352005c4db896d003201340398a05117a25b44ed8047144e284408880770c8629cc0e8809880e725b402689db002e289c4db801907aa27a4508404d800226a40268072816f183c032ca3100a3186c517404d802e289c4db80190006273c4768a1107ce044445980b6804b00641f381111166094403d8a05139206945b889ea800700044d48017144e26dc0128003018e28ac02686d3155e308c1788998809b289c032896d144e0144216804c818f25b401089db144e00942e4852d155e1b4c028846f0a9601ca028c3e71421000e5138003155e1b4c0288065940a22b4508405180620fc41d1400398462aec5e989988003005c5138001139e14a4001805112da0fc45028a1110122cbc3c5405180060f0400089cf002e289c0218105187e01940288998809b28b42a585c508dd000e00089cf0042276c00b8a27136e0094001826704da28b40268a2b15d225b40828065802e289c00089cf136e0094296866f0c92172401089db0dca094449183e9139228143758a1c809b00044e7802113b6005c51389b7004a000c1368a2d0ad2099c29e83a7000e08d2001c00312da04140268a2b170e2664568804f8b9a2842026c5c90a5a093c37940038042276c018800313322e1c51585c90a5a093c336867f052603f45d1400395a217245988a2a8003005c51389b70006000400f8019133225b40268545007a23b402d887311362f7c5028a2b0ad228b40fc8ab10dc20f0438c40038a8a00f400b8a2711da000c4b6806500b621cc5ef8a050ad2013c5168ab107822dcc43b869f13321b7c44d81f914550196001896d002e289c026c9db16aa19dc350848f140a202450840038a8a00f400b8a27136e041402681a5033227ac4e4800313b62d5433b86490b86148a001c2ef16e201941188237140a099c2a483d500050136476856713b6013405bcc2b140901d63098a1c809b2ac41e08c470c862b4c0218b72802f26dc02689a900ea281400b89db0042037c4e7401797ca25b4082804316ae037c01b89cf1332093404d801701b6099c3f140178136006432886530c7a2abc32380b7041e04dc00b4075942201344d4804f0a6e26dc08480c70aba160c1d588ed07820ff41fc896d143a00645a381a713b601d43228643155e2b4c1d783ad0a2211b40328aa117c227ac5f989ce818f2efc026c9b7009a017c02b806300c227244b68a0513b600844e780190d3606aa026c04d139e031c0d5c8971439031e02689cf01be031c50240df87de2ac2063c04d139e031c4b688ed17c2276c4db81a70032011c1e98b3a818f0ff4558404d942200844ed804d04a62872026c02113b6013406380df12da00c404840df82220f9439140c7936e00941e083fd07de25b45028111116601ce35c8a2c80a30bc4515404d81d6037a010c021140a08444b6804d13f62f945138a110b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c3a180530e2e0dcc4af84fd0d9e1a5c0a5873b0bda1b1c31f85e909c60d9c37f831902be07bc02886170e7a050c16482cb187a17cc0c4405381061d0c27b82650dfe0c64029873b020a0d3439a83710296297c34884c10d5e0b5a029c4f7074a17b42f782370426014c43c80c501ea254a11bc7430c6a1d3c6428287056a1cd42dd8252845f0a9c28e8236831306241808c07045e0cfc15a8a668627129450f4309888a1402131c30d062620f2053c4cd014d0316062802d1885082e11f826282ff1b6c248410584760e0c0eb83a5020a2d042f0817f041506ae1a68b3882f31b3c34b814a821f05e40d5410586ce075c11d837f156e041431a8699190a169c2f841058b4a219431185430be103be2d28a8c810703bc2748083021e12945dc84fd0d8e19643b18319020a25240d8410f84f60aac077808306e613dc27484a5177213f460b80d301aa1b1436781590d4e1abc34b814b104611140788ca5152a04c409f80a900260ef408784b510860e6c60c410f89e2287c24486350b6e21b2041c0ef09d2075c22284ff0d8629ac35888310476020c3ba8ac510962a0c1bf810e810703bc274844509fe1b0c53586b1106208ec36286af0d4e09ec1b384a50556075c41f85eb194a2a54098813f015202f46438469002613141cd841f10aa165425a80830c46230c5898afe836f0a845a0410f83ae329419d8b5081df1efc08780ef073e333427984f706460c2418c84af13da278c31a8b1d0b4a329454a8b510c4606dc22b8aff09210c263b8876d088a1294184834d0b0d0e9634c893b0c450e7e0778445199a0e7c3ba884b06220aa41d1c32313c10e7e087883e81df03bc3e9844500ca1b1436786810d2e329413d81310f9e0c541a68a6c87330c7c6498a9106f60aac11d81d7194a2a545a0813f036a070c62080bd00260ef424641ab82de004a0c2c3b90805020e25a8013010632a2087c213121e246407a818519ae2bf408740ef8556330c19e8cc502ea03bc49981ab19450b4e3ae8c6d05a5075604b84ed0386075200bc519002d0cee0928b40848b0044092824485ff1294254877885fb13d460288d685eb17b466788791502245c1da8b2900ae10c4621840d115d0bbe1c1858a85d70c4c254813b03a10b9614d831d10d6331c0b98381113e0bf216dc2090fad0996652814504ca2a5216bc5eb0276321a15ac5a70b3e1482108c5eb02760ad2076c29906162cf2021c38304760d9c1558043042203b4289891d14dd010e0b5813f00850abe3588a6b0d8613a460442ad89c20aac1b3858103de00340d542ab86ce2d8214ac4e90c821ac2149c36f109d09f61b987d681f70dec1ad823b05ca2a42010c02101f509c61b8883484d708ec1b3838303b2168c44a88e90b6222ec617410f881a246a080c5930202043c5fe42678b3a031a132c0bd0355094e1c18aa484a30df427a860314dd093618c8a5e8497198c33542498eb20bd211acbc50d9d08a622a88a4844308a43a08221188508a601d8a771662188a113c4f3043508960ac849084430bc431141d1869a17ac0e88388843b13cc47a837d152a32945388ac08437138c074820515c6336405c8cd68427115c0bf81431749037607080dc84230e0c0768202830703840c1419186d6138c5ee8c43007606441d4853d0c4506fe09d81be83f30c5c30b41f1883a1aa423241d589be18c428441d18d5a11a20dfc5eb08d106e61d183a1000e22c20d5c13f1265069e2f58888834b0cb44ad41a18bfe00920cfc3b31206233c46f845508ae174c5ae8879073e03d209bc3b312e10446330892e821313bc270850a820f0c640d78c4f0c2d037e2f4861881b70a6c61a82d4818f08ec19b82a104ba0e6454640b7953609d204cc30f06220c2c3b4407b80c61bba03cc4df0c55008e3ac8bb3014d0086010802280eb04fc3ac4065894a1402029c5a501463212028c36703e1013e19e827c809b113465e4047808e04ec09e8752808f1e8c09c876a808b044c486402796a6189a012c5f50001008e4cb898e804303ec4cb8418803b15441144019896e141a002c2151141000e025809b0009000600089fb0006289c00c83d914210066010896d000227ec00e80270dae192437289a90046276c00c8003144e149c50884050222105c216807700f62664516804518aa27244f58a710049010e3da8ac0804f000c513804f008e28ac0138a1d0046276c0018a27000227ec5a48a2d004225b400e852711da15dc2a78a051422044402180770c8e19342118429089e13dc0a380b713d6070c4db8463145e09c43108acc8087010c339402780060004010801909261022011c00113f600844b6801d0006289c29386fc804328440238a2b0046276c01089cf0006289c00089fb082e1ddc4cc89a904b22ca2011c00113f6284401184151455008e0018a270032008c2a78a0507ea28740018a270c1a0192011c003144e013c00c800113f6000c51385270aee1b445698a11082a105c515899900460fd4502880913522f545948259139d008e00089fb0006289c01185270aee284420b8999081e1b4c36a867f155e016c00c88ef143a1004306845d08c215bc51789b700a6273c0138213033e2f541258249055227244d486cd0212013404581bf0e2227ac15581d4809b00ac5c28125153a1f8c1bf826705fe1e3c14a40238002) (ReplayFast.packedGroup 6 0x1a54359806482ab0554417828f100d05561448281102904d620d8830814f29bc19f80a715c504a6148872d0516202a085c44510f5040e4578c4281f713c46314035847600d2046c015011a07da052c02f005a1d74490400980121c9a048c5650581022655885ab04b901be221874e804f32142718026809317dc2fc804880af043c0aa4027804e0ad2004c009054d00d6115806f00fa0d22004c009006a004418f8056806b0044004809100ae022407b835b09e22a44649823b06f609e45a08399006a187426e8427169a192c117816f02fd022658386ab0ad223cc10b40618d5608ac29f4059845a0ff201ac23b06b600d202bc00900222a441bd823b06b6024402b8b41156e2dd417482a10d7a2d342dd85b9056a086202bc0110012024402b83b304122a441bd823b1682016426b84550bca222c2d385b9120d0166278808901ee2ab424885e3152601845a640578022002404884f700b2015a048c015026a02362ca888280b32a4411d835b162603ec5ba82e919aa10b45a6405780120044548837b06b613dc02b83b118920c9202bc01100120824548837b04760d6c27b84cf11c6016444582bb0b56015a02cc35b06f608ec1a484bf00b102262788b070d5616ec5ac8b5b092101be151822d04cd0186556893f09210166278825304f2178c09485fd0776122202bc4f7099e12fc0c440558572096a024c2e7112501161a1812f15f90026008862f00b2024400880490012015c1d984f106b619f404484b515ce2c2448480a504b631bc3818321151e123419e88251195002602c804900ae00441ad8045011a2d7c004802d04be096c1c683430c360b52024c05900c2004404883c10766042c04e8049076619f425a8009080e23340878212809311ac222810b048e238c4ff896713aa01241d680550a1e1a7414482d9155e1d84188806f13c20e2c19281bd0552040a030c4f1193e33340304103841e272a02cc0110c5e004404883b307da12d408183ef00b2243456343ef87662f041f7410386b60fdc08143ef87e20fba109c3f90a6e2b5410943f787662c9c5e084f107ed0246008862f099e004431785850122103c20e810b12ce28243ff8b0907aa018c4ff441d802219f44f3438d86fa19f46668325071901863f186b900c2029220cc5c514190246008835b042e0254563802b0122003402c805d1712237c55a8b20881f23f433e80948803182c00043fd8bf20c021dcc45507710fde0c0843517ba0b042ae840487e313c40c08435164e12442fc82c087df13c421a8b27166612420c0c3b3171101ce0c0807287db13c421a84330ce2102c64543b98bee179a01aca97006a09720c4c18913e211844d943b1847624b4048802f11ed0eae19d8a550b8a296a19dc5c10b92295a184c1db0ccd0be6616890084671afc64f823304622df447042d789d213ec35842c18b1e16f2158c3bd15f9094e2788253069109e62f2834884a71794243848b077a2ab20aac4b517ed028e41f80ed109501461f483dd12dd00460aa8743054e0ac40aa874317a2004402880a302aa0d8412984b5038a070413c83b884a712942228a0680a305543a1805100222f442528253014616942228a0707f623ac01042b1802201445e8836101de219410a85a511062c0454185b7148905560aa872684f3330c662833d05820b32129c0950145090e1d085410485084e1d988ce83a30dbc3e841c989822ffa0cfc2f90709061e14287ec82ab05540ba86c50cba231a0bac4a5061105560288792826f13dc25f8a068193129452f4047907e2b3c3d5401180a204dc008895f094a13f4362865d07561c3c39d813d14c50046028813704a600441d98047094a0cec1dc404786d216942db8865151a10d401ac0351601004602883ed00a20da412985a509e2004419d823b0b6e219454680351602032413b8279081a0dfc54e843a8023011c028813706d2094c2d28493088a0b5c2db8865151a00d458080c904ee004432f815505620722023c4f700a212fc2528046826f094c02888d9026e061c1d981d102ea12d44b8819f099628da0e8c1510dba33341918083135d061e02884a5030e1cdc385873f087a24545674187894a1c3c39d87350e8e0c541cd813d06e2074209bc253030e28dc2658213026e0ec2109cccd0646020c4f6418784a60ec42528187096a33341918083088a27820c3c19f030e05d410943b180a20ec41f6c4a5088a1404362865d107e09d43d543b184a6236402882d70677111428086cf0d2e1b1432e833b159e0ec43d042d789560b5a1dcc7d3055e20c219dc28510450c4e42a8775107e1eac2568ab2856305640bd8312808f05444da8a070896011a129c2b1067612d412943b186e2052a1d7c42308f90eae3858acf0e6d0e8e1d183ab078e26521d5ca0307c225921d1c9ef13ea0f544b1439f83b6256210cc21904b90cee2678bd114250c4e25187d506ea213216bc855050a20ca158c05109ee054415886dd0c6a26e2158c4f70c6a0a9e2228a1284a713dc31a8312846f177c24841f386ce004c61e814503e5084e191808313c506262678a06828713a41584105964e124207ac0830745031603681b08133145c31140838106026418c83150ecd020e04c876f062e20ea029c3110fe9014625280830e86014c4af871709fa0dcc367869702961cec13d84f7074a)) (q (ReplayFast.packedGroup 6 0x2eac66c8146815718bc05587650f9208943d084e91386184441140ab8c5e0d7c05587be816702cc008845f088a1c9a059c003002218bc509406f8f8a1c743c44003800602cc222806e81671294001800901661cd441c828f101902ce00180b3001204d416b815d8e9e0a0c3974135844e1c5a059c5010d8a197400180090022087411c8227101a02b43d040ab87660ddc1098ced01a62e22001c01108be000c22187db10721dfc25781348007004400184e30dea129422f87ed026a1f1403bc2830fb5000e008845f01fa01dc3b287c900061e8203bc01108be019436386590d8a197425281350f121d5c5a78aa9027202ac3e780b308be03f41e0807714d21f4203bc311035e06c40b1815d0c72191403b413586ee04d211cc70f0e5e12944954237846e02bc0588794846f11d4383422f987621ba113c28105122082112c82b02be1f220cdc19b1769084618c821082ab002c124412982aa03f4094420f8b960cea0ffc45f04a107461b981d083f3138400c40ef86d203ba0dfc00910010156548823b06f607dc1ad805483030dcc3f240ff832e03fa085c3610fdd041e2758a8681470da42d2862a80530d440ad4011805210f40518763021607e408381810faa13a40ad834f1036004425784e909fa1b1c31f865902b60d441a6834b1772034c0af84f7037d041e051810b03021d8c0148445020e00244af815b069e1cba0c0c37106e61f22083c76301460c6425783b303f207fc2748ced182e056c27e80d302b20d2c3638181118a0414083863f0ba217cc455862a83ff1d8c08580a313ae1f243c48c6b0f6507e60148443087a218405180290886042c0fc8763095e04d43ed41f986e20dcc3e3410b8ec600a4222843d0146042c3a380e9044e155c53d89d70f59042e0fc87630052028c0ff8009021600a20ffc0e9118a16cc2d781810aae089c14f89d70f4207fc2d2822e83ff0c64100832302a21e9c175813b082a26ea0fcc7630052110c22280a300de03a41138557053e275c3d841ad869e056e257824c82af0d4452f4147876613c41b58699190a08e4664851719a22c2c5b58236820b13c408240a3805211143a18029087a215410780a30eea056c0fc869903ae138c0ad8c850b4208e407d84d7076613c40518cb509ee20c43e984a506ee051c06981ff0cca196441f83170be204ec2ee8225035d051e11c883f190a0dac27188c5020e055c2e78159163607f40c88665028e04ec32c81ac847332142cd85a109c628dc34c84f103220bd2109cced182e034c0ac810683f31dd41d984e309e232d441887d3094a0ddc6768c1709fa034c0ac86c7118a2c9c31f85af0b6617442488623040217cc2f481f9107d083e0518775196a20c43e984a506ee33b427e80d30d8a197410940a3805211143a18029087a21540748557044e083c0ad84f303b20ecc0c088c5164e163c2d980a304370d946678626841f00a40ad843d088a1d0c42a80e90aae089c27981d9076606044628b270b1e16cc2e882010147028c3d5415b8052110c42e4135982e33b40ac80d307dd041e27883b3118a2c9c0ab84908053083c1b5815b026a0dcc01484f70eca12bc133850102be0d3c1a686c71056203441186590c7e041a107c02902b604d41b9820e826b00a409a87c8820f0a6c00880c3074a310c2f4813105920b2c472810682b700a441840df86a2298c0cd8ce6805304d43b1802906e2037c3df84e917fa0a5427f80d30d8629ac562827f02b6002443d415b89fe1b3c34b8bb70d8e18fc32c84f7095e099c1a58351037e204c407815b0f3506fe2d281bf107a1e9c1d280c30bd2310c08c826104be04c41ca8343067e041a0dfc2390f25037e1438804818b0a1c3ed40298ec6086c1bb8135196a13fc3618a6b028603640698ac5052a037c2df8cb509fe1b1c31f86590d8a1abc340865d0e86129442580c5102e1c743d5815b107e0d4c18b85eb027606fc30b8619056e06c4014839d0736153415f415b89c6056c2d985af0402333c2e8869882b713dc0ad88c5097e2512062c4a509ee094c41f8b4f062e1eac0618c43023204c40624253842608e61d285ef0bda21e44a942138f56084c08d40df826a32d427f86c314d61d8c10d8ac510960ddc0fe81590286034c363863f10ba094c06f8283102d037e42e88550aea12bc27b8635047220fc06f831284a70ecc5e083f0847321541218910843704d43e9415b9966138c0eb84f103220a8c26e840d020622bc039875881bf0c5c06f83a4800713a427f86c50cba1b0c5358aa9125e02cc195814303fa056c001416f823a283411c89d4826b05bc09a821b00120b1439a421b89e603a410d8557053e083e3b2820f0f4105be0b78009026a09fc129422f84fe1e6a0b7c0e90aae13cc10d813502de12bc28086cf0d2e08ba107c35104cd05be3aa877102de15e209ac20f02690a8e22a84d708a2241c1dd847919a2250451e841114a5086631a8c850d3214ec2d4851f0b1a2dda09ac1350e85083e279821b0f561dd410784af0a021b1432e81fa841f1dd400882190f56129428086c70cb22e44252801101d2155c0ac8139041d09e618888d084df0d3c46e4267895e0c641374253850a1cba117c3710f260d4443f421998d60042109c0a91551083e02981ae837b15d41cd83ea831331e408d4135801204d400487dc82df) (q (ReplayFast.packedGroup 6 0x40c196835112b61ea2081c37102b501563d78293109e0c3449c402980aa0a6c08184e7093a13f436186c514d6197449b802912621e2443587a080530dc4014879282070a6c3d781030fae054c435883482a70dc44eb40f386860ce416840c784760e041b381d7151a097405e8035069209cc07980c6804b00940018801093a1c9c22284f70976281a0a3ccd905fa329209ac5f50fed036e0d0873c80ab13dc5f84025804a01543fd845f00062c0c1ae80db0886200424e84f90d8e196409a8afb060e329409887bf093a2c5209ac8010f7e054c3f640db96060d7443187db093a036c0b08afb09fa0c1c4a686c681b71f6c0a9883880ab015406d849d08be1eac2ad86c70cb22e4c425816504f1036e02a80030339015601280031606036c24e84fd00aa1b0c36287d302ea29ac32e873302be1e7406982b310950156581816f00aa06843e84055893a13f4362865d182a054c0a38135046e0cac112805503cd05be27b8a6917e1036e581886310ae1ebc3eb866b0d861b14535865d158a1cac4278a69108901961c08a6f04061324032409981ce16446054065830605f43ac86e7022a00b40f64025804a0824001816f004a2a9c66584af09fa1b0c53581d710ae068c3e98c1502be1ccc1b6884b01a6138c1b580990536036c5a182770b6a019204cc4fd02c21b1c32c883f062e252a012c16f0006009466584af09fa1b1c32c81a910ae31ac6528099026222a44254099952a02e4652836b09c6075c1c081830eb21c94122859b013106a60018175004b000c22f8024833700b408f4025833612741bc85ff004a08920cdcb0303361b0c53587d7158a0de4427419b89ee0bfc27e40df81ca037a0b7c16f03362a9c3d5419b82de000c0cd81d90706039c0d48ccb095e13f4362865d0e561e7441f823b1546168c1b088950b6106a622f819b82de000c5818aa7095e13f4362865d0fa6215c60a832b125d05d63e9883102a6215a0b7c00302de05d44aa87aa82df000c0e9816f12aa332c25784fd0d8a1974357885708a604e44978aa908ca0cbc20984c682df06a425782250336054c0b7826683532c0c27b84af0c2206a410d883102a61f4a10dc62f138605bc0a988228353215c31789c3097605444df419d88be215a012c153004a1f420cdc84f02be1f5a0bac7af0f421e240a9c3771829040e1a884e906e6067427e8a5f0336305a071c9c70a01019610d85d10401000e001820900c9037e040811c813f14f42a0847680cb01943b1406f8c36283a032c09f00de01940048805051e1f9a04fc0650e4d01be03280df00ca002403780e30e2e1f1414587d280df019407186c314d613a4562806f03ae002400184e306d62a5466c8ca50b12032c04f810302a604dc425828b102504de1bf8af2820713a43a1872f06e606b2037c06500de037e5ff817512bd01be03280090d8a197403786cf0d2e1b1432e86c314d60194004810314c2037c387828b0f35040e03280e30d8a1974004879c81c72a9c0014065800606a4071810304da0192081c2490471038e12886cf0d2e093408181a9043a038c00184f70c6a07445db81370f9d09b622187da826f13dc64286990a7617b425285b9026e329425f82cb059228ec136830d10a60a343e0426d84762cda128c24d020606a410e80030d9e1a5c0e88bb70f9e03ac27885b719021a2c659840d0e49090e12189fc849b038c0d487d2847314042568238849310f411c42198612054a0d4c4e915ea094410e810309d21b0c5358ac510a6038c0d4828d10261b0c3678697000613dc1b3823b01862cdc54684e3043224a41d2421986e62edc2748a6b158a20f20d4c10309d21b0c5358ac501c6212a081c251043a038c00184f706fe075c07582b30431036e0eb836b06fe0a6c1a482411686138c116822b0402333c08188af0b42036a0d1c0c301dd06761a881a9033a339c32d81a317d506a65318351033a06a4673421d843a0944126821d01c60924136421d81c6094410e828109ee18d4193895d13d90a06274826d0d8629ac56287f684db13a457a421d8006038c27b82510c6a23c4541821c84cf1f443c487d306de275a128c2510005092636186c50d9e29ac32e86970f3a298406f879b06320922129c71d1262205a128c0eb0b6e047408d8137196600ac04942498e3a2e0c3d5421d865218244f640e38f7e000c1bd80e315120c1c2578ca5026213a400184fd0d8e19640d8806d168904de07588c4826b1b0c3628a6b0cba2b1409a40e380060874124824d06f60d6c11d84af0fb6110c0718136849b1f6c037844308b109263c9824909d212bc27e86c50cba1c743f3424989d2000c1bd835b0476092425784fd046e038e53a88bb124e16542d38015111e225463c80e31701092607582b284731f5407585b7118908de36186c514d61974562872b107901560548054843b000c10e837b01d616dc66982278236047401580ce843b0dec11d8cac81f713c407d8acd09ba086c43c83bb10d9084e317835f0c4a1694130854704b905be4aa87be82c70cfc26a40ab84da02aa09bc1370ead051e3d4815f0ea902ae069826902dd004611b899a8007000c6098011015618bc00184f7110102ae0018c13000602cc05541378f122acc3e741358f521c7440940b3887a110c43040ab826e000e2528011000602cc055862f09c6) (ReplayFast.packedGroup 6 0x1fb4012828710ad03162c28a48804b03143f6802502d606240da84a506ee13a40018bb9182e13f406b80d90d8a19743c881571432298c00f8121061e065c0b4c1690c7219520dac2870fd906263f680c5004a05ac25287ed00060ddc67680d3182e13a427e86c509ee05640d1865d0c6a1e741218854818b00343f680c502e300343e9416b82e205ac2bf80230ef60a1c3b9417182aa215c143827f103905ae2bf800282ab09ec00140259002002401240e996ce242c31540dd82ce0dd2022c94301710036006845f008900360068009017e03740df89430bfe00042fa883c801b003406e873a801b011406e80bf0cfa00340ff88010f4e05542268848801b011406e800d0c5e033407487a682ab139c65e880e801b02fc022837d06ba32943178a35152a0e4400681b5040d03a6057899a808b0374022883e81bb02fc022893d0ff5011606e804510450376022824501ba0114011876c814f03a427a849517220cd40b581710eb20554053893281bb03a45c8816b02e2062413f87de808b0914022825101ba2ec405cc5ff000220ac2fa8834808b091402280bf01ba2ec42ff8001100217d41438852808b02fc06e80b9008a09fc108879a808b0dc45d885ff000209fc13183610b4a01140548255061e1fda131c81f0bea204a06ec38105360c7447c40bf80461d8a05cca7f192a02fc05c80dc84a70a1c4104245848a208c12982450e69094e12282c5037e094413d810d0d8a197446387a084a3008c3b242499976231a122c285048a1cea10bc1c1042d0916142824504921c6a126c2870e9d092600484a505ca2004273837104920d4438f8a5e849309ec3874245850a008c37f41178292045a0e7c1cf00a3091402880c6848b0f5c1f183e512e508f64bf8a4b07a225da0e7c1cf12f908ce5058a2107b227da040c0870102004a0c5c18b1721084e060888c840b06cc17d42038c0a00020c2c4b50309072e5c48435014616bc2d98cce821f072c0e3808b097103862d2853918f203941de8cb3171216bc2d98200808b097c1308215067e08f42898ac1040613440708c99008901ae29c806b00fe31e2035c0bb0a72043c119806b18f105061b4861b11720b3c1688259028206b456b801282c718bc04b81630425079e14c830b03cd037628984cb09922b04102833d01c20374453812e848318bc4c341ed98a21a140f64239845a2d9a114c5ed045108de18c8be8844b0dac58c421d84be098410a8ad715f9084610e80850421026611d8098844703ac54f421d892a2e4419f816b02e2144c63c86b48437186c45141af8c6a06ba108cb9101d205ac0b88c790229083625c81cc83db0d5458741e786aa07842f5868283a707843308c5081332ef41c18098836f01fc009406b81ca01aa0d7cc85186e1a620d6c23d0d6906a61878636834b2b3c54586e8834712d4532419d88a6125c0d3418d8c3211c430a418798a2198462b4183873626720bec55f0c02160a0bac339048216220b7c29b05a9057e074811a82b7171c5114129857a2ae2065c2850dfd031e51f8a5107be25fa032c23b06fe06da02ac0cb150a0632014c65b0d6e239a012c1290e51008e00180250046111440084d90d861b3c3438697018e00a418c828b10260dbc0d28ac88053031c01180fd00520154032836303ae138c2c48107848204da032c0250632009401180031002111426c86cf0d2e031c03286c50d020e2414583310422203a081c7ed01cf09fc3f340c7804a008c0018801088a041c01480c701ce040c0ad826b052220120adc801093a13dc0c787d102ca2542081c23b088a136436786970d8a1a043618687020e075c131829102060e0c5a0829702b620f41b7895a82b7138c1a681ab10a6219410680a2820707445db87ce81cf200422284d90d861a1c18c829f093a139c52f8285065a256c41540c7804a008c0018801088a041c01480550f7e0a44063880480ab00940c3802380520094001802300aa039c273849d09fa1b0c3678a6b0d2e24dc08182090f8a09bc3e84103853e054c186810282a7204c13f882a8207139c24e84fd0d8e196452f834f102605944a540e78e960a4c427881f061a0d3c073838902a61a4c5818659194a2e440988159094e06ba073c293109e0e243478a6b0afa0b6a032c34f069a203a02ac05518d6200439e84e7093a0c3427e8a5f0d860cb4343895a80ab0db41b7829f03a21cf411d8098804700a40128003020601940af805509ce127427e86c314d624dc39380230f7d01563a5881f00aa056c011c0e711b6060c60584c909a605f4011872482b70d3c13e815a82bf040c0af84e7093a13f43618a6b126e2eec38d818309c62a5405c872482bf1d2c40f827102bd019600180250052040c0b784e7093a13f436186c50d9e29ac3408697126e01940ce873a80cb05d40d180e700c9068e3e7819d976e0cc4108417597262eea0b7c1030e96207c0af8b9304f9057e02a81ac82a70d3c138815a820731ac39340c78b4a031a02acb93160500a601280030052111440084d90d8a1974463879280531e4c012800300522004273849d09fa1b1432e838704a500a6014805509ce127427e86c30d9e29ac3438697126e040c0a9870f0f121e843d4823b0706039c186836f02ca09cc564822305bd054e27e86c50cba24c2081c4e7093a13f4361868706e2)))) (q (q (ReplayFast.packedGroup 6 0x12e023807d003e0d7c025862f1796025c03b8121020e02d2025c0b709d2012c06c8ca5152a04c4054814b016605a40a0886082d313e436286a70b2e10840a9c39b0ffd04ae05687b081b3041c05bc04b00fa02dc6528a95026202a40a940b58f1202d43e8404b808e01f41af80d90c5e13545e5809706da012c03bcca50386287a025c01f0242012c0db80770f5d012e3eb804b0f1104863db81b70f4d036603e801f01b2329454a8b03026202a43f988050b2e110c27c86c50d4e1abc20f84c508cd043e215883c81b30364083c1b70f25036603e801f0f6e1ef403e80d90f86074c3c340d989ce110c27c86c50cba315c3c0404b80961ee2023c0470ff503266528a95026202a40a040478192011c1a6812a808f011c08740c9808e01f43e240478192011c00f80d9094a041a06cc28b0e7503260908047808e03641a7801f194a2a5409880a902d213a41b9814b019205043f84169808e329454a80d9015204c403e8153829605043ea414b994a2a5403a807f032206120a0c43d0736128c0a086c509f2130c26081f082831a9c3578c1882570dcc27480c8820f0d3c1b9810681b30a2c06c807d003e04ac38b40d9808e01f41a7801f0282054c023807d160606446528a9500ea01fc0a5849301b22a54652807500fe100c0318a9e82a7007c03e804702822c0c6528a9500ea01fc1a7849b02970dcc27b8bb9182e297c0698159060e2a7c10641419606129427e86c50d5e329409887d714721f3a095c801021a1b3c34b837302961cea090c07d17cd040e1bb8830814f111405340c9862a0322023c4a50206007c03e80468207040c05b410f803e203a081c103015a007c3f9410789d20792081c4e917fe040c1b98178816f01f408380b6808f32d427e86c50cba011a083c07d015a1e22081c01f0f4d02de00f87ce814f02dc27f407d80fa029c3018cc5152a0dac27185890142329409f8cd903b2007c27b84f503fe2464095815503d206bc34c85d1178503a63578a38814f029c03e40e796f228e2056cacf0cba1b1425281c9034d01f603e80e701d2007c056865d0d8a043410488010cfa1f82074c07d04123002056cacf0e7602b440740e79286039c074867d0f5503a627a80e70f5e1eac086837d0d862b0435b815901360cca073c209070e01f43cb870e80fb0824006807d159e0d5432e86910d8a039c086800d020e09c4074838914f205cc18384e509fa124c2518102820f333400681ab02a5040e0e6808b0ff903a60d5882904fe204203ec45f041201f205ac0b503cd039e22f80e71762215a073c01f102e061c41f409b8bea1ea203ec79b0f5609fc3d0404b85320c2c0f6401f8552007c006807d009602fc13d878880fb007c02580bf04f601f43f6809b04fe1eaa04dc04b017e09ec3cd407d803e012c05f827b04820aa401287ed06ee01f423584a517f6034c60b8159063624d4365894680fb129403bcc1702ce1ea2025c2a9003e003402587ed00fa09fc3e982a9003e0034025807d0fda02fc120807680fb0aa400f800d0f89012e154801f004a126c15480bf00fa007c01285590d8a19743dd813109ee11ac02587ed06ee305c0ac809b04fe07ea04dc321021d01f600f80bf00fa0904081881680fb0aa405f801f004a11ac252807d0fda0ddc60b815919da034c04d8253102d026e18e829b06ca312c18d89350d9615b43f1821b01d101f6154801f004a1fb41bb8c1702ce204a025c1df0552007c012800d0096007c3f681df0281016624d8960809712940c48558803f02fc13d820900b21f1425280590f3601641b2807d06a213a427e86cf0d2e339c18386c50cba298c50c801f1772026c3618a6b14c204840988159009602fc0cb823502d211ac0da881280fb016405f8c93102d01660de81dd039608240de81a3094a08240d480591606039a02cc0bf06ca0c740838c1b0bda0a6c4a78bc902ee0dfc0bd805900fa22620d4c1d103521f420d1c0bf03461f4a0eec2090f11072e0e58209037a0a343ed41cb837a082405f8c930fa506f63c984a5036f13a407341b585360dfc60d8bcd04720bea0d1c3650642068a0c4c6c50cba06220d1c62f071d041e14d81771932077408341898f121c5c05687c482e311cc4ea416b8d121b120aec3cf149d055e0178c1c82ab138c095862281c308ec1b0870481af21f453586c3021900960558025048201ac06b40ab8fda0034012806b0fae038406b81bf06b22f2c1bb8863088602ac0a140e1801a01ac3eb80d710c609ec27487af0496207a035c02501c201aa0a0c4e9055e1cbc252870f01cf32fc38e40e18482000a035c7ed01c20094001832106b2039c0048bcb151e025c19e833f0282084c035826081cf000c13d80e70f62055438e882082ab13a432e86c517fd039e001827b01ce0ddc2748321088619ac0a186c30d8a1b240698a6b0cba1a940fe8159034612940aa8283103606f403681c702622aac0f1415585061e6a073c2af02b9038600687be810b02140db4025804a200206bc0230ef9009606b87ed0006009429c836501ce055c0df40d78fda035c0128155000605ac0df84a506ee33b406985a504260d8429c80e103960ac4130416b894a13a427e86c50cba1e7206bc00d0fda00940b8800301ae0d9429c87b302af1694070821c81b312ac42f40d780121eca012c02510c6) (q (ReplayFast.packedGroup 6 0x1a4c2f581f90c7e21342ba818c802f003400f800905de1f4c170884a801b003454a801f194a04fc1b5800906fe138423581d702ea162455b80a108b61e32006c01f00121604115837f047603dc1394009801200346538823001a329c00480170e76154c6538add0f9e221c3328a99021d005e0068009002e0a14653883e802f003465380090e750036004827b0006211a004c01f0012329409f800d152a0dac27084ef08d6075c15686030b122e7405084dd02aa005c22d400d8c5a0422004c009001a000c41b400d801a002663f8009003e20e40fc822113a220ca004c009050a0932006c00900060a143a6400980120034319801f8006200a006c00318fe216a004c009001a2b74652801f0c62075200fc00310a20b843ec400d801a06440fc885513a22172006c00310b20a24416400980061d0c3a6871705c2328439e4003801a08240048003017e01142738025001a324c00f87170fa61114124401f800602fc012801f011a0024001801f017e00346498025008a08ec1b082a900b22a0c080804e8013000c05f8045003e002400687890176035c3d440038fe600240118003008a002403587928013008c00440118fb60a4438b40098ec60024006801100861efa004c009004e011406b800d03ae00441b380ef017a219427180a30a861fdc11d837f156e16c401a4027808e01140068373004e129460b81670522214a027c84b088a037201ac23b06fe2adc512822d006a167412e4047808a04343618a6b10fa013a013c01101e2138c11d84f706fe019402381f30a2a03dc01380610c69013e008800d0fee03c4271806503e603dc03087fa808f03c4271823b06ce075c1bf8065156e2d040f985b9045603dc0274009808e002405f836b03ae003400880450476010c02cc00d0e761c5c09b80d70e79002602386ff016201144af8009015a1d0a022c011004a06fa006c023001a022402c804501fa06fc03e8764808b0224053809a801b0034011808900b202c43b2400d81120164235804501120164006806b0ea1029e01287648137022405586f88113008c02c800d0166026c001c04700061d5437f8089014d026e0238011037e000c02c80b5128601640238011037e000c00685ff0136043205ac94301b5026e00086c50136197413a40b3808e016405980b1019502ce059837d028d02ce058877480b3011c3df80b30e4e1fb40088059037d02ce0118765055e1bfa056c4e3175604c405640b184ca0042056c0e717fd002624d84e7062a0d3452f83730e21000e0018009002102ae0df80108133158c180408989ce1df2035c4530936069a02bc5f51095011e05f802580d6088c035801101121fb40238099004a211403b8057016102661bb849b19da034c54f40478112004402387be80af002c02b4089815a02d2035c7ff013202d40358089192616140598b3f0191022604c84f70c6a004403588050aea08ec1b4808907360312035c0b5013202e400882dd01861fb425580d5089215d428086c30d8a29ac32e806b09d20ddc0a181fd01a6056405581150152078c0f08131038e0c843f940ab9122161413489d880d71f4407687cf015601ac0d040d5816a1f6c42980d7004a032605688488187117c05cc09909ee18d40598a1281331ffc00880b90022058c00885a506d2084405a84ab0f7e13a404c8c1719da13f40ac80d30d8a1b3c32e86970ff60d446738a190af20c1c054826102320d0c19f87f700fe081205dc31d021502e611d85b701d632b41bf8a44816f01dc0a4405788ae015a05ac7930022030c1b381eb027e0aac4138077022d02c656180df18f1027e1a18128804f0d9c01340518926014204cc3730205025e06080e080d711ac035406583b60192012c2a9004901de05d81ac8047065c011404d89e205fa024c2ed0091009e0eb802680970da4169404781320032008c7e70096011c03e835f009a18bc00881d709c6329454a8393146a321434c8c4b0c0604c45428231014216842cd8077012e26ac06a80fb0171025e0eb869909c6007c64285a10b361f3c2528445016a03ec4004077894a18bc65283930e6a32240e18a3304d226b2008c04d009601dc05b84a5008e03343178961154e004203bc04b009a011c066862f00ee02c44cd4077809601dc0268097008e0334317807d0e02230425289a303a612d43a54097808e18bc03e801f013e025c2528961154e1fb204bc4a5012d027e066801f0e2602c422289a0809b01dc03e801f013e01341128ca50262036406487db09d212942f58bff0d8a1abc51c8801096a287c4e68a1b0c36093c50b40d9851e2122026c09f00fa007c026812b01930a3c04f404d809a1e943e684a515ed013622680c909d201343d340c98f06129407140b7809602dc056870e816f007c39d407780ee1ffa05ac4e7016901de0648076816b03a447d409f80961c9a03bc4a50096011c03e801f013e01dc05a80b7088a038a05bc785154e02da05ac01f00fa02d405687ac80ef1c3438a873906ae01da04fc0470096036431780cd013e041c0588182820f01f400f809706a6041c03b870e813f18bc04f83a080ef04f403b41078e02230409e814081b3036422580e3051e1ec206cc04b00fa234a04bc0970e1102de157879e816b1e8c42087390f9613a40264097836e1c4a025c4a5009501de274816b09f9) (ReplayFast.packedGroup 6 0x49c26e842700262014006808080270ffc2c2400d8b9a1062002c01f193a001430d859f0006047c0598507016e03ac072815f03ee02ec2768c8f00ee31cc63b8369001a1d8c0098073097a0fd400c891f0862135c5cf82e305ee006a00cc01f0166141c001811f193a02dc002800d09da02ec30d836918e601dc647815f01ca03ac0098073097a0fd43b181f700321c0c21884d7173e0b0c0cf801b803600d200cc01f0166141c001811f193a02dc002800d18ee13b405d85a70c360da403b8c8f02be0394075801300e612f41fa83ff0782167c0fb82a5056a15c421384dd08f610c43658af10002024400c802308e6262c20b89d280472db44c8401982e227fa009c1f7070a0c9c00d8083131a277420b89e0801b007c64e861b023e02cc28380eb03ee323c639836918ce06ec0e2800d002601f2006c1c5037600645c586db00460004096830100a20b44006401b81e61fa2009c01f09da31dc1b48c1b05422e7c10f816d09ae096c15a8431067e15a463d4005800602ec01040038176007c0598369000a01e431480030226006c00980b916c6007c63b8805014628342e58a28802702cc00f850718ee0fcc009401b8006044c00280bb003e31dc2c280b9002710b402288048007006c00f8369000a01e403b80b30a0e0474001801918ce024c04281bb013e011c0974003823a007c059850700360da40028079017631dc0018ab9047608fc00983f516fe10d2009c7630ffe161400980490465004e2b982330b92015c4d983d91361000e08e801f0166141c00d8369000a01e405480bb09da31dc2f685ef000631144a985b9165a0232001c0b3003e141c08e84bd07ea0ffc3b1801f06d201e421a80b30bf60af42838493023a31cc0008013058e000c510804993ea105450440038c16277c4d2800313c1004e03682cd060e004c09c87928037007c0598369000a01e4024804b003631cc283811d017a070437b815105920b2c533833f122601f200dc01f01660da40028079017601dc63b80e5016e044c62981270db602e402680191932006a026c049003e02cc1b4800500f202ec08980e518a602dc09386db01722e84538804b18e60544164830100f9012e00f8369000a01e405d84ed18e631dc059804b01ca02dc0898c53024e137436d840b0172158c0618ccf02a1012e024801f01660da4002807918e6141c08e80bd0382016c37b8151029a0b241658a67067e08ec0d94049809202cc00f8c67000a02ec2768c7301ca02dc538811318a6049c1cf86db009a102c0a880b90abe0802024c01f00ee31cc059801f18ce02fc08e40058152007c03b8c730166096406280cb0096032430d8005009202fe622815109063092024c01f0166141c1b48c7300ee012425e408182b62822024c49300da04c43b18081024a05441678307002706c432b87930cba078a002c0c90c36007c0258259018a032c2ca801504ae02ec647807718e631dc0598369000a02fc0ca81310ec602a406f801302a2049418482cf06da0c1c3c982550fa600943fc4005803e065430d8595002a169c647807718e602cc1b4815101a2053c07c8483053a0014167811d01d6013402483848097007c059819304b20314065804b003e096406280cb0ec6323c63980348197165400a80bb003e323c03b8c7318ee02cc1b4801918ce030c64e80930c36004c60f800d107e1eac3ff813d0bd610fc4de409380fe2be2025c61b003e323c04983270095032664e801e818f0ed448b855d0171031600f8c771009030e00c8507038202fe08e8585016e30cc05c40bd9726062c0ca40bb8176169c1d440bb86d2007c582807880c32cc403083a680a7014c3ad409b880e026c3ff40b9880a0e8c3ff4029805224ba037c06f141502d6647801e8157252411b40a789be319a002cc530009028e2e385c11415026e04d80a7014602ac4bc40b389be007a017c02f023d02c61d0889d178d02b6259801e8157029c1e68982814f026c05183e3079625ea051c3e707ca057204dc23d14960fa41e98a4c80a70c64029409386c205ba01ac1510069013e37d804e812327144e084171311023625e8093077a32cc5e08b2701220412044c8ff15c101f62ff806b8002019609a880080c3150403c405986d2167c105405782762122028c05710ad013e45b886903322322002c36106921fa400280c10085011e5938b351785011610783ab0b8e173452e4043866e2412001c003068d00d6194860901fe26ba013c09d02262c82012c4eb02c212641cb84db0c0e255a011c0690023109423e400d8006200c008828d001900460088c7f0045004663f8848801b000c40184df002e004401288490032210c2ba843f001a2afc504402584220c5401180250f5e06943eb4025850e00943c98b8d0152074a012c19d0f41008e431819d0f6100464078011103d005e0018c7f100500460ce879a801f073c028800f018e0f6c521400f87ce2f6a004c01f09c200246338800801309ec0088009003e138423581d706d6329454a86030b1204fc54280a109da13746078432801b21244e888428013003400f873b0012003c648801e801f160400782ab0d7a13841b3821703dd00460fc801e801b0034004801f18b604fc0a2837b0c6210bc64686c10a19003600f8c7f002e003400f800905de004417084eb062a0d34429818119ce))) (q (ReplayFast.packedGroup 6 0xc393401d8006015200dc0170059004e00b88048013000c004401180761b9a002c4eb02c2128409c8025065600142bd86070051000e05d80c10192029c00188050fce0a343fd400b801600ac011400582222492000c089004e022400080ad002606e404340018376001400e8000800b02240134001811200fc04480ad0002071400b8005005d000601880170036022c008807f015a07142c28033000200d45958b3500ee011403c8084806b022c00d80170b0a00cc01f40318062006c0088a128063005c03e8089000a284a017c9e117322cac2008a08805b16140434027802e161200fcb01010100560218c030135001e00a8c2d077e1bbc28a82f3000e009c015801e802700b4009804b0072280a016c9ff00a22822009c96b00922592008c089015a0044009817d00d5004e044806d002601fc0568089005e00d459a8031005900d6044803e805f02240568013005e01cc04480ad002601fc08d803f166a02ec21b80a10006024c113402f80e20c0c01f40138022022405680350bfe019402c40118022004c01e8089005e06ec04680b3008e14d2017c089015a01ec01b802e807b02242c28010806b02240364011811201b4008403381122e6a008c013015a022400881bb00ee00fa008c0890021004e04481c50026161400840138112071403680ad002601ec017c02f0145004e08e80b9002610b4018c00f0bad00be0448152805b2e6459a85d8803b0fec5cd401580da00d401685848023047c08e809d000602cc03680b900c6007465280cf0016004405683bf00d2303c2b586db00b20d141a08041060a0192008c4bd002a004200ec063013a000c01980cf03ae01d425e80118166004200ac04f0ec5003e00780010196005401880710106019c01f4015801e00040658595000a00545918485015100560658001001e001400a8095014a22744f840158376227404b89f116460292007c5d5001e227401f400f819600045bd8595002a175400080cb007a06ec44e80b9164a11ec36d811d117d0006023889d013e000403883bb0ac200140658595113a12f4504806f012e07143984001819602fc01e85950b0a007430d861f005e00c400a800f023a2e2c068800100ae054c4fa405780ae18144fc40d18b2a02a60378203141100be068802f03ae180c2c480a916dd00be0028585019a28244c9802f18761d3a068c0050b0a034200ec5850196000c002801d01a302b418180d0803b1d8c0018005014e091c2c280cb0b2a186c15a80d3003a0c0c4e58c21012d00760378a09138a1494069880100d20c0c0b289d5003a259a069c47f04520ee407a400f80c6003a068c89d012d032e0598090806300c459840838baa161203dcb9900f6047200fc083003d0206040801e8047008c00f400d801a007a030c061003d0316575801e8187311400f40c1962e007a05fc503003d02f6258801e817713b400f40478c5a007a01ec505003d00ee270801e803702ec045801b1402281c036803b13e5006e05d808b00da006c4ff803d13e1006e023801b13dd02ee05d8099173102ee045806d006901c6001851a80b302ec02c898100ae261202cc07100b2296205dca4712ea00e452040918a0e007a026ccd9003e075c639800906ce02446524043809a25a4500804313e5004e2ed811d0026047a01bcb95006300c401b40b789c6029c058c193003d029e318801e800b001402d874e8133029c00f408d8b062eb404c4037806e047a009c2f1002501ce0898020809b0234039804d13dd02a61d784bc814b259c02189fe8147258c02589ee8127329454a809300e9021e04b808712c6015c4b54087807227d402c8086813f161401f407980f2218a028c05112cd025e043896680db309c5cd811e806b00d4036403f807e025c4fa803b1405025e02b804913dd00fe4ff89f1007e2822048c23b06fe2a0c10c408d92ca00f44b14089896e007a043ca0900e227c2042c1531481020e2768081166a2ea2040cba715d501de5c5807680fb143400f40798bea214a03bc069060101b64fa8077142900d601a805700da281a01ac9f3006a27c203bc01b141101ce1ef87fe80e30f843ff406d87ba1ffa02dc4410ffd01661ed87fe80af0f643ff4053893e1ffa028c3d50ffd01361e987fe80970f3c3ff4049879a1ffa023c3cb0ffd010e1e487fe807f0f1c3ff403d878a1ffa01dc3c30ffd00e61f387fe806b0f8c3ff402f8aea1ffa016cc75003d008e2708a7d005a1b9a00dc3d70ffd006603887fe802702e421685d8801f00441df400d80620182003c00f08121ffa001c00700260c1c00f8003018231f46478369003200f401d825b0eba1822003c013003e000c0608c7d191e1824001800706d2003433c8013060e007c0608c7d191e31dc10a825b0086014c04485ac8033000c060801b0232004c183801f18fa001c0998c8f016602e430482150032010c02c83b50071006e00983070006007c0608c7d191e02943044013800603040cd80030182004c018811e8027007c1b48003018231dc6478c7d0036097c02180b3007e021c009832902ae186c0c9401b818200ba009c7ff0b0a004a00cc36901621ffc003800b0172003c36d8011181d004e4ee89e107b22792006c0c1012e2a3411d8ae50cf5001621f87fe8007000c08d80b7003e000c0fb84ed18ee02cc283811f000a) (q (ReplayFast.packedGroup 3 0x243b180030003001400080b500521eaa002c001000a1d8c004802a800b000401580b70076000c0618801015600c2001c1970006002c01b805d06d60184013803e8007088400d4001800200140ef802f0072008c4c9400186d2001401180b303be00043b180190162259c0078003001a0082000c1df000200d404c80231002014c4cf8007003e0052002c0b30122000405e8763000a2002001c00305f1008e02d80228073000c11740198032008a00bc0170db100de001808e806b02bc0114033888e008a018c01710b900be00180cc805b005c2de402b802e1ec2014c291004500961448022803f000c015801e8047) (ReplayFast.packedGroup 2 0xb5002600a400980010fa608240128830800300140008003000e32940fa800b08d6003c0048161001900260048b1f003a048c008400f80160584235800903ea00340c78b1f161a1bdc1db805f018a10d4205804d005a005c1d480c6801b00cc4e2400b8076030c4004007800200243b140038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21090 : (runProg 6 (evenMask 217) (s21090,get4 s21090 0) p21090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u38 := (R (R (R (R (R Z5389 u20 20) u63 63) u84 84) u102 102) u127 127)
  have u42 := (R (R (R (R (R Z5402 u20 20) u63 63) u84 84) u106 106) u127 127)
  have u46 := (R u45 (R u42 (R u38 Z2334 38) 42) 45)
  have good : Claims4 f s21090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z767,(R (R Z7454 u16 16) u80 80),Z767,Z767⟩,(R Z1865 u104 104),(R Z3049 u124 124)⟩,⟨⟨Z174,(R (R Z6042 u16 16) u80 80),Z174,Z174⟩,(R u24 Z1204 24),Z2224,Z3564⟩,⟨⟨(R u24 Z356 24),Z6386,(R u24 Z356 24),(R u24 Z356 24)⟩,Z1410,(R (R (R Z2461 u16 16) u46 46) u64 64),Z4751⟩,⟨⟨Z554,(R Z6861 u104 104),Z554,Z554⟩,(R u93 Z1591 93),(R Z2677 u84 84),(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5505 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),(R (R Z7474 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R u38 Z1950 38) u46 46),(R u126 Z3201 126)⟩,⟨⟨(R u65 Z227 65),Z6114,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1292 93),(R u60 Z2252 60),Z3649⟩,⟨⟨(R u1 Z408 1),Z6518,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1451,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z574,(R (R Z7015 u64 64) u104 104),Z574,Z574⟩,(R (R (R Z1759 u97 97) u102 102) u106 106),(R u126 Z2771 126),(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z5613,Z88,Z88⟩,⟨(R u93 Z1082 93),(R Z7746 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u38 Z2043 38),Z3339⟩,⟨⟨Z285,Z6198,Z285,Z285⟩,Z1344,(R u45 Z2302 45),Z3756⟩,⟨⟨Z488,(R Z6601 u104 104),Z488,Z488⟩,(R u93 Z1491 93),(R u113 Z2556 113),Z4855⟩,⟨⟨Z606,(R (R Z7297 u16 16) u80 80),Z606,Z606⟩,Z1818,(R u24 Z2844 24),Z5210⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5785 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1145 u88 88),(R u42 Z2151 42),Z3458⟩,⟨⟨Z331,(R (R Z6314 u16 16) u80 80),Z331,Z331⟩,Z1383,(R u109 Z2359 109),Z3824⟩,⟨⟨Z519,(R (R Z6782 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1531 93),(R u113 Z2604 113),(R (R Z4948 u20 20) u84 84)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1834,(R u113 Z2928 113),(R (R Z5316 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5421,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1870 u104 104),(R u60 Z3060 60)⟩,⟨⟨Z182,Z6062,Z182,Z182⟩,(R u24 Z1211 24),Z2237,Z3575⟩,⟨⟨(R u24 Z363 24),Z6410,(R u24 Z363 24),(R u24 Z363 24)⟩,Z1414,(R Z2484 u80 80),Z4755⟩,⟨⟨Z558,(R (R Z6917 u16 16) u80 80),Z558,Z558⟩,(R (R Z1629 u16 16) u64 64),(R u49 Z2682 49),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5526,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z7479 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u103 Z2020 103),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z247,(R Z6138 u104 104),Z247,Z247⟩,Z1307,(R u60 (R u42 Z2258 42) 60),Z3674⟩,⟨⟨(R u65 Z446 65),Z6542,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1465 u84 84) u124 124),(R u49 Z2526 49),Z4799⟩,⟨⟨Z581,(R (R Z7080 u16 16) u80 80),Z581,Z581⟩,(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z2783 u102 102),(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5649 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),(R Z7758 u64 64),(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2047,Z3357⟩,⟨⟨(R Z295 u102 102),(R (R Z6234 u16 16) u80 80),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1349,(R u109 Z2313 109),Z3761⟩,⟨⟨Z499,(R Z6614 u104 104),Z499,Z499⟩,(R (R u93 Z1499 93) u125 125),Z2575,Z4890⟩,⟨⟨(R Z613 u80 80),(R (R Z7305 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1822,(R u24 Z2853 24),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5970 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 Z1154 24),(R (R u42 Z2162 42) u46 46),Z3488⟩,⟨⟨(R u103 Z335 103),(R (R Z6330 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1391,(R u45 Z2386 45),Z3860⟩,⟨⟨Z536,(R (R Z6786 u16 16) u80 80),Z536,Z536⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2614 113),Z4980⟩,⟨⟨Z715,(R (R Z7441 u16 16) u80 80),Z715,Z715⟩,Z1838,Z2946,(R (R Z5329 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5448,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u38 Z1930 38),(R u60 Z3068 60)⟩,⟨⟨(R Z190 u84 84),Z6078,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u24 Z1221 24),Z2241,Z3615⟩,⟨⟨(R u24 Z372 24),Z6426,(R u24 Z372 24),(R u24 Z372 24)⟩,(R u60 Z1423 60),(R u49 Z2490 49),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z562,(R (R Z6937 u16 16) u80 80),Z562,Z562⟩,(R Z1655 u80 80),(R u113 Z2720 113),(R (R Z5084 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5541 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R (R u103 Z2024 103) u104 104),(R u126 Z3306 126)⟩,⟨⟨(R u38 Z263 38),Z6158,(R u38 Z263 38),(R u38 Z263 38)⟩,Z1327,Z2273,Z3710⟩,⟨⟨Z459,Z6562,Z459,Z459⟩,(R u29 Z1473 29),(R u49 Z2532 49),Z4815⟩,⟨⟨(R Z591 u16 16),(R (R Z7192 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1789 u33 33),Z2817,(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5701 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),(R Z7797 u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2083,Z3384⟩,⟨⟨(R Z299 u102 102),Z6258,(R Z299 u102 102),(R Z299 u102 102)⟩,Z1356,(R u109 Z2318 109),Z3793⟩,⟨⟨(R Z508 u106 106),Z6638,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u29 Z1503 29),(R u49 Z2579 49),Z4907⟩,⟨⟨Z618,(R (R Z7412 u16 16) u80 80),Z618,Z618⟩,Z1826,Z2868,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5998 u104 104),Z159,Z159⟩,Z1193,Z2199,Z3498⟩,⟨⟨(R u103 Z342 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1395,(R u109 (R u103 Z2419 103) 109),Z3875⟩,⟨⟨Z543,Z6841,Z543,Z543⟩,(R u29 Z1555 29),Z2626,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1848,(R (R Z2996 u106 106) u124 124),(R (R Z5342 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5469,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R (R Z7470 u16 16) u80 80),Z928,Z928⟩,(R u38 Z1940 38),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z194,Z6094,Z194,Z194⟩,(R u29 Z1255 29),(R u42 Z2246 42),Z3620⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6446 u64 64),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u60 Z1432 60),(R u113 Z2508 113),(R (R Z4784 u20 20) u84 84)⟩,⟨⟨Z567,(R (R Z6944 u16 16) u80 80),Z567,Z567⟩,Z1712,(R Z2756 u62 62),Z5092⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5583 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u81 81),Z7713,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u103 Z2028 103) u104 104),Z3319⟩,⟨⟨Z275,Z6178,Z275,Z275⟩,Z1335,(R (R Z2289 u106 106) u124 124),Z3719⟩,⟨⟨(R u42 Z472 42),Z6586,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u93 Z1486 93),(R u113 Z2552 113),Z4828⟩,⟨⟨Z599,(R (R (R Z7201 u16 16) u64 64) u80 80),Z599,Z599⟩,Z1800,(R u103 Z2829 103),(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5743,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z7806 u104 104),Z1140,Z1140⟩,(R u109 Z2128 109),Z3434⟩,⟨⟨Z317,(R (R Z6294 u16 16) u80 80),Z317,Z317⟩,Z1360,(R u109 Z2324 109),Z3800⟩,⟨⟨Z512,(R Z6698 u64 64),Z512,Z512⟩,(R u93 Z1527 93),(R u49 Z2590 49),(R (R Z4939 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1830,(R (R Z2891 u88 88) u104 104),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6026 u64 64),(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1198 u88 88),Z2217,Z3506⟩,⟨⟨(R u103 Z346 103),Z6366,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1405,(R (R Z2456 u46 46) u64 64),Z4737⟩,⟨⟨Z547,Z6849,Z547,Z547⟩,(R u93 Z1580 93),Z2660,Z5042⟩,⟨⟨Z742,(R (R Z7450 u16 16) u80 80),Z742,Z742⟩,Z1858,Z3045,(R (R Z5367 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R (R Z7455 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1866 u104 104),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z176,Z6046,Z176,Z176⟩,(R u24 Z1205 24),Z2225,Z3566⟩,⟨⟨Z357,Z6390,Z357,Z357⟩,Z1411,Z2467,(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z555,Z6863,Z555,Z555⟩,(R u93 Z1593 93),(R (R Z2678 u84 84) u124 124),Z5060⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5520 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z7475 u16 16) u80 80),Z936,Z936⟩,(R u103 Z2015 103),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u65 Z232 65),Z6118,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1293 93),(R u42 Z2253 42),Z3651⟩,⟨⟨(R u65 Z434 65),Z6522,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1462 u124 124),(R u49 Z2523 49),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z575,(R Z7021 u64 64),Z575,Z575⟩,(R (R (R Z1760 u97 97) u102 102) u106 106),Z2773,Z5117⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5616 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z7748,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u38 Z2044 38),Z3351⟩,⟨⟨Z287,(R Z6202 u104 104),Z287,Z287⟩,Z1345,(R u45 Z2303 45),Z3758⟩,⟨⟨Z491,(R Z6602 u104 104),Z491,Z491⟩,(R u93 Z1493 93),(R u113 Z2557 113),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z607,(R (R Z7298 u16 16) u80 80),Z607,Z607⟩,Z1819,Z2846,Z5218⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5859 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1146,(R u42 Z2156 42),Z3460⟩,⟨⟨Z332,(R (R (R Z6318 u16 16) u80 80) u104 104),Z332,Z332⟩,Z1388,(R u126 (R u109 Z2365 109) 126),Z3825⟩,⟨⟨Z520,(R (R Z6783 u16 16) u80 80),Z520,Z520⟩,(R u93 Z1532 93),(R u113 Z2605 113),(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z7437 u16 16) u80 80),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1835,(R u113 Z2934 113),(R (R Z5317 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R (R (R Z7463 u16 16) u80 80) u104 104),Z776,Z776⟩,(R u109 (R u103 Z1911 103) 109),(R u60 Z3061 60)⟩,⟨⟨Z185,Z6066,Z185,Z185⟩,(R u24 Z1215 24),Z2238,Z3595⟩,⟨⟨(R u24 Z365 24),Z6414,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u60 Z1417 60),(R (R Z2485 u80 80) u104 104),Z4757⟩,⟨⟨Z559,(R (R Z6933 u16 16) u80 80),Z559,Z559⟩,Z1639,(R u113 Z2708 113),(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5531 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z7481 u16 16) u80 80),Z979,Z979⟩,(R u103 Z2021 103),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u38 Z256 38),Z6142,(R u38 Z256 38),(R u38 Z256 38)⟩,Z1309,(R u60 Z2259 60),Z3689⟩,⟨⟨(R u65 Z447 65),Z6546,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1468 29),(R u49 Z2528 49),Z4802⟩,⟨⟨Z585,(R (R (R Z7081 u16 16) u64 64) u80 80),Z585,Z585⟩,Z1765,(R Z2809 u63 63),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5662 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1106 24),(R Z7769 u104 104),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2048,Z3359⟩,⟨⟨(R Z296 u102 102),Z6238,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1353,(R u109 Z2314 109),Z3762⟩,⟨⟨Z502,(R Z6618 u104 104),Z502,Z502⟩,Z1500,(R u49 Z2576 49),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R Z614 u80 80),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1823,(R u24 Z2856 24),Z5237⟩⟩,⟨⟨⟨Z139,Z5974,Z139,Z139⟩,(R u24 Z1155 24),Z2189,Z3489⟩,⟨⟨(R u103 Z336 103),(R (R Z6334 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1392,(R u45 Z2395 45),Z3861⟩,⟨⟨Z539,(R (R Z6787 u16 16) u80 80),Z539,Z539⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2615 113),Z4981⟩,⟨⟨(R Z718 u80 80),(R (R Z7442 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1844,(R u60 (R u42 Z2962 42) 60),(R (R Z5330 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5453 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u38 Z1931 38),(R u60 Z3072 60)⟩,⟨⟨(R Z191 u84 84),Z6082,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u24 (R Z1224 u20 20) 24),Z2242,Z3616⟩,⟨⟨Z380,Z6434,Z380,Z380⟩,Z1425,(R u49 Z2491 49),Z4771⟩,⟨⟨Z563,(R (R (R Z6938 u16 16) u80 80) u104 104),Z563,Z563⟩,(R (R Z1656 u80 80) u88 88),(R Z2731 u125 125),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5550 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z7617 u64 64),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R (R u103 Z2025 103) u104 104),Z3310⟩,⟨⟨(R u38 Z265 38),Z6162,(R u38 Z265 38),(R u38 Z265 38)⟩,Z1329,Z2275,Z3713⟩,⟨⟨Z460,(R Z6566 u64 64),Z460,Z460⟩,(R u29 Z1483 29),(R u113 Z2549 113),Z4822⟩,⟨⟨Z593,(R (R (R Z7194 u16 16) u80 80) u104 104),Z593,Z593⟩,(R u103 Z1796 103),(R u103 Z2819 103),(R (R Z5193 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5704 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R Z7798 u104 104),Z1114,Z1114⟩,(R u45 (R u42 Z2084 42) 45),Z3385⟩,⟨⟨Z300,(R Z6262 u104 104),Z300,Z300⟩,Z1357,(R u109 Z2319 109),Z3794⟩,⟨⟨(R Z509 u106 106),Z6658,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u29 Z1505 29),(R u49 Z2587 49),Z4911⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7413 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1827,Z2871,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6006,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1195 u88 88),Z2209,Z3500⟩,⟨⟨Z343,Z6350,Z343,Z343⟩,Z1396,(R u109 Z2421 109),Z3881⟩,⟨⟨Z544,Z6842,Z544,Z544⟩,(R u29 Z1556 29),Z2628,Z5006⟩,⟨⟨Z722,(R (R Z7446 u16 16) u80 80),Z722,Z722⟩,Z1852,Z2999,(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5472 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z7471 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R u38 Z1943 38),(R u126 Z3195 126)⟩,⟨⟨(R u1 Z195 1),(R Z6098 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1281 93),(R u60 Z2248 60),Z3642⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z6494,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1440,(R u113 Z2511 113),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z568,(R (R (R Z6945 u16 16) u64 64) u80 80),Z568,Z568⟩,(R u42 (R u38 Z1723 38) 42),(R u126 Z2762 126),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5587,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R Z7717 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2029 103),Z3320⟩,⟨⟨Z276,Z6182,Z276,Z276⟩,Z1336,(R (R Z2291 u106 106) u124 124),Z3735⟩,⟨⟨(R u42 Z475 42),Z6590,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u93 Z1487 93),(R u113 Z2553 113),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z600,Z7243,Z600,Z600⟩,(R u103 Z1808 103),(R u103 Z2832 103),(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5746 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R Z7808 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R Z2133 u97 97) u106 106),Z3451⟩,⟨⟨(R Z323 u39 39),(R (R Z6298 u16 16) u80 80),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1368,(R u109 Z2326 109),Z3811⟩,⟨⟨Z513,(R Z6710 u64 64),Z513,Z513⟩,(R u93 Z1528 93),(R u49 Z2591 49),(R (R Z4940 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1831,(R (R Z2892 u88 88) u104 104),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6030,(R Z166 u20 20),(R Z166 u20 20)⟩,(R Z1199 u88 88),Z2219,Z3545⟩,⟨⟨Z347,Z6374,Z347,Z347⟩,Z1407,(R (R Z2457 u16 16) u46 46),Z4738⟩,⟨⟨Z548,Z6850,Z548,Z548⟩,(R u93 Z1581 93),Z2666,Z5043⟩,⟨⟨(R Z746 u16 16),(R (R Z7451 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1859,(R (R Z3046 u124 124) u127 127),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z772 u80 80),(R (R Z7459 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1867 u104 104),(R u60 Z3054 60)⟩,⟨⟨Z178,Z6050,Z178,Z178⟩,(R u24 Z1209 24),Z2235,Z3570⟩,⟨⟨(R u24 Z359 24),Z6394,(R u24 Z359 24),(R u24 Z359 24)⟩,Z1412,Z2473,Z4753⟩,⟨⟨Z556,Z6872,Z556,Z556⟩,(R Z1604 u127 127),(R (R Z2679 u84 84) u124 124),Z5063⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z7476 u16 16) u80 80),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R u103 Z2016 103),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u65 Z233 65),Z6130,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1299 93),(R u60 (R u42 Z2254 42) 60),Z3656⟩,⟨⟨(R u65 Z440 65),Z6534,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1463 u84 84) u124 124),(R u49 Z2524 49),(R (R Z4795 u20 20) u84 84)⟩,⟨⟨Z579,(R (R Z7071 u16 16) u80 80),Z579,Z579⟩,(R (R Z1761 u97 97) u102 102),(R u126 Z2775 126),Z5123⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5642 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u81 81),(R Z7753 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u38 Z2045 38),Z3352⟩,⟨⟨Z290,Z6206,Z290,Z290⟩,Z1347,(R u45 Z2306 45),Z3759⟩,⟨⟨Z496,(R Z6603 u104 104),Z496,Z496⟩,(R u93 Z1494 93),(R u113 Z2558 113),Z4864⟩,⟨⟨Z611,(R (R (R Z7299 u16 16) u80 80) u104 104),Z611,Z611⟩,Z1820,(R u24 Z2847 24),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1147 u88 88),(R (R u42 Z2158 42) u46 46),Z3463⟩,⟨⟨(R u103 Z333 103),(R (R Z6322 u16 16) u80 80),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1389,Z2382,Z3830⟩,⟨⟨Z522,(R (R Z6784 u16 16) u80 80),Z522,Z522⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2612 113),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z7438 u16 16) u80 80),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1836,(R u113 Z2939 113),(R (R Z5323 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5430 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R (R Z7464 u16 16) u80 80) u104 104),Z883,Z883⟩,(R u109 (R u103 Z1912 103) 109),(R u60 Z3066 60)⟩,⟨⟨(R Z188 u84 84),(R Z6070 u104 104),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u24 Z1216 24),Z2239,Z3613⟩,⟨⟨Z366,(R Z6418 u104 104),Z366,Z366⟩,Z1419,(R (R Z2486 u80 80) u104 104),Z4758⟩,⟨⟨Z560,(R (R Z6935 u16 16) u80 80),Z560,Z560⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2714 113),(R (R Z5075 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5537,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z7484 u16 16) u80 80),Z980,Z980⟩,(R u103 Z2022 103),(R u126 Z3304 126)⟩,⟨⟨Z261,Z6146,Z261,Z261⟩,Z1321,Z2260,Z3691⟩,⟨⟨(R u65 Z452 65),Z6554,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1469 29),(R u49 Z2529 49),Z4809⟩,⟨⟨(R Z587 u16 16),(R Z7157 u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1787 u33 33) u39 39),(R Z2810 u39 39),(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5671 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R Z7770 u104 104),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2050,Z3373⟩,⟨⟨(R Z297 u102 102),Z6242,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1354,(R u109 Z2315 109),Z3763⟩,⟨⟨Z506,(R Z6622 u104 104),Z506,Z506⟩,(R u29 Z1501 29),(R u49 Z2577 49),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z616 u80 80),(R (R Z7404 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1824,(R u24 Z2859 24),Z5243⟩⟩,⟨⟨⟨Z141,Z5978,Z141,Z141⟩,(R u24 Z1158 24),Z2197,Z3491⟩,⟨⟨Z340,(R (R Z6342 u16 16) u80 80),Z340,Z340⟩,Z1393,(R u109 (R u103 Z2410 103) 109),Z3866⟩,⟨⟨Z541,(R (R Z6791 u16 16) u80 80),Z541,Z541⟩,Z1553,(R u113 Z2616 113),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1846,(R u126 Z2979 126),(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5460,Z35,Z35⟩,⟨Z926,(R (R Z7468 u16 16) u80 80),Z926,Z926⟩,(R u38 Z1936 38),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z192 u84 84),Z6086,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u24 (R Z1226 u20 20) 24),(R u42 Z2243 42),Z3618⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6438,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u60 Z1426 60),(R u113 Z2506 113),Z4774⟩,⟨⟨Z564,(R (R Z6939 u16 16) u80 80),Z564,Z564⟩,(R (R Z1657 u80 80) u88 88),Z2734,Z5088⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5576 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z7690,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R (R u103 Z2026 103) u104 104),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u38 Z267 38),Z6170,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1330,Z2277,Z3715⟩,⟨⟨Z465,(R Z6570 u104 104),Z465,Z465⟩,(R u93 Z1484 93),(R u113 Z2550 113),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z594,(R (R Z7195 u16 16) u80 80),Z594,Z594⟩,(R u103 Z1797 103),Z2820,(R (R Z5194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5716 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,(R Z7803 u104 104),Z1127,Z1127⟩,(R u109 Z2121 109),Z3424⟩,⟨⟨Z308,Z6278,Z308,Z308⟩,Z1358,(R u109 Z2321 109),Z3795⟩,⟨⟨(R Z510 u106 106),Z6690,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u29 Z1506 29),(R u49 Z2588 49),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1828,Z2877,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,Z6014,Z163,Z163⟩,(R Z1196 u88 88),Z2210,Z3501⟩,⟨⟨(R u103 Z344 103),Z6358,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1402,(R u109 (R u103 Z2423 103) 109),Z4733⟩,⟨⟨Z545,Z6846,Z545,Z545⟩,(R u29 Z1565 29),(R u60 Z2645 60),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z724,(R (R Z7447 u16 16) u80 80),Z724,Z724⟩,Z1853,(R u60 Z3009 60),(R (R Z5352 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z7472 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R (R u38 Z1946 38) u46 46),(R u126 Z3198 126)⟩,⟨⟨(R u65 Z221 65),Z6106,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1286 93),Z2249,Z3644⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z6498,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1442,(R u113 Z2512 113),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z569,(R Z7000 u64 64),Z569,Z569⟩,(R u42 (R u38 Z1729 38) 42),Z2764,Z5104⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5597 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z7741 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u38 Z2041 38),Z3321⟩,⟨⟨Z281,Z6190,Z281,Z281⟩,Z1342,(R (R Z2292 u106 106) u124 124),Z3737⟩,⟨⟨(R u42 Z478 42),Z6594,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u93 Z1489 93),(R u113 Z2554 113),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z601,(R Z7269 u104 104),Z601,Z601⟩,(R u103 Z1809 103),(R Z2835 u127 127),(R (R Z5202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5749 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z7833,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u42 Z2138 42),Z3452⟩,⟨⟨Z328,(R (R Z6306 u16 16) u80 80),Z328,Z328⟩,Z1380,(R (R u109 Z2328 109) u125 125),Z3818⟩,⟨⟨Z515,(R (R Z6716 u16 16) u80 80),Z515,Z515⟩,(R u93 Z1529 93),(R u113 Z2602 113),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7434 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1832,(R u113 Z2921 113),(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6034,(R Z167 u20 20),(R Z167 u20 20)⟩,Z1200,Z2220,Z3546⟩,⟨⟨Z353,Z6378,Z353,Z353⟩,Z1408,(R (R (R Z2458 u16 16) u46 46) u64 64),Z4741⟩,⟨⟨Z550,(R Z6856 u104 104),Z550,Z550⟩,(R u93 Z1582 93),(R Z2675 u124 124),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1860,(R (R Z3047 u124 124) u127 127),(R (R Z5376 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1869 u104 104),(R u60 Z3056 60)⟩,⟨⟨Z180,Z6058,Z180,Z180⟩,(R u24 Z1210 24),Z2236,Z3572⟩,⟨⟨Z360,(R Z6398 u64 64),Z360,Z360⟩,Z1413,(R (R Z2483 u80 80) u104 104),Z4754⟩,⟨⟨Z557,(R (R Z6886 u16 16) u80 80),Z557,Z557⟩,Z1606,(R (R Z2680 u84 84) u124 124),Z5069⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z7477 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u103 Z2019 103),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z244,Z6134,Z244,Z244⟩,(R Z1304 u81 81),(R u42 Z2255 42),Z3672⟩,⟨⟨(R u65 Z441 65),(R Z6538 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1464 u84 84) u124 124),(R u49 Z2525 49),(R (R (R (R Z4798 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z580,(R (R (R Z7074 u16 16) u80 80) u104 104),Z580,Z580⟩,(R (R Z1762 u97 97) u106 106),(R u126 Z2778 126),(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5646 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z7757,Z1095,Z1095⟩,(R u38 Z2046 38),Z3353⟩,⟨⟨Z294,Z6218,Z294,Z294⟩,Z1348,(R (R u45 Z2312 45) u46 46),Z3760⟩,⟨⟨Z497,(R Z6606 u104 104),Z497,Z497⟩,(R u93 Z1496 93),Z2574,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z7300 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1821,(R u24 Z2850 24),Z5231⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5954,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1148,(R (R u42 Z2159 42) u46 46),Z3467⟩,⟨⟨Z334,(R (R Z6326 u16 16) u80 80),Z334,Z334⟩,Z1390,(R u45 Z2383 45),Z3854⟩,⟨⟨Z531,(R (R (R Z6785 u16 16) u80 80) u104 104),Z531,Z531⟩,(R u93 Z1534 93),(R u113 Z2613 113),Z4979⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z7440 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1837,(R Z2942 u125 125),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5442 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u38 Z1925 38),(R u60 Z3067 60)⟩,⟨⟨Z189,Z6074,Z189,Z189⟩,(R u24 Z1217 24),Z2240,Z3614⟩,⟨⟨(R u24 Z369 24),Z6422,(R u24 Z369 24),(R u24 Z369 24)⟩,(R u60 Z1420 60),(R (R Z2487 u80 80) u104 104),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z561,(R (R Z6936 u16 16) u80 80),Z561,Z561⟩,(R Z1654 u88 88),(R u113 Z2719 113),(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R (R Z7486 u16 16) u80 80),Z982,Z982⟩,(R u103 Z2023 103),(R u126 Z3305 126)⟩,⟨⟨(R u38 Z262 38),Z6154,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1322,(R u60 Z2261 60),Z3708⟩,⟨⟨Z455,Z6558,Z455,Z455⟩,(R u29 Z1472 29),(R u49 Z2531 49),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z7191 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1788 u33 33) u39 39),(R u103 Z2816 103),(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5697 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),Z7776,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2055 u39 39),Z3382⟩,⟨⟨(R Z298 u102 102),Z6254,(R Z298 u102 102),(R Z298 u102 102)⟩,Z1355,(R u109 Z2317 109),Z3764⟩,⟨⟨(R Z507 u106 106),(R (R Z6626 u64 64) u104 104),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u29 Z1502 29),(R u49 Z2578 49),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R Z617 u80 80),(R (R Z7409 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1825,Z2867,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z152,Z5990,Z152,Z152⟩,Z1190,Z2198,Z3495⟩,⟨⟨(R u103 Z341 103),(R (R Z6343 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1394,(R u109 Z2412 109),Z3868⟩,⟨⟨Z542,(R Z6840 u104 104),Z542,Z542⟩,(R u29 Z1554 29),(R u113 Z2617 113),Z4991⟩,⟨⟨(R Z720 u80 80),(R (R Z7444 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1847,(R u126 Z2990 126),(R (R Z5341 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5463 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z7469 u16 16) u80 80),Z927,Z927⟩,(R u38 Z1937 38),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z193 u84 84),Z6090,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1254,(R u60 (R u42 Z2245 42) 60),Z3619⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6442,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u60 Z1429 60),(R u113 Z2507 113),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z565,(R (R Z6941 u16 16) u80 80),Z565,Z565⟩,(R (R Z1658 u80 80) u88 88),(R u38 Z2750 38),Z5091⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5580 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z7705 u104 104),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R (R u103 Z2027 103) u104 104),Z3317⟩,⟨⟨Z268,(R (R Z6174 u16 16) u80 80),Z268,Z268⟩,Z1333,Z2286,Z3716⟩,⟨⟨Z471,Z6578,Z471,Z471⟩,(R u93 Z1485 93),(R u113 Z2551 113),Z4827⟩,⟨⟨Z595,(R (R Z7200 u16 16) u80 80),Z595,Z595⟩,(R u103 Z1798 103),(R u103 Z2823 103),(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5742 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R Z7804 u104 104),Z1131,Z1131⟩,(R u109 Z2122 109),Z3433⟩,⟨⟨Z314,Z6282,Z314,Z314⟩,Z1359,(R u109 Z2322 109),Z3799⟩,⟨⟨(R Z511 u106 106),Z6694,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u29 Z1508 29),(R u49 Z2589 49),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1829,(R (R Z2889 u88 88) u104 104),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6018,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1197 u88 88),Z2212,Z3505⟩,⟨⟨(R u103 Z345 103),Z6362,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1403,Z2435,(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z546,(R Z6848 u104 104),Z546,Z546⟩,(R u29 Z1567 29),(R Z2651 u20 20),Z5015⟩,⟨⟨Z741,(R (R Z7448 u16 16) u80 80),Z741,Z741⟩,Z1854,Z3041,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5498 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R (R u38 Z1948 38) u46 46),(R u126 Z3199 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z6110 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1287 93),(R u60 Z2250 60),Z3645⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6506,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1445,(R u113 Z2515 113),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z573,(R Z7009 u104 104),Z573,Z573⟩,Z1754,(R u126 Z2769 126),Z5105⟩⟩,⟨⟨⟨Z87,(R (R Z5607 u63 63) u127 127),Z87,Z87⟩,⟨(R u93 Z1077 93),(R Z7742 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u38 Z2042 38),Z3333⟩,⟨⟨Z284,Z6194,Z284,Z284⟩,Z1343,(R (R Z2294 u106 106) u124 124),Z3739⟩,⟨⟨Z486,(R Z6598 u64 64),Z486,Z486⟩,(R u93 Z1490 93),(R u113 Z2555 113),Z4849⟩,⟨⟨Z605,(R Z7277 u64 64),Z605,Z605⟩,(R Z1815 u97 97),Z2840,(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5778 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1144 u88 88),(R u42 Z2150 42),Z3454⟩,⟨⟨(R u103 Z330 103),(R (R Z6310 u16 16) u80 80),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1381,(R u126 (R u109 Z2358 109) 126),Z3821⟩,⟨⟨Z518,(R (R Z6733 u16 16) u80 80),Z518,Z518⟩,(R u126 (R u93 Z1530 93) 126),(R u113 Z2603 113),(R (R Z4942 u20 20) u84 84)⟩,⟨⟨Z671,(R (R Z7435 u16 16) u80 80),Z671,Z671⟩,Z1833,(R u113 Z2927 113),(R (R Z5314 u20 20) u84 84)⟩⟩,⟨⟨⟨Z172,Z6038,Z172,Z172⟩,(R u24 Z1203 24),Z2223,Z3547⟩,⟨⟨Z354,Z6382,Z354,Z354⟩,Z1409,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z551,(R Z6857 u104 104),Z551,Z551⟩,(R u93 Z1590 93),(R (R Z2676 u84 84) u124 124),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1864,(R (R Z3048 u124 124) u127 127),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21090 ok21090)
