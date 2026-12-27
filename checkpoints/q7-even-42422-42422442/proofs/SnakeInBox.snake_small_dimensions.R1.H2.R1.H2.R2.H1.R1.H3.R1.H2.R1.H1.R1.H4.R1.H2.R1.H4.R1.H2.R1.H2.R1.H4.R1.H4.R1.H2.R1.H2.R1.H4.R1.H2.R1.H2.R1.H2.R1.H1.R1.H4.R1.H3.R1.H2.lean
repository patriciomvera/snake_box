import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s18268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963869282746941492) (lf 57349) (lf 57349)) (node (lf 4362575925) (lf 140750642249784) (lf 4362575925) (lf 4362575925)) (lf 62129856913489) (lf 100066497314846)) (node (node (lf 5704687637) (lf 9298276022413756923988) (lf 5704687637) (lf 5704687637)) (lf 1933532) (lf 66528440393785) (lf 1135023662652096547)) (node (node (lf 8486285992611741450374) (lf 1130531060825522212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1126021967398977690) (lf 3326223) (lf 138546787385374)) (node (node (lf 31339638579237) (lf 90163711868936) (lf 31339638579237) (lf 31339638579237)) (lf 7986798631) (lf 3260743) (lf 9298113870836938735660))) (node (node (node (lf 4630585349) (lf 8855392018564662329398) (lf 4630585349) (lf 4630585349)) (node (lf 175926223011896) (lf 9076870070726705397868) (lf 175926223011896) (lf 175926223011896)) (lf 9224480056519836713138) (lf 92369916264488)) (node (node (lf 14429905047) (lf 10402332680) (lf 14429905047) (lf 14429905047)) (lf 16309215443) (lf 2072827) (lf 954857684640038942)) (node (node (lf 15637749927) (lf 140754334040102) (lf 15637749927) (lf 15637749927)) (lf 1827031) (lf 3359007) (lf 9150404808059149271080)) (node (node (lf 1098977826827436180) (lf 140750776483848) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 108807751488355205487820872) (lf 3375457) (lf 9150395804158429397038))) (node (node (node (lf 4764852231) (lf 1080980466318344256) (lf 4764852231) (lf 4764852231)) (lf 1630279) (lf 139104664461525) (lf 954862082686615587)) (node (node (lf 417827) (lf 138005084798988) (lf 417827) (lf 417827)) (lf 7986667543) (lf 25636487262) (lf 98960878764062)) (node (node (lf 15906218149) (lf 1130538759554515012) (lf 15906218149) (lf 15906218149)) (lf 1925283) (lf 3244331) (lf 7822203208151649861676)) (node (node (lf 135801968320663) (lf 7305658333195195957270) (lf 135801968320663) (lf 135801968320663)) (lf 7449976939) (lf 3285391) (lf 1080959575597318190))) (node (node (node (lf 3020005381) (lf 1080981565829988424) (lf 3020005381) (lf 3020005381)) (lf 57729259986953) (lf 113038991888536552793096246) (lf 116553870278691)) (node (node (lf 8412526040113757855906) (lf 1130511268676403222) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6510256201) (lf 3326211) (lf 117653516124190)) (node (node (lf 16174653609) (lf 1130538761970434152) (lf 16174653609) (lf 16174653609)) (lf 15638241445) (lf 3391803) (lf 954857684640202796)) (node (node (lf 66524816023593) (lf 1071946878650286116) (lf 66524816023593) (lf 66524816023593)) (lf 9298240007368016167084) (lf 3375485) (lf 819754094670823476)))) (node (node (node (node (lf 155659) (lf 1116991671688233012) (lf 155659) (lf 155659)) (node (lf 4094074925) (lf 140753461166136) (lf 4094074925) (lf 4094074925)) (lf 132507192107241) (lf 117658683621406)) (node (node (lf 12147925125) (lf 9150666042126304673878) (lf 12147925125) (lf 12147925125)) (lf 1818822) (lf 8121131113) (lf 1117010363385823267)) (node (node (lf 31338833174565) (lf 1130538757407031332) (lf 31338833174565) (lf 31338833174565)) (lf 761941) (lf 3277077) (lf 774711499716657192)) (node (node (lf 64324987412517) (lf 91263223513096) (lf 64324987412517) (lf 64324987412517)) (lf 15638257863) (lf 3178833) (lf 9298122878036193493036))) (node (node (node (lf 4630683653) (lf 8855401025763917086774) (lf 4630683653) (lf 4630683653)) (lf 581699) (lf 68727597867061) (lf 94562295316515)) (node (node (lf 1269899) (lf 16844980232) (lf 1269899) (lf 1269899)) (lf 7852433429) (lf 1711436585663037500) (lf 1135001672419213342)) (node (node (lf 3154485291) (lf 138004279394360) (lf 3154485291) (lf 3154485291)) (lf 827459) (lf 3522847) (lf 954855485617012776)) (node (node (lf 31339772796967) (lf 1108015258624950280) (lf 31339772796967) (lf 31339772796967)) (lf 108807751488355205487591464) (lf 3539297) (lf 7896026214343152943150))) (node (node (node (lf 11208417415) (lf 1080981565829988416) (lf 11208417415) (lf 11208417415)) (lf 98531217821732469624815622) (lf 9298276040563618513076) (lf 1116991674574110772)) (node (node (lf 1466531) (lf 138005219033102) (lf 1466531) (lf 1466531)) (lf 135804116066455) (lf 141304157634800) (lf 954863182198259742)) (node (node (lf 61026049810447) (lf 1130533262130511942) (lf 61026049810447) (lf 61026049810447)) (lf 7315726437) (lf 3359023) (lf 810742495222071340)) (node (node (lf 1107986125593821334) (lf 747687701855387684) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1126030764565946538) (lf 3457393) (lf 954858784957300782))) (node (node (node (lf 1215988393071165446) (lf 1117024657037197384) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 7047028805) (lf 136905775440055) (lf 131948912115747)) (node (node (lf 30239724216359) (lf 1130537656955863062) (lf 30239724216359) (lf 30239724216359)) (lf 1549304248956272712) (lf 3547567) (lf 138546787188766)) (node (node (lf 1466419) (lf 140754334613612) (lf 1466419) (lf 1466419)) (lf 16443547845) (lf 3375425) (lf 1116987273641459756)) (node (node (lf 417835) (lf 1153049058962374692) (lf 417835) (lf 417835)) (lf 7449960495) (lf 3506557) (lf 963869282075672628)))) (node (node (node (node (lf 1335431) (lf 100062001102902) (lf 1335431) (lf 1335431)) (node (lf 8389107757) (lf 1044942872669454404) (lf 8389107757) (lf 8389107757)) (lf 17248952559) (lf 783718697226534947)) (node (node (lf 1237015) (lf 1135039055815114848) (lf 1237015) (lf 1237015)) (lf 62128917192777) (lf 141303956300021) (lf 138549404860512)) (node (node (lf 57728185999399) (lf 1130511269750145062) (lf 57728185999399) (lf 57728185999399)) (lf 2072797) (lf 3277079) (lf 783718700582027304)) (node (node (lf 64325255864341) (lf 127550328602632) (lf 64325255864341) (lf 64325255864341)) (lf 16040911015) (lf 3211609) (lf 9298276000423524368428))) (node (node (node (lf 13221798021) (lf 116553870278720) (lf 13221798021) (lf 13221798021)) (lf 1630403) (lf 112434528969722038816768052) (lf 1116987273641295907)) (node (node (lf 156136825651212) (lf 138005084798984) (lf 156136825651212) (lf 156136825651212)) (lf 1098999269653364932) (lf 141304224653501) (lf 95662343831582)) (node (node (lf 11745452171) (lf 138005219033144) (lf 11745452171) (lf 11745452171)) (lf 106994141370981130044981282) (lf 3326245) (lf 1134999473396187176)) (node (node (lf 30239992635415) (lf 1108015258624950284) (lf 30239992635415) (lf 30239992635415)) (lf 136905372803301) (lf 3309923) (lf 95662343979054))) (node (node (node (lf 1188989884648439812) (lf 136347495694400) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4899528773) (lf 2023543) (lf 1080963973643788342)) (node (node (lf 55528894341157) (lf 1130512368053829652) (lf 55528894341157) (lf 55528894341157)) (lf 1108003719927611542) (lf 3162371) (lf 4832362526)) (node (node (lf 16040583343) (lf 140754334302278) (lf 16040583343) (lf 16040583343)) (lf 7852630117) (lf 3391797) (lf 810742497369554988)) (node (node (lf 31339772813353) (lf 891802890870915108) (lf 31339772813353) (lf 31339772813353)) (lf 68726792429613) (lf 3309941) (lf 963865984212058158))) (node (node (node (lf 3422724115) (lf 8855401042256591503444) (lf 3422724115) (lf 3422724115)) (lf 5436416009) (lf 1117028513516142774) (lf 138551552344136)) (node (node (lf 100617059377319) (lf 1130494776941264932) (lf 100617059377319) (lf 100617059377319)) (lf 1810643) (lf 3293449) (lf 1117009263874179102)) (node (node (lf 3691405331) (lf 1130538762775740532) (lf 3691405331) (lf 3691405331)) (lf 7449944167) (lf 3522881) (lf 94564443029548)) (node (node (lf 1548459) (lf 1153055656032239652) (lf 1548459) (lf 1548459)) (lf 16175194343) (lf 3408255) (lf 963869282075738164)))) (node (node (node (node (lf 1089541) (lf 1080963973643829302) (lf 1089541) (lf 1089541)) (node (lf 16980091053) (lf 9076861042636729712710) (lf 16980091053) (lf 16980091053)) (lf 17248952553) (lf 92369916002344)) (node (node (lf 47832447049751) (lf 90170355646472) (lf 47832447049751) (lf 47832447049751)) (lf 5839167571) (lf 140754200477940) (lf 92365419511838)) (node (node (lf 57727112224777) (lf 1130533259983028262) (lf 57727112224777) (lf 57727112224777)) (lf 6510338079) (lf 3440925) (lf 810740298346299432)) (node (node (lf 134702322458773) (lf 107757508788232) (lf 134702322458773) (lf 134702322458773)) (lf 9076870068535266164902) (lf 3391835) (lf 7822230230848925761582))) (node (node (node (lf 2617319431) (lf 136347495497792) (lf 2617319431) (lf 2617319431)) (lf 97926681115941660810297348) (lf 139104933028053) (lf 1135002771930857507)) (node (node (lf 1335331) (lf 137999849668620) (lf 1335331) (lf 1335331)) (lf 1098999269653250196) (lf 9445872513899808129212) (lf 1080959575597105182)) (node (node (lf 59926403964941) (lf 138001863278660) (lf 59926403964941) (lf 59926403964941)) (lf 1876131) (lf 3260711) (lf 1116985074618466344)) (node (node (lf 11437512781245968695318) (lf 738671708118220820) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1080992019110461608) (lf 3260777) (lf 1116988373153087534))) (node (node (node (lf 1188989886728839172) (lf 1135043453861691456) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 57729796874311) (lf 7986896983) (lf 116553870213155)) (node (node (lf 88255274414894044026257412) (lf 140754333892628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8120885333) (lf 3260675) (lf 131948912050206)) (node (node (lf 1433769) (lf 17181925456) (lf 1433769) (lf 1433769)) (lf 6778560549) (lf 3211577) (lf 7896026213243641315372)) (node (node (lf 66524279136297) (lf 882795692287361060) (lf 66524279136297) (lf 66524279136297)) (lf 16980517101) (lf 3342711) (lf 1080959575597514798))) (node (node (node (lf 3556941843) (lf 1117009263874277460) (lf 3556941843) (lf 3556941843)) (lf 15906611397) (lf 1112522164304265398) (lf 116554675683395)) (node (node (lf 100617059360903) (lf 891802896575283236) (lf 100617059360903) (lf 100617059360903)) (lf 2056415) (lf 3244301) (lf 1117010363385823262)) (node (node (lf 16308936883) (lf 747680004065902600) (lf 16308936883) (lf 16308936883)) (lf 7986864231) (lf 3293509) (lf 7896161321232462676012)) (node (node (lf 1466539) (lf 140748629082150) (lf 1466539) (lf 1466539)) (lf 1080995317913796782) (lf 3539327) (lf 1135006070465953844))))) (node (node (node (node (node (lf 90117) (lf 8855401024664405458996) (lf 90117) (lf 90117)) (node (lf 4362575917) (lf 140750776483896) (lf 4362575917) (lf 4362575917)) (lf 62129722695761) (lf 4496818206)) (node (node (lf 10182981059645083369476) (lf 1080981565830070358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 15839494340) (lf 8121147497) (lf 1135023665269669972)) (node (node (lf 8486322021408760414342) (lf 1130533259848810532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8389402717) (lf 3178773) (lf 1117024657037197342)) (node (node (lf 31339638579221) (lf 90165322481672) (lf 31339638579221) (lf 31339638579221)) (lf 6912794663) (lf 3293511) (lf 963864884700430380))) (node (node (node (lf 1409392645) (lf 9150539923744552026166) (lf 1409392645) (lf 1409392645)) (node (lf 21475369020) (lf 9076897092324469669996) (lf 21475369020) (lf 21475369020)) (lf 2007157) (lf 1080956280485314600)) (node (node (lf 1237141) (lf 16844783624) (lf 1237141) (lf 1237141)) (lf 1744981) (lf 2056435) (lf 963864884028997662)) (node (node (lf 15637749925) (lf 138001863180344) (lf 15637749925) (lf 15637749925)) (lf 1585320401457348688) (lf 3408159) (lf 92363809095720)) (node (node (lf 9002857884217955877012) (lf 127550328799240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 108807751488355205487820840) (lf 3408225) (lf 9297969756748374245422))) (node (node (node (lf 2617434119) (lf 1117009263874179136) (lf 2617434119) (lf 2617434119)) (lf 12027736550504451858498) (lf 139104664461493) (lf 954862087988478004)) (node (node (lf 1351843) (lf 16844783630) (lf 1351843) (lf 1351843)) (lf 65426780905495) (lf 210014640652382) (lf 954862082686615582)) (node (node (lf 1062952877763674276) (lf 140754334285892) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1990819) (lf 3375405) (lf 7895990184446622285868)) (node (node (lf 855784546461073558) (lf 140747555143702) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315742763) (lf 3342703) (lf 1116988373153153070))) (node (node (node (lf 1206988890263601156) (lf 1117010363385823304) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 5436416069) (lf 136905775538391) (lf 116559171977288)) (node (node (lf 8412490009117514285188) (lf 1130512368188047382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8120967253) (lf 3350935) (lf 6443040798)) (node (node (lf 1974445) (lf 140754334580840) (lf 1974445) (lf 1974445)) (lf 16443613413) (lf 3473723) (lf 963864884029161516)) (node (node (lf 11511308765289750364200) (lf 1098968476817162276) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1957999) (lf 3391869) (lf 9150404814656219037748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070466150452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 499765) (lf 140753863868472) (lf 499765) (lf 499765)) (lf 16175194349) (lf 10939531294)) (node (node (lf 14295408773) (lf 9298239994716249522262) (lf 14295408773) (lf 14295408773)) (lf 1949894) (lf 66528306077753) (lf 1135024762163740707)) (node (node (lf 22542605918217) (lf 140754334023716) (lf 22542605918217) (lf 22542605918217)) (lf 1024093) (lf 3293461) (lf 7822194198753371848744)) (node (node (lf 64324987412501) (lf 891803990382395400) (lf 64324987412501) (lf 64324987412501)) (lf 15638257831) (lf 3211601) (lf 1080958476085887020))) (node (node (node (lf 4630814725) (lf 1080963973644025910) (lf 4630814725) (lf 4630814725)) (lf 614467) (lf 66528305913909) (lf 94562832187427)) (node (node (lf 4093812749) (lf 138004279394312) (lf 4093812749) (lf 4093812749)) (lf 117112149942421) (lf 1711436585662906428) (lf 810743593928343582)) (node (node (lf 3020251147) (lf 138004547862584) (lf 3020251147) (lf 3020251147)) (lf 827427) (lf 3195173) (lf 963862685005971496)) (node (node (lf 31339772698647) (lf 140753863868424) (lf 31339772698647) (lf 31339772698647)) (lf 108807751488355205353373736) (lf 3195235) (lf 819750796135940142))) (node (node (node (lf 13355901063) (lf 1117010363385823296) (lf 13355901063) (lf 13355901063)) (lf 15503909063) (lf 9298276040563618382004) (lf 1135006073083625524)) (node (node (lf 1351717) (lf 1130493676355878932) (lf 1351717) (lf 1351717)) (lf 1108007568553951430) (lf 17249042680) (lf 963870381587218462)) (node (node (lf 61026049777679) (lf 1130534361642156102) (lf 61026049777679) (lf 61026049777679)) (lf 7852597349) (lf 3408175) (lf 810742495758942252)) (node (node (lf 1107989974220062870) (lf 747687703466000420) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1941613) (lf 3482023) (lf 8855392014166615818286))) (node (node (node (lf 1215997189164187654) (lf 1135039055815114824) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 4899512329) (lf 136905775308983) (lf 131952334995528)) (node (node (lf 56628540203047) (lf 1130538756467507222) (lf 56628540203047) (lf 56628540203047)) (lf 778333) (lf 3178761) (lf 963886874261880862)) (node (node (lf 3691421747) (lf 1130537662861443182) (lf 3691421747) (lf 3691421747)) (lf 16443547813) (lf 3408193) (lf 1135001672419377196)) (node (node (lf 172627352502314) (lf 9076861023945032040484) (lf 172627352502314) (lf 172627352502314)) (lf 7449927727) (lf 3539325) (lf 98962489475124)))) (node (node (node (node (lf 1597575) (lf 1135007169977516086) (lf 1597575) (lf 1597575)) (node (lf 1024061) (lf 140750642348100) (lf 1024061) (lf 1024061)) (lf 141303419347177) (lf 783718705078321192)) (node (node (lf 30238650327059) (lf 9298276037806919712880) (lf 30238650327059) (lf 30238650327059)) (lf 1513271053890756680) (lf 136905775554793) (lf 1135043456478969976)) (node (node (lf 57727112241161) (lf 1130512369261789222) (lf 57727112241161) (lf 57727112241161)) (lf 1826911) (lf 3326231) (lf 9297942731852075089960)) (node (node (lf 64324987297813) (lf 134148203675656) (lf 64324987297813) (lf 64324987297813)) (lf 16577781959) (lf 3277145) (lf 6715425586424339398702))) (node (node (node (lf 1105927) (lf 117653516124224) (lf 1105927) (lf 1105927)) (lf 1613893) (lf 136905641320629) (lf 1135001672419213347)) (node (node (lf 1279072875734794252) (lf 138005219033096) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 990909030104334484) (lf 141304224522429) (lf 954858784151683102)) (node (node (lf 15772016811) (lf 17181139000) (lf 15772016811) (lf 15772016811)) (lf 1892581) (lf 3162407) (lf 7896161319033439420456)) (node (node (lf 65424633258023) (lf 90165322481678) (lf 65424633258023) (lf 65424633258023)) (lf 136904835899561) (lf 3342691) (lf 954858784151830574))) (node (node (node (lf 9740205152082650513412) (lf 138546787385408) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 57729259987013) (lf 8121147479) (lf 1135007172595253302)) (node (node (lf 88255274414894044227608610) (lf 1130531059751780372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1108007568553853078) (lf 3195139) (lf 116553870213150)) (node (node (lf 1071961176664260774) (lf 138004279394384) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315693637) (lf 3424565) (lf 9297969755648862617644)) (node (node (lf 66524279136309) (lf 90165322645540) (lf 66524279136309) (lf 66524279136309)) (lf 16175177963) (lf 3342709) (lf 8855401021365870575662))) (node (node (node (lf 3422740499) (lf 9150548947436481200212) (lf 3422740499) (lf 3422740499)) (lf 57729796874249) (lf 1117028513516011702) (lf 963886874261880867)) (node (node (lf 100616656707719) (lf 90170355810340) (lf 100616656707719) (lf 100616656707719)) (lf 2056413) (lf 3326217) (lf 1135023662652096542)) (node (node (lf 7717969971) (lf 140754334679156) (lf 7717969971) (lf 7717969971)) (lf 7986815079) (lf 3547567) (lf 1080958476085690412)) (node (node (lf 2056381) (lf 1044926379994841126) (lf 2056381) (lf 2056381)) (lf 16175194287) (lf 3441023) (lf 98962489540660)))) (node (node (node (node (lf 872488965) (lf 1116992771199664182) (lf 872488965) (lf 872488965)) (node (lf 12819292335) (lf 1108015258624950352) (lf 12819292335) (lf 12819292335)) (lf 7986913395) (lf 92369916067880)) (node (node (lf 10256777044238822162438) (lf 137999715434504) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 14430150867) (lf 136905708437736) (lf 783720896249823262)) (node (node (lf 57728185999369) (lf 1130534359494672422) (lf 57728185999369) (lf 57728185999369)) (lf 778327) (lf 3473693) (lf 819747495990444072)) (node (node (lf 846776247694688404) (lf 1044942872669356040) (lf 846776247694688404) (lf 846776247694688404)) (lf 1908841) (lf 3490139) (lf 7896017207143898185774))) (node (node (node (lf 4764803079) (lf 138546787188800) (lf 4764803079) (lf 4764803079)) (lf 15369674949) (lf 139104933028021) (lf 819754099167117364)) (node (node (lf 303139) (lf 16844783628) (lf 303139) (lf 303139)) (lf 1761367) (lf 9335178535360133824700) (lf 1116988373152940062)) (node (node (lf 59926403915789) (lf 1130531062973005892) (lf 59926403915789) (lf 59926403915789)) (lf 1990887) (lf 3309863) (lf 1134999473396383784)) (node (node (lf 11437512780695877238806) (lf 747678905762365460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1117020816129425576) (lf 3309929) (lf 1135002771931004974))) (node (node (node (lf 1006739467) (lf 963886874261880904) (lf 1006739467) (lf 1006739467)) (lf 44535120453641) (lf 7986896951) (lf 117653516083264)) (node (node (lf 99517413531813) (lf 1130493676490096662) (lf 99517413531813) (lf 99517413531813)) (lf 6510272585) (lf 3285391) (lf 136347495432222)) (node (node (lf 16174669993) (lf 1130533264412213352) (lf 16174669993) (lf 16174669993)) (lf 15906709733) (lf 3277113) (lf 819749696624312364)) (node (node (lf 35737953542185) (lf 891802891542118436) (lf 35737953542185) (lf 35737953542185)) (lf 16175177901) (lf 3449251) (lf 1135002771931267118))) (node (node (node (lf 5704425491) (lf 1135023662652194900) (lf 5704425491) (lf 5704425491)) (lf 15839494340) (lf 2039929) (lf 1080980466318344227)) (node (node (lf 127005875364007) (lf 1130512369127571492) (lf 127005875364007) (lf 127005875364007)) (lf 1826971) (lf 3326221) (lf 1135024762163740702)) (node (node (lf 12282388627) (lf 891795194289242120) (lf 12282388627) (lf 12282388627)) (lf 7449927751) (lf 3342661) (lf 954857685445673004)) (node (node (lf 2056371) (lf 1153049059096592422) (lf 2056371) (lf 2056371)) (lf 1974385) (lf 116559171977283) (lf 8855392017465150701620))))) (node (node (node (node (node (lf 155653) (lf 9298122882434240004148) (lf 155653) (lf 155653)) (node (lf 532541) (lf 17180524600) (lf 532541) (lf 532541)) (lf 1657386792662171752) (lf 13086818334)) (node (node (lf 12147925139) (lf 1117010363385905238) (lf 12147925139) (lf 12147925139)) (lf 16040845511) (lf 66528440295481) (lf 117654187327555)) (node (node (lf 8486322024707295297670) (lf 1130534359360454692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 794717) (lf 3195157) (lf 1135039055815114782)) (node (node (lf 64325255864371) (lf 1044925280483049480) (lf 64325255864371) (lf 64325255864371)) (lf 16040927463) (lf 3342663) (lf 8855401020266358947884))) (node (node (node (lf 4630618117) (lf 9298113876334496874550) (lf 4630618117) (lf 4630618117)) (node (lf 21475369016) (lf 1153056760375722092) (lf 21475369016) (lf 21475369016)) (lf 68727329415221) (lf 1116985077504344104)) (node (node (lf 1228948) (lf 138001863180296) (lf 1228948) (lf 1228948)) (lf 7852433477) (lf 2056427) (lf 94564442800158)) (node (node (lf 127554691580068) (lf 138001997414456) (lf 127554691580068) (lf 127554691580068)) (lf 843877) (lf 3440927) (lf 963862685005905960)) (node (node (lf 1098981675319459988) (lf 17180524552) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 108807456308923179341512744) (lf 3490145) (lf 819750793988456494))) (node (node (node (lf 4764917767) (lf 1135023662652096576) (lf 4764917767) (lf 4764917767)) (lf 12027664485213765386246) (lf 139104664330421) (lf 98962489376803)) (node (node (lf 1368227) (lf 138001997414414) (lf 1368227) (lf 1368227)) (lf 135804116164807) (lf 141304224751857) (lf 98962489376798)) (node (node (lf 1433647) (lf 138001997496390) (lf 1433647) (lf 1433647)) (lf 8929278100447367282850) (lf 3391789) (lf 783720899605282860)) (node (node (lf 1107989974220161190) (lf 140747555340310) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040960235) (lf 3375473) (lf 1135002771931070510))) (node (node (node (lf 25840603750411) (lf 1135024762163740744) (lf 25840603750411) (lf 25840603750411)) (lf 57729796874309) (lf 136905775538359) (lf 117653516124195)) (node (node (lf 8412526040113556504708) (lf 1130531059885998102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8120967241) (lf 3482023) (lf 131948912115742)) (node (node (lf 1974441) (lf 1130534364192292972) (lf 1974441) (lf 1974441)) (lf 15906676933) (lf 3522875) (lf 94564442964012)) (node (node (lf 11511308769138242404392) (lf 1107975676206120996) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 7584211051) (lf 3416479) (lf 98960878862388)))) (node (node (node (node (lf 1106053) (lf 100060390490166) (lf 1106053) (lf 1106053)) (node (lf 8389107765) (lf 891820483728162884) (lf 8389107765) (lf 8389107765)) (lf 141303419363561) (lf 6442999838)) (node (node (lf 14295670933) (lf 9298276023513268551766) (lf 14295670933) (lf 14295670933)) (lf 1949918) (lf 8121131065) (lf 1135024764781297750)) (node (node (lf 57727112241189) (lf 91269867438118) (lf 57727112241189) (lf 57727112241189)) (lf 1810645) (lf 3162391) (lf 774711501327269928)) (node (node (lf 31339638464533) (lf 1044926379994693640) (lf 31339638464533) (lf 31339638464533)) (lf 16577847527) (lf 3244369) (lf 1116987273641721900))) (node (node (node (lf 11074183301) (lf 1116992771199860790) (lf 11074183301) (lf 11074183301)) (lf 680003) (lf 68727329300533) (lf 107213927022636)) (node (node (lf 156134677839884) (lf 138004547862536) (lf 156134677839884) (lf 156134677839884)) (lf 121510330671253) (lf 1711436585126035516) (lf 819750793317302302)) (node (node (lf 7181017131) (lf 138004682096696) (lf 7181017131) (lf 7181017131)) (lf 942183) (lf 3260709) (lf 92365419773992)) (node (node (lf 65424767508519) (lf 140748628738060) (lf 65424767508519) (lf 65424767508519)) (lf 136905372803303) (lf 3228003) (lf 9150404811357684154414))) (node (node (node (lf 13356032135) (lf 1135024762163740736) (lf 13356032135) (lf 13356032135)) (lf 14430036103) (lf 9298262528114529304756) (lf 100066497462326)) (node (node (lf 29140078370853) (lf 1130494775867523092) (lf 29140078370853) (lf 29140078370853)) (lf 999917328870719638) (lf 17249042672) (lf 100062001020958)) (node (node (lf 1360147563759878182) (lf 1130537660177088582) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 7047258181) (lf 3457327) (lf 7822230229749414133804)) (node (node (lf 9076653868811560468630) (lf 8560036937906308562980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68726792478765) (lf 3195253) (lf 9150539919346505515054))) (node (node (node (lf 1204243) (lf 1135043453861691464) (lf 1204243) (lf 1204243)) (lf 57729259970569) (lf 135805189939383) (lf 138546787188771)) (node (node (lf 88859811084653856798556166) (lf 140754333909014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1558297154291384394) (lf 3211529) (lf 116554675683358)) (node (node (lf 3557187603) (lf 1130538762373087342) (lf 3557187603) (lf 3557187603)) (lf 15369543845) (lf 3473729) (lf 954857684640268332)) (node (node (lf 1564861) (lf 1153051257985663012) (lf 1564861) (lf 1564861)) (lf 13503521126143666995246) (lf 3359103) (lf 1135006070465888308)))) (node (node (node (node (lf 1335443) (lf 963870381587365942) (lf 1335443) (lf 1335443)) (node (lf 12685058221) (lf 9076861041537218084932) (lf 12685058221) (lf 12685058221)) (lf 16175177961) (lf 810740302842593320)) (node (node (lf 47830836371475) (lf 16844439560) (lf 47830836371475) (lf 47830836371475)) (lf 184725470322760) (lf 141303956300009) (lf 783718697226534942)) (node (node (lf 31338833158153) (lf 137999850012710) (lf 31338833158153) (lf 31338833158153)) (lf 6510338135) (lf 3375389) (lf 6715425583125804515368)) (node (node (lf 93089501971846011145191444) (lf 17180327944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16577781927) (lf 3293529) (lf 810743594733699118))) (node (node (node (lf 1006706695) (lf 6443040832) (lf 1006706695) (lf 1006706695)) (lf 11953868501719538221060) (lf 139104664576181) (lf 810743593928343587)) (node (node (lf 157236471259158) (lf 17181925384) (lf 157236471259158) (lf 157236471259158)) (lf 1098999269653364884) (lf 9445872513900345131228) (lf 963865983540641822)) (node (node (lf 1417261) (lf 17181925432) (lf 1417261) (lf 1417261)) (lf 1925349) (lf 3211559) (lf 954855486422417448)) (node (node (lf 65424633258007) (lf 17180327950) (lf 65424633258007) (lf 65424633258007)) (lf 1117024664621465828) (lf 3178857) (lf 963865983540789294))) (node (node (node (lf 9740205152082650513412) (lf 1117024657037197376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 40136939708425) (lf 8121147447) (lf 4832362531)) (node (node (lf 88255274378863047984037892) (lf 1130537656821645332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9076798001593970114710) (lf 3219847) (lf 117653516058654)) (node (node (lf 11745468585) (lf 138004547862608) (lf 11745468585) (lf 11745468585)) (lf 7852564549) (lf 3424567) (lf 819749695013699628)) (node (node (lf 35737953558569) (lf 1044925280483213348) (lf 35737953558569) (lf 35737953558569)) (lf 16980484331) (lf 3252619) (lf 9150548926545760272430))) (node (node (node (lf 7748434236364146507923) (lf 9298122900026426048596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7047028745) (lf 9150697582724241866934) (lf 963886879429279828)) (node (node (lf 127005875314855) (lf 137999715598372) (lf 127005875314855) (lf 127005875314855)) (lf 1810587) (lf 3178765) (lf 117654187327518)) (node (node (lf 92487031301390908245950482) (lf 140754334695542) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047274567) (lf 3178821) (lf 1116987273641525292)) (node (node (lf 1564851) (lf 1098969576328593446) (lf 1564851) (lf 1564851)) (lf 16040943791) (lf 3473791) (lf 1080962874132201524)))) (node (node (node (node (lf 1409359877) (lf 1135007169977581622) (lf 1409359877) (lf 1409359877)) (node (lf 175926223011896) (lf 140753863868496) (lf 175926223011896) (lf 175926223011896)) (lf 16577896691) (lf 963862690173468712)) (node (node (lf 12282159251) (lf 91269867290632) (lf 12282159251) (lf 12282159251)) (lf 16309199059) (lf 140754200477928) (lf 94562295316510)) (node (node (lf 10920940888539839889416) (lf 1130537658029604902) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6376054815) (lf 3490077) (lf 7896026211044618059816)) (node (node (lf 1098981675319574692) (lf 140750642249736) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 66528037642281) (lf 3539291) (lf 810743596881182766))) (node (node (node (lf 1543626759) (lf 963886874261880896) (lf 1543626759) (lf 1543626759)) (lf 14295801989) (lf 136905641205941) (lf 98960878764067)) (node (node (lf 319523) (lf 138004279394316) (lf 319523) (lf 319523)) (lf 7986667591) (lf 25636552814) (lf 1135002771930857502)) (node (node (lf 11068316684945203691532) (lf 1130533261996294212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1892515) (lf 3326247) (lf 6641611587432091074604)) (node (node (lf 135801968418983) (lf 9076861015148939018260) (lf 135801968418983) (lf 135801968418983)) (lf 1117024664621465768) (lf 3342697) (lf 954858784151896110))) (node (node (node (lf 11409768587) (lf 1080980466318344264) (lf 11409768587) (lf 11409768587)) (lf 7047028807) (lf 7986798679) (lf 6442975267)) (node (node (lf 125906229469349) (lf 1130494776001740822) (lf 125906229469349) (lf 125906229469349)) (lf 8120967255) (lf 3293443) (lf 138546787123230)) (node (node (lf 1974447) (lf 1130534363923857512) (lf 1974447) (lf 1974447)) (lf 16443580645) (lf 3309881) (lf 9297978762848117375020)) (node (node (lf 66524816023605) (lf 1044925280483409956) (lf 66524816023605) (lf 66524816023605)) (lf 16980484325) (lf 3187075) (lf 9298276001523035996206))) (node (node (node (lf 3556941829) (lf 9150666041026793046100) (lf 3556941829) (lf 3556941829)) (lf 1802436) (lf 66528440393833) (lf 1117009263874179107)) (node (node (lf 127005875298439) (lf 90170356006948) (lf 127005875298439) (lf 127005875298439)) (lf 2056403) (lf 3162383) (lf 131948912312350)) (node (node (lf 16308953267) (lf 140747554865160) (lf 16308953267) (lf 16308953267)) (lf 7449927719) (lf 3162439) (lf 8855392013067104190508)) (node (node (lf 2056347) (lf 9076861025044543668262) (lf 2056347) (lf 2056347)) (lf 62129856946281) (lf 92369915805726) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 155655) (lf 1080962874132398132) (lf 155655) (lf 155655)) (node (lf 8389140541) (lf 1108015258624950328) (lf 8389140541) (lf 8389140541)) (lf 1657386792662171728) (lf 116559171977246)) (node (node (lf 14295408787) (lf 1135024762163822678) (lf 14295408787) (lf 14295408787)) (lf 15973728454) (lf 8121147449) (lf 1080981565829988387)) (node (node (lf 1384489) (lf 1130537657895387172) (lf 1384489) (lf 1384489)) (lf 8389369941) (lf 3227925) (lf 1135043453861691422)) (node (node (lf 29140480991253) (lf 140748494503944) (lf 29140480991253) (lf 29140480991253)) (lf 16577798375) (lf 3195211) (lf 9150548925446248644652))) (node (node (node (lf 2483200005) (lf 963870382258569270) (lf 2483200005) (lf 2483200005)) (lf 565315) (lf 68727597867093) (lf 1134999476013858856)) (node (node (lf 1269907) (lf 138001997414408) (lf 1269907) (lf 1269907)) (lf 5704818709) (lf 2072701) (lf 1080958476085461022)) (node (node (lf 1400875) (lf 16844980280) (lf 1400875) (lf 1400875)) (lf 942181) (lf 3490079) (lf 92365419708456)) (node (node (lf 1499191) (lf 140753058463752) (lf 1499191) (lf 1499191)) (lf 108807751456828358694338600) (lf 3514795) (lf 7822239238048180518958))) (node (node (node (lf 4765048839) (lf 117654187327552) (lf 4765048839) (lf 4765048839)) (lf 12027736542807803314182) (lf 9298276040563618513108) (lf 98966986031156)) (node (node (lf 1400995) (lf 138004279394318) (lf 1400995) (lf 1400995)) (lf 135804653068487) (lf 141304157634800) (lf 1080962874132037662)) (node (node (lf 25841409253391) (lf 1130531063107223622) (lf 25841409253391) (lf 25841409253391)) (lf 1876069) (lf 3457325) (lf 9297942734051098345516)) (node (node (lf 1107989974220161174) (lf 9076861016248450646038) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040943787) (lf 3408241) (lf 7896161322331974303790))) (node (node (node (lf 25840603750407) (lf 138546787385416) (lf 25840603750407) (lf 25840603750407)) (lf 44535120437257) (lf 136905775440087) (lf 13087014984)) (node (node (lf 1368103) (lf 1130533258909286422) (lf 1368103) (lf 1368103)) (lf 1549304248285167688) (lf 3514795) (lf 136347495497758)) (node (node (lf 131953073684648) (lf 1130537662727225452) (lf 131953073684648) (lf 131953073684648)) (lf 15906676901) (lf 3350935) (lf 1080958476085624876)) (node (node (lf 11511308769138242388008) (lf 140748494864420) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 7584210991) (lf 3473789) (lf 954862082686713908)))) (node (node (node (node (lf 1335429) (lf 954863182198341686) (lf 1335429) (lf 1335429)) (node (lf 499757) (lf 8560181070686570725444) (lf 499757) (lf 499757)) (lf 16175194345) (lf 774711505823563816)) (node (node (lf 954862087049461892) (lf 1117024657037197408) (lf 954862087049461892) (lf 954862087049461892)) (lf 15973728454) (lf 8121032761) (lf 131948912312355)) (node (node (lf 31338833174537) (lf 137999849816102) (lf 31338833174537) (lf 31338833174537)) (lf 16980353237) (lf 3211543) (lf 9297933724652820332584)) (node (node (lf 64325255864357) (lf 140748628738056) (lf 64325255864357) (lf 64325255864357)) (lf 16040911047) (lf 3178841) (lf 1135001672419639340))) (node (node (node (lf 13221666949) (lf 1135007169977778230) (lf 13221666949) (lf 13221666949)) (lf 1614019) (lf 68727329169461) (lf 94564442800163)) (node (node (lf 156136825651220) (lf 138004682096648) (lf 156136825651220) (lf 156136825651220)) (lf 134704470204565) (lf 141304224719085) (lf 95661806960670)) (node (node (lf 90068884478223274941366282) (lf 138005084799032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 843811) (lf 3309861) (lf 1116985074618269736)) (node (node (lf 65424767508503) (lf 17180327948) (lf 65424767508503) (lf 65424767508503)) (lf 136904835915945) (lf 3260771) (lf 9297978763947629002798))) (node (node (node (lf 1188972292462395396) (lf 131948912312384) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1035945575395639430) (lf 9298276040562678857908) (lf 954863187500105782)) (node (node (lf 29140078338053) (lf 137998641856532) (lf 29140078338053) (lf 29140078338053)) (lf 1108007568553951382) (lf 17249009904) (lf 1116992771199516702)) (node (node (lf 16040452263) (lf 1130538759688732742) (lf 16040452263) (lf 16040452263)) (lf 7047258149) (lf 3277107) (lf 7896017206044386557996)) (node (node (lf 35737953558581) (lf 1153012775078117412) (lf 35737953558581) (lf 35737953558581)) (lf 68727060930605) (lf 3277173) (lf 9298113871936450363438))) (node (node (node (lf 1543675923) (lf 963886874932985940) (lf 1543675923) (lf 1543675923)) (lf 7047094345) (lf 1117028513516142806) (lf 138549404860488)) (node (node (lf 88859811120682653817520134) (lf 747687708499165220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1827037) (lf 3260681) (lf 1080980466318344222)) (node (node (lf 7717953587) (lf 140754334629998) (lf 7717953587) (lf 7717953587)) (lf 1892455) (lf 3506497) (lf 963864884029227052)) (node (node (lf 1548467) (lf 1153052357497307172) (lf 1548467) (lf 1548467)) (lf 16175194347) (lf 3383707) (lf 954862082686779444)))) (node (node (node (node (lf 7158066364012550996100) (lf 100062001168438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980091061) (lf 140750776565830) (lf 16980091061) (lf 16980091061)) (lf 17248952557) (lf 819747502097350696)) (node (node (lf 30238650327047) (lf 137998775795720) (lf 30238650327047) (lf 30238650327047)) (lf 184725470445649) (lf 141303956283625) (lf 963862685005709342)) (node (node (lf 57728185999397) (lf 1130531060959739942) (lf 57728185999397) (lf 57728185999397)) (lf 794719) (lf 3391773) (lf 810740296735686696)) (node (node (lf 93091568025198314593337364) (lf 891820483057057800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15503777959) (lf 3342681) (lf 810743595270570030))) (node (node (node (lf 1543577607) (lf 131948912115776) (lf 1543577607) (lf 1543577607)) (lf 11953940559313576148996) (lf 139104933028069) (lf 963865983540641827)) (node (node (lf 157236471259150) (lf 137998641561612) (lf 157236471259150) (lf 157236471259150)) (lf 1098995421161226388) (lf 9445872513900345000124) (lf 95663954444318)) (node (node (lf 24741897609229) (lf 1130512371275055172) (lf 24741897609229) (lf 24741897609229)) (lf 1990885) (lf 3227943) (lf 1080956277062631464)) (node (node (lf 65424633159703) (lf 1108015258624950286) (lf 65424633159703) (lf 65424633159703)) (lf 9150666052579048063144) (lf 3211625) (lf 95663954591790))) (node (node (node (lf 1188989886728839174) (lf 1135039055815114816) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 5436416071) (lf 66528440148023) (lf 13086818368)) (node (node (lf 88255274414891845003001860) (lf 1130538756333289492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510272597) (lf 3227907) (lf 6442975262)) (node (node (lf 1433773) (lf 138005084799056) (lf 1433773) (lf 1433773)) (lf 7852564517) (lf 3178809) (lf 7822239236948668891180)) (node (node (lf 66524816023607) (lf 140748494667812) (lf 66524816023607) (lf 66524816023607)) (lf 16175177957) (lf 3277175) (lf 9298122879135705120814))) (node (node (node (lf 1220629) (lf 1080980466318442580) (lf 1220629) (lf 1220629)) (lf 1486246156182241290) (lf 1117028512710705334) (lf 116559172075604)) (node (node (lf 127004935774343) (lf 1130511269615927332) (lf 127004935774343) (lf 127004935774343)) (lf 1827027) (lf 3195149) (lf 1080981565829988382)) (node (node (lf 12282405043) (lf 81367618715656) (lf 12282405043) (lf 12282405043)) (lf 7047274535) (lf 3195205) (lf 1135001672419442732)) (node (node (lf 2056383) (lf 140748628885542) (lf 2056383) (lf 2056383)) (lf 16040911023) (lf 3506559) (lf 1116991671688036404)))) (node (node (node (node (lf 2483101701) (lf 954863183003811894) (lf 2483101701) (lf 2483101701)) (node (lf 175926223011896) (lf 9076861061328427384936) (lf 175926223011896) (lf 175926223011896)) (lf 16577880275) (lf 92365419511843)) (node (node (lf 12282159239) (lf 137999849668616) (lf 12282159239) (lf 12282159239)) (lf 14295916691) (lf 140754200461544) (lf 94562832187422)) (node (node (lf 11342766245) (lf 1130538757541249062) (lf 11342766245) (lf 11342766245)) (lf 778271) (lf 3522845) (lf 819747497601056808)) (node (node (lf 1098981675319574676) (lf 108857020432392) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 62129453998121) (lf 3318163) (lf 8855247898978539700270))) (node (node (node (lf 2617368583) (lf 116554675683392) (lf 2617368583) (lf 2617368583)) (lf 1026937276495052932) (lf 136905641074869) (lf 98966985834548)) (node (node (lf 352291) (lf 138004547862540) (lf 352291) (lf 352291)) (lf 5839052823) (lf 25636552798) (lf 98960341893150)) (node (node (lf 11068532865973856059428) (lf 1130537660042870852) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1990891) (lf 3408169) (lf 783720897994670124)) (node (node (lf 135802505322663) (lf 738672807629848598) (lf 135802505322663) (lf 135802505322663)) (lf 1117024664621449384) (lf 3211631) (lf 963865983540854830))) (node (node (node (lf 3020005387) (lf 1135023662652096584) (lf 3020005387) (lf 3020005387)) (lf 4899528713) (lf 7986667575) (lf 6442999872)) (node (node (lf 125906229502117) (lf 137998776074262) (lf 125906229502117) (lf 125906229502117)) (lf 8120885321) (lf 3318163) (lf 116553870278686)) (node (node (lf 1417385) (lf 1130537662458789992) (lf 1417385) (lf 1417385)) (lf 15638241477) (lf 3359035) (lf 94562832351276)) (node (node (lf 66524279119913) (lf 1062939679261327396) (lf 66524279119913) (lf 66524279119913)) (lf 16980484269) (lf 3219847) (lf 819754093060210740))) (node (node (node (lf 5704425477) (lf 9298239993616737894484) (lf 5704425477) (lf 5704425477)) (lf 1933508) (lf 8121147509) (lf 1117009266760155220)) (node (node (lf 6715398561535624495238) (lf 137999715794980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1728667) (lf 3244303) (lf 136347495694366)) (node (node (lf 1482805) (lf 747687700647411720) (lf 1482805) (lf 1482805)) (lf 7986798663) (lf 3227975) (lf 9150539918246993887276)) (node (node (lf 9224227824150015983770) (lf 1153051258119880742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 62129856946257) (lf 95660598911006) (lf 9298113875234985246772))))))
set_option maxRecDepth 524288 in
private def p18268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc5798b2896630e2428883b89657091c1c48107165e27640108b19139600e428883b706ba2cac4f14b2f87120d7c1dd4b19936600d458c835f06ba27644f18b2d80422cae5798aa900a12c6658c89e68aff272c08789d2800700ec1148107021e272c0628002848f091c4e944ff807608a415f84ff0491144620c89e689ff15f42c085dd0b8213ac2888051000a026a123c9db007608a4083810f139603141c5800382022c2c0a289e113660dec123857d0afe17742ea84eb09fe01ac00180509653278c593c49713cd2a6e1518a9a964b02f401c8abb87022aea02cc05700020162588c227004208e253bc41313cd040e23a81c1137d01b64ee8b110206272c4e98039071208c402b84f10b3e14ec0368a77035606b44df89e516470b241274a77817a03bc537c381161a2792036ca6f0072015c278859f0a762c8c03689bf103606b453b89e480db00e402b84ed0bbe15dc278859f0a762c8c27585dd0a1a157427985670b2e06ac0364a6f8072015c278859f0a762c8c1c48a6e964700e423d8487091a279c4f289e306ba2c7c0d58a7516430b244df4b1f817a0e24077837d13c210341da41038206274a54dc2a50552276454d89b89637145c29141039636040a58ec231049d2c6e1c48b1b14df2c7453789be95532aa42bb4b1d834e00dc02b84ed09e613c427585df0ace167c2ee85770b2e1574286806d83c605fc0364b0180422bca036c03700da27641138b0080db02441c48231049e0aec05282e7013600bc151806d011d2c6e23d848d13ce278c1ae8b1896232c444ee4b198716048420c83b6962f02f41c180ee82070e2c0628102955b02f40d58aad00ad2c5611480bd070603bc12481a7057611d255ec9db0076279455e8b0e9627160c58180ec9623276c58889cb0076015c27985670b0a2ada588c9db0076015c27985670b0a2c3c4f2838b018a09144df81c102052c3e114837f057a0922586c49513cd091611482bf04892c2e0a78a7c961300bc0524b0782fe078a582c11b13a52ba6574853c9607167c29d42378bbe15dc11b433f867e0fe2580c021046d2bfe1a483a695fb2bdc1d34afb874e2be655a8af7952216d257ac01d014626e2579c22706aa0a9411c42d384520912168c2d105ee0b4a578c29b059d2bbe20e8369068928f61178a3c95db00dc04d800500a92bae010805495b306dc56c4ae98ace16f41d14ae786fe0b0c1244ae595aa00ec571c5bb00aa072e2cf84f0839307240fa81ca951702ec5454ad9817a2b62570c0bd035a04440778aa7075114de29b8adf8baa13fa56ec0bd021e03b456dcaab00a92b661bb804301dd2b5e05e806f035603bc04d8539034b170428841a1834a07bc0d04a61862e1fb625f8753946202d23a4c04d14c1113e22587ed04221d22225c2070402080c3a94337889e0cdc22545cb8bce151e2e5854695ab0dd41d34ad38922279a568c36d01c92b3e20e836908912b3610d81c295970ccc19a83f89593159c2de447786ca101a239c473067611da563c0c5072a04122b2c5f903d615cc2b24ac5837217ce2f985558bb61552561c47108de07041664ac18bbe173255fcab5157b2a7c02b4aa380762a8a55dc1ad01dd2ae60088344956f0e0c55ac229048d05460a883f8956708a402382488a5b14b42e7c5c10b9d2ac60bb81fe955f03141c88344955b03bc555ca3b09d514ae2958aa98bbe13b2553ca3b0b692a965488588954708a41238aa180a62a7e2be85dd09d52a761398259114d2356497818d11a9107e1a284a3083e0c0254dc02f047d2a660f585690bde157a54bc20504412a561138236952708a41214a918bba15f217ac2f504f92a3e0d6871a81ab02ec06a4a8d844e0d341328236951706341a7802701ad2a261a68269074d14ce0f185330bba155a543c445096d2a161918a83844616942d3856e9503128418784390975135615480ae89730c4425c44d3801613542694a7f86461304285ca2f0b41137e26f850a94fb03141c58121020129ee2308327074d29e6186828094ef0b2453ac2310712093a539c207044529c6298855889b7136c2c982e694df08c4050824e8ab717042ad4a6d845e08fa282c30d0601001e00380010a0915e62cf85788a0b020c28282e68a63177c29544e389c614c2081c12102050176054805c94d717042c94a69872a040a533c0870116005a52fca5f0645296e0628397020913e62ea84f88a131704284450594b61412532c4a10971298e2ef857694c30e5c08145458bca151252fc5e30b4529762bc859f0a5d0a0e188828294b7177c2c84a598aa6176c28c45c9885208342554407878a0f821dfc5c9080d0ef61de8333077d295e27385e88bdb0e3423845c98bda17bc2e244e589ca1722523c20f148d295651785e0949f082c52741cd839a07e40a94a53818e03240ff4a51894208641ef84ba949f0c2c21484aa949b15ac28bc5e50a2d292e520821e8aa317942a84a4980ee108c15a4a47861629161e784ac94870c2c0574a418bc615aa51fc30b095528f61b4823e947717742994a399456089251bc5f90ae3087c274c4e90ae115362e5854c8a9317bc2a44a3585360ad22f1c5e50bc528ce2b485218bde1482518c5f70a4f169c2934a2f8bde17b2516c223145717b42f785688a3b15bc05884e789ce1472514c305040a02ba513c3190169) (ReplayFast.packedGroup 6 0x17040ba458d8b82175a097c5d5025d161e2ea858c84ef177c13b44f78bbe13da268c5dd09a10cc62d983308ac716c419845618b5e0cc22a7c5ad06610bb62ce82ec8a83166c17644e18b320bb213bc58704ed07ae2b181ea89b315840f541758a9e05d2097c541025d002e26c800a89af135c00544d189a2002a26ec4dd0015015e270800a8083010402b457f808e2c5a2bec0c315a115760238ab68973128425c4513822e2a2a03ac0a700e9108625184208203031408040e581860392070c0c301c1038e06180e281ff031407f43c9894a0f2225bc4a1096d12d625084b48977128425d4511842628fa082c049020913fe1c9851088eb013452d42c586222942121c37504522bf412140ef86ee02f416280ee87430ff41d0446186e60b1456c444782222a8220ecaa707490f1e2308b330a250b1e08884850b060b1655383a6820b03140e08a688007000c4c18b05020906f60a2806a820b260c00182751306041401a89b2820b13fc05189d30afa000c247841d13060e6c4df855d13ca041402689cb024a15fc397846b0e35041620e800313a6123c2be8983137e15744f2859707260b1416384ff046223fc47e85bd088e0c941b88377075627844e583fb029e041423583f9078e06f418089e709661322223c00308ea111c4ec45bd930616ec278c59f09e201622cbc9d300060e6c06289cb024a15fc312846b0c2d13fe4e9857d1306000c247841d057626e44ee84f30ace165c2de84ff13c6029416489e506e62bfc1d489df07f6279c25784cc93b7293410e45d984522afa20ec5d90146107223ac02115c62a2220ec98308ea272c01c800306ee15f44e9848f13722774278859f0a76160c4f28393083917664c189d3000626fc01b847513960ddc556455d8582176223ac57d049f01341188397049d1076278859f0aba13cc2b385bd00060e9c57f83470696277c4f1841d13ce12442578475155211222f7c33f08dd111e00183a715fe0d1c1a589df13c610741578aef07aa2b4c223457d9306276c01d857d137e2a6c2f7457d93b60afc2be45d9890a06bc53f83730bb108e6113823895af02f40774aa1817a0ddc550457d80060dd41148983007609242be85dd09d60162564c0bd00ae052c5894aa9834e2c1a54dc4f30ace16140018a7b86ea2ad22ecc5bd0bb229ea53fc56709e6144c5764a6f8696122456a49dd803a01522f7caf500a916fe1ba8af88b5713cc56483a48b272b24279455f95520152288c23100962c8a240c3c107da0cc42df85df0b5508fe18682b48013002403540038b26272c4e9855f0462000c4ee89830072043c288800d009626fc0d5848113ca0e04160826b05e22b5c4ec89e313720d7c157823e8903277458684808a23260c2c989cb13a627742af83890462000c47f88fd049e0aec2bf83210a22278c17889e505920b1413589d906be0294017823f055a0c02288c9dd164e12064c189dd0abe000c13589d90a2206fa178c10f00720e0424082f08b27157c4ee804d1616164a2e6c31714fd164e2af89dd071208c4026824f0b230c84146457783221204299455f93b6000c12f89828a67043c0d685330b05143603584fd8bba13f2002c5ef0abe07aa001c9dd0006001402689cb1306012c4df803313a615dc537850c8b1f0ecc1a245779396274c08789bf035614341be89e1081e06fc4ec802100aa13b427885df0b3e15dc29d8af313c6279c1ae8b1e837f0e240df450d821e2ab2002c003000a277227fc2a905cd068e10a81a287771074237437f89e6159c2c282d2800b260c4ed8033000a01244e580a313a6043c4dc801d00d900164c189d313b62c0c4df803300262c544e5838b09fe0eec23d800513c6124c4f281af06fd001615f822915360b9c2c885930b1e177c2e085dd0b9a1604277850d049201640288325065a001421881d1013513fe1af835d13b213fc4f14b15821e0e0c5564b03937e274c1148033020e0afc09089cb07062c0c3a4c1ab162d000e00189828a7b03143a442f18b06106c2308b330a790ae623581c8856f0adc17882b894ef011c53b4b03848e092255fc2bf04912af62ee850c95770b04230432b86560c94550c1ab01dd29de58782470b0702f455d457f835a06ac59089e4876f01bc04d4237844e08dc2764329845206dc5738b17048f2c0c2c141ff806e01520dfc35f0769040e190830080db2a8455b405786f62ad2001c9dd00da040c02b89d3021e272c1c58b310006276a081c057163215fa02bc32b064a040c4f28057037e277c53b838b068e04841dc4103961a040a0dfc10306a22ca2081c32b064a06fc4f2810300af272c01c805709e2167c29d8328837f0c941238103139600e453a89d305922ab44df4103848e0e240818347024210541db41bd837a06fc0ff424793b600ec1928abe82070cac19289df06a627640818b2f048e279455e80390242272a55ec05709e2167c29d812113960ca607781ad13a5091e1c4822f049e2cbc16489bf006e04844e58aad13a5040e4ed8103070e2af2081c03b13be0d444f1805909e6159c2c28b0f13ca1074194832509e613c42b3859f0b0a14ec1248b1505760afc08189ca80db2774123806c89ff00dc596437f86fe13fa599c5670bb12cae2ef85ab0661091e1238b2b1663041c4d98035166627641af8b309667008402884ed0bbe)) (q (ReplayFast.packedGroup 6 0x4a4074814c93830f9c4dec31f09810efe1b380e2867f01dc1df433b86760cfa4dbc0050a8604fa070c36701c126c61f384bc837f0c5c0df49a9887612da4c5c0e708a207224bdc0f91599143618d850c92f3083421784aa91f3076c10f45f387ce13022a0c5410bd1175e52584aa8b93114404881c88b270c7c0df455f843e155652084ac8a4b17cc25f4513811a0ad214fc5550a4901d614f80748a1b114c25f44f784260c2c1e584ac877f108c0cf432f87ce0efc260432b8a9a0532192c4bf146202da156c5f10bc61722153c307084e12aa133ca55095508a62a085f683cf117c25f41bf88aa12fa0dec09108a2071a0d4c1a9037a011c0228978837b06a44c5804312f506a601b803900762702075c03904be0e0c02a8a9f049102ae1af83b880d30ed40c78a7080a700ac1da8a5d15e50106010855f15e500960558024806b0ddc2478a88804b281c0de89a9136e00d40208a150042014c2758a3b09da298c03489fd004a271c1958a94804b028c01240ab80d228fa020c9b1004a00bc03489fd136e26a40208a1f02260ddc2eb8a23069609d4244837b0b260e9a020c02506be00bc53682ad0501009603489fd135226dc01a8041137a0074503810f009e13b427584ef14c613f42ad8025064a0dbc1c183771432287c0558a1506be26c402d840f00d606fc1dc80eb08f6048c0f1818d13d502ae00e826b054d00964db89a9006a01a44fe89bd003a281c087804f09da298c0128a151436099c0144025937a01a44fe89a9003a26dc503810f006a013c0128a1f015627ac27685310082103c1da8a23070a08a2055c35f0082103c1c281230771009603489fd140e26a44db8035137a0074087804f09de156c27685310a2627ac0128a1500620db4055848f03ce05fc19780e4815726dc4de8a0700d227f44d4810f006a007402784eb14762b5c0d480ed028e26c4055800505a5009650d8a07135226f400e806913fa043c4db8035009e13b4531802513610cbe4d489bd003a01a44fe8a07021e26dc01a804f09da13dc09a89b100b6018a169c569044509161b68a8684530df451241018ab6078a034c041136e26a41228069081e29a2034c041029e0e440838101009201344d48a69143208a44e38107135200d428689b10036016c02884ed09d62a4427e8ab505a601a419788f8848b01041c889b71442287c5858121081e01340248a19138e143452884eb152228644d489b7006a0912286c9a904aa14341dc4a21936e26a45108a5104e6286a528c9a906f626c2510c041029e0e444d489b7006a13ac5488a5113d6047c5104a519352007c2768531140e0ed45118513137a286c2768a63151a14dc50a4a218202013450c826114f50dee00d803500a5010655381cb0b7629441bd8a1f00822884503848f0752100450d4aa794a2010402c89a8950f00c453645ab80360dc420085ab00a529464d4837b04ea287a4ecc14b13b114de01785d6876b063c553437d86ba125c1da437b8082288454389b106f604844fe837d136e016c29b437b936226a450d827104fe0d7c510837b14320e2452883b8954f0d5c06b4aa186b22a5254dc08d033d2a4e1c483b8951705dc0e34a7194e2078a543c9a9006a26da312c62509d5296e0d5871a8a1b0d7c50a4237846e0152020c041037a26c452d8a1f003200342868a3f93fa28fc4d44a7d80b6052c035450d935229f44db8145006a016c028850d09d5296e52d89a8808328844d88041037b26a41388a1a808326a400d8041143226dc01a805109da13ac27b84fd14d226a402d8035150e27ac08589fd009a06f453e4a879352006c083836101c629fe09a806294df0e5c0804041935201044db4a69943e296e08d8a06947f043c5034041803601021bdc37b0076006c51f8ab4808300d40204a5188322892020c041147f2a7c02844f589a213d403149e7808606ac56b49e582ee086c0e349e3811a28d2081c29b020527860158359054e06342bd84e301ad0a9e15382388b030db407144db89b616024efc5b714c62a524ecc377022603b24e9c27d13970bbc143498393062a4a2ecc0450bb107ae2a381ea937f05dc0cd49b985ee0a324d9c2fb05110eee1ba834d15f5089e1c983ba805300a41538226930729ac2c048fd961e0af447e48ff8a2e28a247ec58114d60ba2223c043088d11861a6846091f71d241d448f9812a134a3a4c5b50c4b2a442ae45ef8692100c1d245e5869a123c07745df8696122c1d34025804a2a321d5c06b15be135a1d4c3ab064a0ea22eec05b09a5176e1b282808baf0abc51e45ad890a16b22eac8f911f60c020e6c21b039917061ad8409077116f61a683a4848f091c2bf4537829601ac29b80ec8b670bbc14445b18a12002a26ac30509a916be1ca8ac28b5b0ddc57045a780722b722d2c26115c90b1e1bb82c68b3f0e342f7459d86f62b22299c0390a65166e12e8a6e85e306b41784577807215da195c043065516661178aee8653011c194459784522b9a2b9c0470e9105462088150846b128454340d38176034a06cc0bb01b1035e05d80d6844f089c11a424984520922076c0bd01d914a62b985288a3f15cc28f45418b4e15022b3c5a70b49015e2b380568a03159c28044fb8ace13ea279c56709e513762cf84dc8b2b167c2ca45538bb6154a270c5e509c113662f284d882eb) (ReplayFast.packedGroup 6 0x28bc2a480b509860534048898a910b2b7c40044e589ca17d228cc0810a32164a2a5c42b110906de1f3831f02d61fb409485f10a46152c26181b7029903e604f80f90391101e1ad84068e3f0dac22441d183a21c7c38c81cf0e4d077e0ed81df10a1150651b81e6853325e414c8540830710fc54d413d81322b12059c13d030602ca5cac569169d2e4e1908ac2836f06dc05a4b9183f212d25c7c20104452ade10384ac883f0e4c20f47ed8252082426c40f1843603c418f8ab70fda07125b3c54509b2062409f4a4396ce290a442c20b110a164a5c6c45516912e2e177828c97132e0c41f4b7984022de25c3c20504452e161028a4f14822de2162c4390589146e521851100ee146a5c1c59314ae25e225cc219097115c610985f10bf20a7e14f857097030a7c2b54b7f853e2cba442c08111092df60bd81c696f7178428a820b1486062c2884b7983ba088225aca2f096a26f25bbc29d08f110de188843696eb10e424c44b587c6054a21bc3dd086e12d25b9c38906892dc618883d9050107ae21c84b4830706340c181ea827b082409e4b6f94662b7a28dc42314690a7e109829e827b145428d80050a8e07a40c0813c958b117c56281e680af01e403e805696db02d416084be96d711ac05082b9147e0b425b4c3ff09590f6e1e5827e87870f6c53c412f878604ba5b3c1930a21164e1058309010202ba156c30b055a164a4ddc38708f1154e0c989ba83d707ac09e45198a32154c0ca429f8a2e178c52181910a2106e604c831d03720a7c05a4b4386ba112252ccb43043907460e887e103b620420e8c1d103aa1faa442ca59032d114e229845508be22125a4cb490ad12d96101813e96c70b644234b61842e00b425d4b5f863e02d25aec217088a0c3c25d43f387e60a325adc58104fd2d6651b84c0969b04c402e44e589ca10122e5c5cb0951038e0cd8b4d01c50d9e1b383e096af0fd41fb834496ab28bc4de41b5863e2b240da80b496a72d142564b5194562d3e1018222837b0c7c2908a2f03792d360cd836b033d00b60ce836700592d2e18883d909752d265178ac8968f0c4425d42eb85d612b20d9c54903652d161e58a7896872904288498d861a09ea175c2eb098126261c9847092ff26244bf8117131925ee04f897a87230e441fc47ed88a202443f6482d8426290a26bc2a108c610cc210412f825e135a3a9c31f0ea626f2229c82d08a6209a549c21306162a4a5a0c091166d269e4d3898e967f0f8c1454b3d870e11c259dc2a90b612ce618e81e701321d4a59bc07701492cd64fb898f022a273a599c2a909552cc618d85f2934f261c08689a6965f15ac5394b2d840e12aa594c56904492c9e1f1828c964715ac28b80ae96430c2405749b188aa26c258fc321049d2c6621f8aee962f10fc04681a094d30854534819a962b10ec16244af879612bc09f80cb033906f656481bd01692c4e1778280836706cc0a64b0d8bc217ac55385709617081c57a4b07879e04a409f443d95f2290a06fc0df087a0682582c099063a2c0e10e8b01946602d257ec30b042602bc52b851095f72bf457d873895fb07840ea882c95f7075c38f4af9949a088a57aca3304452bbe0d08581056d2b9e0bb833e884305e4210402d833a067c01680e295cb12b4571cae10bd529161838a4495c313a41114adf81322b7618e80b495a7023415b4ad1868a11a407d81c494d307e40a1446988ca11a41a243ef87de0fc41a2423984a608e252ac37714a9138610384e0942b00e450a4a1b84be286a23ec26908f90eee12983ba87430dc41d045e594d2179220ec34b083900d6088803493b300e44ec4175818205d2097c0bf025d09de115827695930c7c25f4a9584262a524bcc30712f102ae1c480aa8b2f09ac5804045808a165a534c23114d1160601885808afb00c42be4ac38a4228bc18f84bf016a114404882ce957f17ac2748a72867f084c18585170bc602bc19f85109573085c0468445033d2ade0788acc83cf0c6c0f34aad88ca11a41e94aa984060872553c31f0a4228bc05a81af097d176e2ed827c836728bc25e81b3000916c602d80230b61142e28584be95430bbc17b8513887e144a54fc207054d2a5618580b0952702c428f85eb095912e61ef84b884f309e4180423980420d341ba80550b4a13b42758a63152208e416c8a20950f007c1a785a487430d241d045e586be01345368a7502070c34081447d8222179220ec37308fa0e9a076c41d01d9297e0d580ee921b048454348f387f20a322cec0470b3923be0158aa08027004c55c48a188120fe244eca5f09590efe01883be8013002404d489991de226444e8109114123be4798115021e23ba479c90d021623ca543c41506b60e2c1dc4a71882a0d6c54943bf82820efa537c48709b529a605380a9018a013400b4a5d863e02da52ac34902260e92528c30b042612b251fc04d14dd16ae139834f023216aa2b6c5470ad916c62d8808294630afc0754325863e0c92512c4ff014906660168198944713b40274a218076092250fc3c5155d286e01d8a19822a015250ac10f00a91c560d68714940f0af407549fd88720ad22afc26d152908d618782170469136e15e84db161d0f5e04680a487a70f4c1eb834489c30c0c2af4443862e0c142704199833227aa21ac43508860d124f5c36b01c9271e51584be81d3))) (q (q (ReplayFast.packedGroup 6 0x5041b340e5820e15d4452846104ca22a200cc12303f607dc0e181070946006407288ab113e225c4598377088e0e4c51d857508e216d4452847b1511039611884a503fa0be417980c301ca245c46e891f006e0e4c20f857506d6244448e81a901dd0396072839312c223ac22382cd8a7601660e5827500b103be1368aea81cb00e411884a50946030c2ba8345068e0dac07282cd073203bc23c439991d625c42458a5e81df0ddc01c84a305f20bf4167847108f6297c1d388e111d203bc2db42cd81ca24ec020895e835313b4077ca630b2d039613a826b1275006609181fb03ee070c08380190aea18940d484a307320394455889f116622940d58471069a11ec07740e587320b3407243998946239447588e311c2157423c8471057611ec1248af70aad0b360d582cd0ae6111c4a342cd894614e429d81a503962bb402a82bb004211e44a040e58946245c489891f122211c41a6802108f6169200cc123020e0dbc00c8917113e23744898261059a039427542cd84c20162072ca910bb10066091810700320e344b088b311d6253c130844709e214ea00cc36f0352048c0fd81f70386041c1cc80190356225c47288e304c2039423985bf12f9039617c82fd0599006617c82fd059a041c1b78ad7147616d429c855b0666048c25284a108e611ec2ef80e5028a05540ad83e10032267445588af115a169e1a483fd074500661b78107003222ac57f88ac80330ccc1b785a70032078a2efc36f020e251c4ac85df12a212444a6495984ea229a072c47308f6041c1b78ad7147616d429d81cb0a72156c0d28333024625f44ac83fb02c203944ce825d11552676083826103c615640bf857c81cb041c1d488ab03c6015400cc17f003203924bec89711ca09842ef88ed092223a24acc47308f612844ac897d115e25741308aed03ca271c40e497d87ce0afc4144959857e1ea212ac94304aa22d2499c90f11be249419489308c4b1894452825f126d1896128826b114d179649a848512e91616241848f12610b261c982c908f115ee4928047121d15d625284a3018608bc1b683448abb0dd41bb89128ab3251c49d82551155155e1a6825315a913ee1528355086113ce1bb83a6881b0e1420683b881db0ddc076437f87ce17321bdc31915090cb610883cf11390a162b582798a2e178c26a8510820b125413c8105092a0a14196837f06f613fc138898f161217921bfc12113f10cb624a837b092a124c1bf832d020a13cc1388123000513ce24a849306fe0cb40828123130d0dfe50e827113550cb6028849509fe13cc0d58105020e2f2c23d818f06ae0dfc53682a303c615642ab8ac114760cb2279c9c504e225f21bfc01900d10a1624a895904e222d2082c495020a0a140178a2506f70dec12f8271142d0dee4d2825713410aae59a810f0212261a142c49504f1041624a810504f309e44ce8263134909e6138826b142504165e58a6d061a0e1c1dc8415050101460288495132a09c45024051892a265424a8105138600dc4d7801b00a2125408289c304f2280c15f803706fd09e624a893509e6041458485e513ee13cc5e58495020a270c5848a6d014a0aac1868037126624d44d78281003609e402884eb09fa0a144da8a7d1411041624a810509fe280a082c495020a0dec4fb4105824204121bdc4f3092a18941bd85850ab90dee27d89b5135e006c1bd805b020e042c4eb8a7f0b0113ce24a8a010926282c4ca85970af613cc0108bc30aea270c01b80508aeb12545008493141626542cb857515222f0c27f8a03179a04844f34ab387062aca5e6c10513cf15744fb432d88620cb44f3452d8a5a035a5e5c35f06b609fa06cc02b01b12f260d08077178f081c21e4bc59452145c59749c78636271c5394bc3892a2804135899497830c5c191450b88a20c5c2854bbf849e11ac29e4b1b905a2c6c05a4a9b82ee2a6a2aac207079e15545a74bab88762eaa1ecc3d9098a07aa4c5c20103ba262a25dc3d5079111061ee84410975159609485650be52c7658e828a847300ec11c4a8782322a1a50dc01f14351dae102876a913b0c0c44e49db840a276a5dec53703352eee10884aa9773083c0584bb788222eda58cc08d16312ede20b8bb597160a023b5c20f0ed52ece5d9886505ae217a5d9c2db05c221d24edc9db01612b165628a5c8f4b1e9459c87b49763093c1454baf872e0d1258ec59116391cce399872905ae1caa399c2e105b61cca5d2c31717492eb610780ae9757085c25d450b8a160c8a5d4c20511ff088c47f856a974f0c5c25f4ba5840a2a125d1c20f17430c5c542428785f20a1a3b5c2130ed52e7e122827e946709ac02949f386ba0d840ce452586be29b20ddc5250375273605b8a33169d26464c882dd05c61baa4c8c6f105ae1be24c2c217086a12ea425c83305ca212a4bfc86505ca223228ec51d0445046e4c2811b1322043408c897e8237261408d811112fd26464c08113139126164c28991021204544bf499193e6042c4c8498593aa27340878984973b08140584a37946e212c171883c97370c0c59647078e0e0b8c3794ae3840e2b8c5964b99953e081c5254b299652210c17088388d2b1a540ea86ac972f29cc5a786a896530b941718830958b14845944a3785ba0b5c4214301851a0c0414e8b56931728dc28641eb861e07aa261c31f0a42) (ReplayFast.packedGroup 6 0x30c17984a503fa08bc20f8947020e011a014c2330042039406e8a1509da298c014895b06a602f2014c141033200a446940dd84660374072c4ff0ab103764af8355017b008401c8107046d016601c810709460ccc1b6893b004213fc4a385590706016456b81a708f20aec075405980422b6a01ac4a308de11c415d81a70069011e2ce88c6807f006c0918165094213244b14035848e2aca012c01b024622aa00ec4a5094608c45b9401b808a006400d801d113e2294012803f1129009601288a706ee041c25180350b6a28ec2c18ad71166069c1644025806a094c02385be803b006c0838059003a00ec1dd826106ea009405e83a8804b098401d85be803b016400d80450032041c00e8911007200945928a3b0b6a0374139893881bb0ddc2d680bd95fe0fec0d4893c804b24dc27f8940803b0164083834d04da007453185b7075213cc1fd81a91232100c48a401d820e011402c802504da0d3400e81cb0b7613cc05e401d820e011402c8025003a02f62cb891c804b09b41a68021020e00941b989df074d00961b5826d069a129425181fd05f20bcc06180bd04620d1420f836f074e16ec0e58024817b09b41a68021122613cc2dd81cb01b901662478044804b247c00ec03901dd006e022848f008a009402c8101003a098408380bd01ca006c0f183490696259c0768a1483c7006c2d24101803a0abc12240e581ca0d2c46040e5820e01140128059003a02f4130874909e502f605e801b117102f607285a502820d2c0cc891c803b098401d8107017a2334247801d13ba0394076c1cb035216ec1fd83a8817b098401d8107017a01b2072c9190692169205ec01b003a22da02cc025008a227c2ba810704ba123c53b88b3071a22bc13288fa804b15d41b7836d045e011408384a503fa0be40fb82f303f6030c012889f114e02f420f838f038a22cc4578485035a099445a80590352194445683490782169c2db8b2b08b2092c41440598aea0dbc0838161082e15f4456817f0b4e04042dc402580b200944a481a9082e2542012c059008a03941b6822f094a07f417c82f30186107c0128141035215f420b817f0bca24842998974804b24641cc802480b3041c02280e503c615d41c782f906da030c11782f3094a07f420f834906de03b424283a300b216ea076c349123e25b401c827501da052c46441e38692041c02280e50aea0dbc48981e3129e0e344a582390b6a28ec4ec88c4847309d452a41e3890a2ba459240e58aea0fec0d480e51226252401c834907fa252c1c681e3129d03962ba836d045e12940fe82f905e6030c20f838f01ca25b41fe802481cb15d41c780e512ca246c1a4803903c709d416340e587fa10044aa40dd84ea2852022c8a3121e0114491857501ca24941c4838f125224b406e8575071e24b41c4892903c616d451d89d91185078e2ba8389125209d40f140e581ca048c49440e5808a248c2ba88a3121e00e4083826101ca16fc0f1ca55125606a420b893481cb0dbc1fd81a912560ff4496838d1262120c2df8afe808b011449281231252228c0838238808b129425180c304620114494836116e501164878019114613fc49883810462041c1368045071e24b41b385bd01bb0fec1fe81a9125501161c088a30042041c25284a301860d1406e81e30b6e298c54689268033041c0fb81fb0386048c00c88a3121e24a446f803906ee011449882cd064e248c194834d094616f41d383fb08f606a42f680e512550d9e01c83298b76072c07743279146048c49482cd007212940fe82f905e6030c117836d083e24942df82f9018608bc17984a503fa0db420f89251146048c49482cd06ee041c25184a10b3624bc19380db02821c7c495847b15fd0c9e17c80c3045e0bcc25281fd06da107c4928199119e007451842cd84da09844918925072615d2022c0191146243c01c88df024624a40838ad90a7628ec0e585b5008a09d420e892f03322774467404582460064494890f020e237c56c8a3b0b6a0ddc4518141008a24ac13985ee83c7128c250834d04da0e9c20e847b0e3e24ba022c123003224a4487810711be2b6429a8a631146050449588bb008a09d41a4890f11be2b6451d85b508a20ddc49983a5064e03961fe892c808b006c1a4855e803300640728045020e048c48b8b250a76072c09189170072041c16688bc808b00640728107008a078c0d4836712320d241fe827506510d9e0f1848506e603940838039164a14ec51d81cb0b6a169c0d48107117e0b3600d804e83c71214072810707f605840f183a904e609b448a893906ce15f20f1c4850b6a16e42dd8a3b0ab6072c59288dd006e06bc0f180ef02fe15f448840458032039408382cd008a246c2088920808b01141ccc03904ea16b21b3c17f0a650b3602281a906ce0d24166891886cf12141b983a30b6a28ec1948273164a0d9c48d432986e612141d1832900720b1a194c5bb039616d455e88dd035e0b045764045890a0dcc1fd81a9059a246446e891b0692100c01b8367074e16d42dd8a9103960114077832886cf09b41308329864e244a0d4c4a5094206a2166c039059a160a193c38f0aea24e2072c123020e22ac44f8897090a03941938265115e0e3c453825d06510c9e0838ad9147616d429c858d035a12141bb83a3064e2aea132c4a509420fec1fe88ad0353)) (q (ReplayFast.packedGroup 6 0xd7c055840d050d03de07b8115124d03de20c83bd092e00640fd81f3033a03dc4ab8a33127103de17e82f30562128449780e501e7248c13588a281b3125c5a14069803201a447a89070322232a034c8d5031e064c467404f86b6104c1f0404b875e163a024c0191212063446b4037892a0d82003c8ab009200840038917003204944948901115604540fb81fb06aa258401984ff11ca070c52d403385f20a22003c1e300322404455801f1252045425284a3018a001c4728037006606a427684eb14c614c454883b512be012c0188345128e0dbc55a404b803224041b488ef127500ce02488aa800f0314455800709fe00c4019804984e2254a019c9611252121c00c890103e607ec019893b06d206744af849b031e1fda019c019120204544f080a311a5001e00c89011156007c49481150942251c01d803300aa13b42758a630a622a441da895f000e24ec1ac8b1101ae0a8c0bf833709222c3c4b0400783c6031400c89011252129425181f3094207ec29b83690336234c1a28449089a06341ca847b0546001c4b040458076097c47e403f9532087a00dc275003500ce02289531156096c4a3402b88360d5c23f84fb0ffa174c1d884e30ff60f3c06c40218032242c49a88b5022a008401980490056258c1a7803f0096254427f88ed04ea00dc0d48a5f039624842dd8ac7074e0dc40a7896e80970064543890a807f00ac4ba849d0056258c0198049116a0064485804b150e254401f80c5006214f423a8363029e056c13a896912de0ff4434403f809224d400c890b116a04544908125007d012e01589630066012449a8019121622d40f981fb12e606740c782750fed00ae0198049126a006448588b5022a07cc0fd804b12ea013c4b9819d0932063c20d87f70c9214cc015825f1242250c4a8835f0061013e0f1804b12ea22d449a80191216045400f84a509460d740278345003a0e2c4a88a071241013e0258975116a24d401980490032242c0628921035a14cc326818d04d6236429b89428097078c01989350032242c25284a303e607ec1c383611796124c082834512e606740c7863e809324d423d810f06c2121c4ba40338096043c45a804b12c60124062803312a200c400c890b126a007c08a81a700d225cc1b4894304da093c15d81f7094207ec05088ed038e06a423584ef10da156c53581e505d201361818ae280970124062803312a200c449a8019121622d408a801f06ba0d7c4b98943076a14bc2bc85968067078c02480c5094a128c025896307160d140908032809709040248019121622d425182f903ee07ec17e804b038e2a1c23d85ae8097006448588b5009207042f28a868093069c49a8019121622d408a81f703f624840e281c309fe0132010c9350032242c45a811503ee07ec01081a7009224840e1804b009b25442bf83670a75012601089350032242c45a8115003e129425180f3009a03f44a880130066258c1308375154500ce49a8019121622d408a81f303f60d741af89f312e609540c78716804324d400c890b116a045425284a305f20bf4010804d00922544476803312ea0b540d782c30e3a205407b825504c2004c1af8962806701344a888b50032242c25284a3072a004c2388bcb08f62a1c4b1402183c600cc0088935094a07f417c82f31242013c4ba836b12a2012c010841f11da2f2c24f83690356258c23e894286d70be4120828886cf072c50d404f926a006448588b5022a007c49080330b0614ec0e5804e86c3128c59e4035870e00d21aac1f703f611440e28a8e846307e40f8819a845f0e1c5e583b883c7078c118822f13a50d4e10088f8837705ac0dd434d862e17ca08cc9a7021604644fd4283841e1592119c2171351078e1f181e30c0a2d542b48657169e18b414182328697073c1008b0486930c14102837a8653075c112432782ee067e21d8217033d06e60b581d308ae06e2141c22f07be0a0a166c2070bad0b261068a4b12f10b1e0ea821c84cb10fc569425d8be2095e2f18a50846708cc33842538b861404035425184be09d41358a0e848f094412e899a83c7078c118822f04a508ce1198231045e091c129c24b132e095c4cc424b84c609444cf42478466078e13581e2846f08dc4164245817e030426c423988462bf2119c2310cce08e42f8823313960f8c18b84c0847308bc2f183db14a108de52b8a50846708bc13e41e3846208bc138825f141900ae1ab802b0a5a13ea0d4c037003e28620ccc4451535048e10883cf060612b2034c48b00d1047e1c98598821f24d4247896282030be417e82cb113e22cc45381ad057a2052077ca4b14a1006600c805881db1224247892e81d703744964007857a001c53740e58e621ca4217871681bb12940a78390817b043c592405985e609f2023c047114e09c44a2404784be095c4544045953a22a413089448033006417983bf050100fe0d68720806312942518231175d006608f80188053128c1ca81c108f10096251839508dd00862518988803709bc45440198032011400d80250246245c01f847b005225840108031017a016402388d2817b0bcc0a08280804300a449d8021020e2584592853b039600e4135805480b3066424d40478aee14cc4af817f13d500a617c805901860bcc25281fd005224ec117841f128e097c014893b0aea0e344ae82f900b2) (ReplayFast.packedGroup 6 0x12628b85e30a35011e2908a26808b145c2f1882d149212aa020c25905262a9453d4039870a170201bc3c5071e004a01ac82d0b622a52019c1e3130900c60f18300805f078c5ab402b83c60fba014c1e31559009e0f18a1e804b078c568401f83c611a200ec1e314cd006e0f183d2802f078c21a401383c60d12003c1e3002d000600384a5003a031402c80010b0a03b408f802a800300040838059003a001c1cd80130036126c5df80328037078c06284a509460be41b48031155e0a3a009c0590032128c0f984a103f6004c1b4853703361122009c01b003207ec0f9819d0fee01a403b84a110da007417c82fd01461b9c009802515861454416401383ee006c17c81fb05fa0b3c0e388631672206a000c059003a0314000803106d2006c00380ed003207ec0f9819d0736004c24d87f700d20bf412782f901460b3a009c00700b20074062800100620da4076801903f607cc0ce824f00360be425082fd00261c5c3fc87f708d611d40aa86c10e962b0c10885e104760fcc3f78a450fe9004e27f824f018a00c41b483650026009c2dd81cb003e23a40c788de803f007c451818f1161007e00f81fe804f03140188347074e0ea41b883fb004e063c075402787f603744b5401380320aec25088f51206241c00982e70b2a16ec1d083a9120a0fec06e4013885e21b4235881d039e20ea000c1e300b2006c00e80c5000e0e6c00c84a509460be417982fd005600042ea83750026009c0bf8029072a0d141a38ad50b6a2a44510889a80530bf400c82f905e6175400984a309420b2c431849b06d21134151898305cd009e00e800105fa006417c82f30baa004c003802b00b2006c1cd81f303f6009c22882cb10c61fc45de849a804f078c00e800105fa006417c82f30baa004c003802b0036031425284a312120e541a283470485004e00c82bb057a0afc484802911b500060f18007003a00ac02c801b018a006425284a303e60be40fd82fd069e00041b48537068a066c1b78395074e0b2c2db853100261c5c3f880d701ea009c3ef845f11ad004e0f18007069e0074015801b09461294062805900020da41a28537072a004c01782bd048500be492818d11a1004e02489308003078c003834f003a00ac02c801b018a039c1cd8019094a128c0f982f903f60bf40ce800106ca0d141b78395074e0b2c24d85b510c61cbc3fb8a91063603d400985d910360af40dd4001803207ec0f9819d000e0d3c00e802b00360e6c017892b1292259c1ba8ad5031e16dc2da87f70a622a4424d80d70bb200044738249057600a2017c007069e0074015801b005e004c034837515aa16d42dd8a910396176401a80a311bd00d60c78a1b116100be00c81fb03e60674003834f003a00ac00d839b0e2e1fdc24d8451005e034c3a5853102c216dc06e8ad50742252a017c01b0fe61f9418b8b51097d00ae25182f905fa11ec2d785848037006c003401d800e006c00e4021862e17842f48a2f0ace13042008322803b008403b800707360064092801d09421cc43968bc50e4500860108007003a0e6c00c812509421cc40fd81f303361c5c034842303ee0bf4179802b038a1c6c39687230606073c166401d803200bc00e88f4805f006408b811111e100ae2488337159e0aca00ec117021a243a009c94d031e2492003c0070042106400c81f305e612840fd82fd0026228c44d801d077a08bc24b88b3033a22c40c7802f071624341dc88ad06be0ac445282a500561ffa017c8b30032226c45181f703f6227c0e281090e29007645184190032128c0f981f7094207ec090801d116203641be819b070e0e2429b81c50c4a040200ec1e3113e006444d88a3094a128c0f981f703f6108c246818f033a00744598495070e00dc3fb8649068a0d7c312401d83c611440d681c50c76012c3f14013800e00840178121020e00640098035008a00744834035803209c4001401d803223c401c88f505f20bcc17e804111ee0d7c00e85d514ee00d4484401d803223c447a81f703f600dc00e81c5121206b43264013800e00840178121020e007c0098045008e00dc02a804f1262039448f404f803e011c01b8055071200640fd81f3033a013c2438053031e14ca02ac92f123a25c450a8aab017900de0fb81fb09fe070c01b4053923a063c029863f12220d7c00e404f803e1064497890f0072013c2768054809f078c1ab84a509461284531853115e60354491813506be013c1a2892b0cd60f3c3374047803e011c492890f0af601b2023c01f008e253448980e5876a14ac50a4047803e00ec50d84ed09d614c454883b5161e24744b88035892a00d2022c007004210642508497098d004e02380070042106425084c708320e241be802f0242129425182f905e60bf424a83b3003a004c0078a7505760b3c0228a6d01460ad2022c0f304d624fc4a082f1122100be20c83bd045e125c07b810f04e20ef423d82f301fa0bf417c82cb003207ec0f9819d005e045438b872b031e25c415e894c805f0bf417c82cb005e24c4492803b09b500be00c81fb03e606741518045125e0aa415288cf124600bc292404589420454072873312e201144a6410f803207ec0f9819d077a11ec17c82f309420bf4483890904e2043c16585d500760af426d87f1085e2192087c2f301fb02ac538827a81ef0064001841901ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe07f811a84bb2b2c018425b85220dfa12cc3c5070a228212ac4a1001d094e13c852284a309d41348998849b084c126424f84260d34126c2790be101a6187806884970b843724249862200ba123c8310b261f92121ca2f04832c9c4de422f8da6056c379422d87920042115c0a113c908a636982e30db5086614d830d0a2507fe171884483d707ac5ba81fd87aa006a0dac1f5172103461048a2f137a0de4290845b154e06d40498195019e03440e041fb813606960d2800a83ef0c5c01b41c796920ca202bc37900ad07060e081c683e71f5417287be83cb22241728860827b10c42e781c4803f007c24e40b9817204f201ac0b90069078e05c8b3a801702e400541d3817213420e5c0b90a9d071e05c8562838b02e42b041c1817213720ddc0b909a506be5238a41155100de51685f2804300dc010840481e300f4032851701e106b62b485e1044212345cd41ab96f61fb20d4c3e70ea627042f885170bee149c52e806700ca03c605c8213061620b4058806f004613d206bc3cf04ba2702053c521145e06d4002405b82ee03c2026c0b9063e08041118569145e130425f8379009a056c0538425085a120202bc0b90416088c2b5851706162b8c0298a95105a0f0402d805701ad068e0538a72833707b40de4199817210a401e8a4f15fa17a4037807d09ce026c54a85dd0a1d064e186823d04f9063e211823e82cf020c21884df0ba1031e09289bc8173031c116822b088615ac5c380c7062e0c14116822b088617c430189bd01720f8c2c8865a82a3119c231801082730f2c140411180ee02f2063c65f040a044406383090cf2088c2b48521145e12fc3068b5f02320b04342411985362e4a063c65f018e044618f860c818f0814063410b85421082083c16b03a6152a07ac47f095502e6116822b045202e206cc3cb02b50326000800e817302e406440c7845a08ac06340c9845a08ac17685290169031e57082ec807f04a4101803e818b081c1818221090e12341338ba6818704e428e40a78ade159c2b48a2f062e0c0c06c815a80db081c5d040378b8a171c51785e305d500ce1c283890515003e00780a68063003c01b402f801e00ca015c00f006100a6007802e804b003c015401f801e00a200ec00f0049006e007801e802f003c00e4015801e006a009c00f002d00460078012800f001c007c00f068204640ac833d00220fe458e400f820e0464007833d0672030c00a8003130e186c13983b913d100560838015001e046403680c50c4e29cc30c40c5802a046400780c480db188c2b5806d0c4e031625c816680db178c28b8a47105a0444288860f00ee185421180c8802b041c31081070232188c30c81570c1e080c1828ba10522186a007c00f0622041c08c8281002a18640ac806d067a0d040a88011163900561a0833d002200540a88b1c802b00540ac800f06220a0408c806d894212c452982fb06820cf44794015801e03d40838119018a031c0b3860f0406088c2b48015096a17f200ac107001e03d43078203044615a45178341067a054410d806d0b22185c59c861c801f041c007815f0c3200541e586270c320c2c0294015818e030c53c8143042a0052007c339068204641f08339001e0a0413f830d14d9041e08c810b020e0d0419e80c50186063c0a88b8b051609f4055811a831f0464085818f099a12845298191896612c4140418f818a030c44c410b8186031415589f713ae042c4ca4119976e063c06280c30232044c140840f1715063e5db81650bfa18640ae861302c6183c06280c3169e15a42908a2f137a2974033814b131e273c4fc89ad027616ac4ff841513f5046606280c3082e1054089c119134e273c08989e880db01b42c8860b0c02182422f8ba6831b28bc1a6416184ce14320adc30300a505560df8a2b0651051e2908a2f16be1724564413d807a016c1d5413388ca05f40e3412f853a1412082c499020a127a092c3e30b2103d610c80f48243102420340bd861e02f208fc2170331045e188844080330064485411584122d9a059c20f0165009610d80248223082c521410f82822e7a081c211160d029e08189b30152029c1268007047a0bd2086c16b0279042651c89c081eb031c06180f482030c145d240f7840a020447f406d818a031c03640f587be050a075c4e51379035e21684250661034e51380b985822b2200ac0150172191c32482e30c8502e600a80b901ee1a4205cc0d701ea0b8c0ee820514b21a0a00ac3390686113410280c502020054341864b0b26145c2b582d70d1a08840e780d30ca5005600a8643011f0814021c2850445005600a800f011e2e0c0628043039e193c069867505b6198a021c205021208745c182050ad215ac28b85e314522a545cd8a5100fa01e40c585210bf602e4303831901d602dc0028043028e016c09c812e8213031406189c90aa627d2080c6910c8e03de5c1867681eb1a4c3248b830cfd03ce1028af48193032406181a281db03b42118bc881db0c2c57140eb86322c0a072cb490449037610883cf0522227206cc4c107fe0c8a06bc0d70d26192c215868281af035c32184270c91035e214842f0cfd03560e7822481a7028415c40bd887228d2051c4cf14c901b610d815280d311144f1405984a2092c123899680ab04cc25d4053840e2b92027c25307d9012e1028b230449) (ReplayFast.packedGroup 6 0x106401d40418b9604fa01dc16502ba046c51f83fb13aa260400189d100760102039c07304a209aa039c26304de09c44cd4013802601561ef8311050100e61078129169e15a405380318612083c2b4856b0a42145c52e8b5f173a02bc01e806100be04da016c217095d00762be827e80272dc4009401b82f6021c03a40138026213c00987650036004c36b401b8036004c00e831102b200b421d8bab16c20f541ee81f503f205dc0bc881100222ce4423815109360e2c1c28152805b004c0ac872710a20e744288311005e0f2c07583e30b22211c16f8834803b006c009801d0876085c3db8b47079607ec1f3884701d62ce41cd88110276126a00ec01b00261edc1078851003a00b4408401d8026214408f883f03f62d8a00dc0130dae00c4039801309421fac10481590e4e033400d881103a205ac08688470a32003c41f401b80261fac0ac801b03de064410d831f032a10dc41f85930a2a148405a809102662b3400e814f00a9006e3f5808904361c9c06682090a2a150c2c9883f08722a0408b83cb07aa04fc00d81270936243401c81528113086c18f81bd02fa07f2039c03100261fac3db8129036e0f9c40889c10ea617d4048854d029a039c09d81c88063004c36b803100261fac0ac8727019a004c26788510e4e0e7402d83bd13d1016e2be80e104fd00c600984a10fd621443db8311041204a40188811099e07ec18f83e7138215943a985f502d202442a6814d01ce070c0e481ed0b3e12dc113828a8063041c0dc883f001e211a016c3e702520c7c4d887530aca17d40d8832a8027004c37e801300b620ac188878b00e6201c0178b3907aa0f74441802d03ae075444787370876054426b849b075e0042016c0130f160c4402d882b00e6201c59c8883005e085c18f8031040608745818569012228bc564845108aa223c21d82d102b214f401640738542223c0e7810d11060c7c101868f043a2c0c2b4856b012e28bc05385170aa22b24096812b0b260344088887680b700c410d80130f16080c18886fd00e605dc16581bd00b6223c2b482b10e6d01ce00986fd00621e2c403807303b6056439b4073840601cc447831f04362a5c5ac8b030ad215ac1f18091037a051c28b8055026607bc07d85930022045c43b4073863e262c5bc8b591606220c2b4856b07c6024451785171592164c228887715e20734168403180261bf4009803110561e2c3ec812904060a4c5a7403180261bf4009878b0fb22d3c009878b0252080c18885690ad6148400285170a8a29745af8073002e019403380cb0062085c08f89bf03be21da018c78b0252151400b85170d1e201c0c48187019a033c0c08593011221dc13e8977055e264a009c01300621d6c18882050d4a0c7c59c8783024a2d640e781d703aa1d443c6870d005e10ec26b83d507ba00440a883af093500c60188013040a1a9418f82d5044500c60098745040a0a74352402f842e2eac051401782722d92009c095036a0c442508b4f0ad215ac5178517002e1b340f386f5001e0c842c886ed05120f8c1fa83f70b2612f43628451002600bc2ed810b0061005e18884a1002e1bd400785910dda0f8c2c984bd0d8a114411540178a1a0c6c37f84c102b212fc1f18451137203e400b821702ee0a145d540178d8a164c5a686ed002e27f20dac095062208140da41df80ee2c820dac6b7006e0c6c0f586f4815b01bc03f80b8812b0c7c04a8b4f0ad228bc09284c0812b077c188831f012a085c5a785690a4228bc05a8091098212fc1f1845100aa27941748bab08760f7401689b9051610841cb8010805b05640da802c812b27340ef81450622081417382e9169e15a42b58521145e145c2a88245016a0ae426084bf007a0f8c1f289b9056610e415a8077015a017c03080d10172025441342b38b260acc1a5881e85d32d3c2b48a2f08a612fa0feca2f062213040a383e301f601540fe42e7969e0b562b48521145e02d404884c1097e0f8c228828d0516073658f81cc83fb176c00841df83be07ee18881eb86421644144825d0501077e10281df063a0af40f580370f5507ae10281df063a2d3c2b48a2f028e13040cbc3e31761065621b81ea82770c4414085db03f904de03d81fa822b154428b80ad032a065c09d81370229062e0c587ec857322143f041bb83760ae4404424987ba0922167c129169e15b45b242cb82ee10ec02d8b60858704243e441df8fa20a7444141dd8fb61cec40589c114560d4a0ddc1df03ba1ce2044c1bb144502160428089000d0afe1858554857b2dbc5a742b983c21c62005c00b0105030605f80c100090ace437859310010586214820d02c10ac60f0821e808b084c02242ab83c22e620a4cac50292029a152ca3f167d00fe0e7816b007d0a865c68b78838f11540e3426b942209ac4d1429d863e00da149c0a70ad10a3e037803484db0c5c28a85170a3e28bc2d185eb137a2da419141c5969e1e22098c13104d905d60ba81c4850f131411a4285887600b207ac3e31715030e5ca8207161a029c0618a50818b081c06281ad0ad628bc2f180f5174d09ee03080b88333293c2f0852116be066452e42758a2e0982139c07d00f202e2136c21b156106fe0df86f084bb0cec12e412f894604ba024c213009109a6109828484cf081401b42618be2031a12fc217002612da005c5090015)) (q (ReplayFast.packedGroup 6 0xc408c87988063007439e8031015a1e8a018c01d0e7a007404b879b006200d43cf83d905ae1e6204bc01d0d560c140188635006a1e7c0b28b6b0f2603cc5a74035803a1aac1a482910f2d00c600e87a10f2a02cc00e87a105ba00743d0879b05c609543cc401d821200c40698115006a058c00e40518582289a00ec08f042a129c2668051003a068c3e5405180a2057c5b5405184321e9a01ac0d302c600c408480d3022a036c25384cd011e081c5868b9b0846126424f815f08a20144530832503aa2a9c04980970c22145401a40db821200c40698115040e0854181847b0bfe0c5c09786b3011a2c5c21f818301be036c54d81f902f21ab434a84e1059a08845ac83cb07820d442b483e3079228bc0088ba706de116c09e412f840e09a416b82210d6a057c5b58694822b085435781330f6610fc54d82190f49034e0188303021204dc0698b1704ca10fc2c08165094e1334082873f0aaa1f02069c12f021200c409b8115027205343a087c7172a148451780d2829b0b5c17087be82730c0c07d808f0e82030c3d34115826e0c0c0478114826f04cc3d982190f6a0b6c3d8413385c21ec2097c10900620c0c357869b0aaa1ae405686b302432c5c13281650b0104563a085550f9502b61348b4e806304240188b150f760c1435e8639042a04240568b17087e2a6c06d87af0e26075411280f3822e15a2056c7cf05c21f12018c109006202b410c87c505b61f5a056c3d7012201a408f80ad01e61e92056c6af022a1a6a018c109024200c43e78305015903ee0b28b6a815b1eec31c831901f615a42b585210a2e2ea451380b7015a2e72018c12f026e00c421d8217168e0f741ea8132826f0b5c59c87a7064e01dc5d44031860a1f1c3a18637169e15a408b80308267135c0a8849b00220e24168809101e703cc513412f8876085c3d98b4707ba0f5409782d70f6904be26b812782a20044019849a82430c1435786bd0876085c5a5869b04061ae40788ba0822b1ad43568b5103cd044608580b6821304443dc8109011e1f3400087c305b6003c3ea411182120c0c06282e50f61042e01e828f015d04260888109022a042c09087d505ae1f3408f8b390f59048616e82e30f8e047c0e387a8822b01a408a87cd05c21f0a08bc3190a422a9c51380b713b6012c04980fc822b0b8c03482e50f79044635d86bd05ba0b8c35a80690d6504360f982dd05b61f0a085c7b905ba1ed2084c7dd05ca1f12083c0a108da07241cb82d081fb008c05c40fb8f762d3c3a340f185221ac2077c84b01d70b7416d883881cf0b6c41b40e185ae034616d8830812b20ec1868049106501c60388174804b085c04a401587e204bc012801504762632067c77f0aaa21f2059c7a306060312051c77f05c21dd204ac445046a2d2c267408785ba0b6c436404180822d3a02dc20503ed01060c68568803b10fc0c18a9b093e12640bc89ba80331314188823280070074001815f0e4e055c3db86d70032213c02083cb07ce03ac1cf8834808300743f5801310a629e45c440038032004c266801d0fd61d9402081590e4e03344278853079e016c001808707c610041458b8b01fa27a2043c9ef13da053c09081128083006400e87eb0eca1edc427801310a60834020828d0b220c4c4238b310aca28bc5bd40418026214c5c4830d14f211dc13e401f813a2df200ec01d0c8a004c40586c5003e010409a815702be1e740e881bb16d6200418e807594e615a42b58521016e03c405a4041803a004c4058019100e0afc3a8401f803a1b1400c88070026202c103821f0ad228bc00f875102ae27043ce401f803a004c40582070032201c1e78074803b006400e801f0026076c39d81590fb62244100829d0e01007e0098019003a2244380801f02ae057c0ee401f802600743c782010e02087c2b585450a2e15a429080190b2621ec186801f0fb6056439d80cd16be024400b81e9166e045200fc0130212224200ec04116fe08040ab82210ad60b2400c85e3003e00742f18089058501065bf804080af086c0de4041803208041118569145e14842b5824500821bf45628b5f159226f401e805680830804111856b0bc625e40d78094803f022443b401d81121bb200cc16500321fac00981630ea2113c36280410796105c20a801d00ea007c0dd4075802603bc4054041972a00ee5178b13048100760b180190ea205743ce81290026113c3f5816503a21f8411085410ad2200409281b2803305740b2816307f6004c03a87650cba1edc42987270dae03341048129063e021c00e8003052e162c18580190076074402080b316d60f3402f884714f209dc14c883e8077004c03a81650e4e058c3b280cd0cba05743db8853010e007401d401990a6132c4288019085205844f88847001e0cda043c12904120fec1e5840b082e038409f89ef0a8e0fa41f585e7010d01d60ae816502c6004c22580750e1a1cec0518b81044501064db81850081028e388812900261cec16482210e6a15a42b5830d000a15142f180170312144203ac01302c6112c0ae81db044215a42b58a2f0a8a01d43c787db0e020334094801705de090203ac1db0026058c22582210ad6178c1648075012b1dec044c4f714f1021e1e580e10952000c212842d052e161c0e5407583b6004c0b1844b044215ac12b83cb003a03340ed803b93ae) (ReplayFast.packedGroup 6 0xca43ae405785ca1d7a016c18f177500a60648011802200b4350805700520b5c04786a2805b015c01480850022051401680a3040a02a406f875881530b5c59c875681471d8416b8762805b015c0478029814600460ae8057005a004401440338dde0b5c37b4011842e10ec5a383d502720c5c5a78ba90ad201dc517819f02f20044019849b08a212fa017c2e10dde0c5c1488a84805300a4021402d80520c1402b8103132200b418884cf005e0f5412f8107169e15a42b78a2f0ace2f040548291037e0b8c3734103805208a2041cb39101d00a6014814502fe01ac0a28082810b085c2508085064d037e16980cf860a045c05f80a681070c141018319169e2ea42b4856b00fe01ec2908517144e02dc5dc8245017101ae1828319169e2ea42b4856b0a42145c51380b7177200f4037806100be020c03584fd0a0500a602b80cf165204e418882cb101e2ce441e84d700521642067c05716520b8416b8833011f135c21d821702722d1c1ea812680af015c047815d0d3a1aa40d186a6811f0574067805701be023c0d1877c81bf033c1098057060a05143b386290ec209b40598103016201fc0a740dd8426145c2f18b33015d033e02b815a815b083c541405782ba015c05686f305c21ba2056c057015a04bc2f584e9169e1b4a056c05705c21b440568b4e80af057418c8305028a015c06788450d022d3c2b4856b1752148428b8a27016e2ee4037827a819f0c640a282e110762d3c2b4856b1752148428b807f00f6289c05b8bb90cda02e202bc0cf02fe083c06e8057148e0afc2f085e90cb21484273815280af210402b8b9481bb0b5c06f8a47057e178c13080dc81bf09a417082d701be2d3c42440df82a220dc061881880af030c02b8820819f033c084811111022d3c17080de82230b8c172885e821307fc42c40cf96520afc0848111019d056e3c082e10eed054e5af810b14b9015e0bb805682a311ac115414f80f603ee5af80b914b9028e05182e301f5053616b82dd0efd04c62118aee81531b3c17186c8810b05dc4bd8085015204c2059c303042602ca09ec291064504e61998335049104de1078305015d04ce59c8824825f1bbc09186a0823320ec1488856822b2cc442040f3822203cc43e411185c60b8443440fb85ca1db2059c26d015d018e1d6840f082a08b201cc70504b61ba2016c70305c61bba00ac20506322d3c5ca856b04d2148428b8111144d002e0058031005a02cc07d811500720c34550851305fe005414640398232058c18c8bb700c62e6c211810510b61dbc33280388233006408c8aa1048615a41e181c4823300645d941158032213408a80890be22a8412040898bc6022208ac83d05c220ca081c21304a503ee059802d001600c407d8b71060a040c4bf8abf168a2ada081c10302c60c14062868910e600e43c34103911a0b8c43a40fb81de02ce0168119001602cc00c847b006200b418280c902c603ec08188450ec2203c13081290422145c2f184d9015e02c42888a5102e605c4011835102cd040e170883b042609e413040b3805a002c01880b316e203240b1820506420c641828115016e289c033826115f2090412285e3015e02c42fc806f09d2078c5a78b2d0205045610285230a42145c2f18569169e040c0d68b9b09aa1dfa081c78105c61e42076c85905ca20ea016c00b005a03b436a80190df6081c1818a7300a62b8c2b583cb0a2e29e426a86ea81db002c0168219001600b400c804302c6025c5a780ad0de608bc07683cb173d02b617082690dd1025e35082e10d3d010e36982e10da100b601686d513220c1410282230ad6178c0128b530df500b6064802d16e2025a016c0c90451002e0058031008602b4424802d11162e1c0ad8269079629e4438402d842e10ec1888b15168e12dc3c2812904062d3c2b4856b000a15140b4802c815b010c0058031020602b408a884d01ba1d8c127883d162e050453c40dd8632037441941158632085c21d8b4707960cbc148883282071b5408181a30df5040e36a8b1500821a8a021c0430206045408ccb87018f15a451780c6822b032412586ee8207032406dc83705c22102021c03100b6010a056c31904cd02561488348808700c402180c9060a07ec04a825b10610256170883b049a2702031c5e10bd2148427380b5168220b2021c1fb0dba0c141a6837f0be2093414880950da5002e02181e5006202b402180ef0632002c10282230ad215ac29085170a8a02dc513806500ce0c145d48b9d00de008c06d80830a06141c0e984f901761a2c081806281b70b8c134888c801700c4056804301de0c64182820506922ea411182910ad215ac29085170a8a02dc5138b9d00ca019c037802300160a8c18780830a06141c0e984f9017e02ec00b80628017002c1718862801719cc0054043806202b40fd80b301b6032410281091126010c43e410985c603ce172885c81b70c64102834904460a4400080df001e036a06fc2e304d221b206dc85f0cc2034e15f80748167032459440ad806202b437b805b0da902b60fd80350192025e1828205044615ac2f18ba90e0e2b8c15486f105ca1ba454f86de806b1b6c17286d0806300743ca801d00621e8c10283050d560c6431a8b0b144e02dc5c3856b04d2145c085403180aa00743ca801d00621e6c16d879680630074355873d172a))) (q (q (ReplayFast.packedGroup 6 0x9401581a30d5100ae250802b001e1a8a015c2db0d3d009610283050aaa2ea403b802b094200940078317150a0a4437082dd0dcd00ae5d182910dd1009618684a1087208fc15b82f705fe08ec0154009801200b402180250ec200443f3815d0f66034441e8b710642211412181ab04c100b60048305004a210441882db052220f409285cc804b002400882e105ae1b44123827510650026012802d040a002401a80f702ca1c2c0ed8221009615a201ac01100690026004803f007b00f4102830506322d3c57c8569175202c42908a2f018201f403c805f144e02dc25f82c100ce06941db403f81ee05745ca83190a4228bc51384c1097e0b041f185910f8d00f601f8015840a0354067856880130c1400880090c8200545b887fe801308141fd831905c20b5c0048b4f025215a41a48ba9052a14842c48a27016e2af401e80a7076d002616b82e1060a0fec18c80ad06462e541028521019e0022002ca2f007a130425f8379009e001402380a702de0f1a027c12b025a013a004c319144e002405b4047814e00140b6809a805b0094016804701ee0814169804b863214845178a27174e130416083e30b221de2023c025005a03dc10283190096015c02387ca80af19ec1028305063205145a785690ad6148428b8a27016e02bc13980b0809700940168205060a0c645a785690ad62ea4290851700fa01e451380b70162091401b80b8801300f414a858909fa2af4004402d802200b401ac74d05c21d2a016c2050632004401687fb006e01aa016c319040a00441708035006e00b201ac2e100221fd2016c205060a0c645a785690ad62ea4290851700f601fc51380b7016218f405c4025860a00440168205004a0c5c01a86a102ba1acc023cb4f025215a42b58ba9000a28bc2a28187098203d400b4035862e164c04082d70a2a012c51781db09820f8c2c881650d2d00be5d480810dde016c359402d805a08041828035005e1b7a01ac5930a2e15ac5c7402d8022009636182e10d81007e07c821b003e001a010cb4f011215aa00ec08b047a0ada00cc2db10d10046182801902fe0094008800b003a048416b8034803b05fc008800b003a0064016804705b600942668021087e126422886d1138e00e2023c01902fe0094008800b05b60b5c02382870dbd011e0bf801100160b5c0168019004a0c5415d801d00662c5c5ae8ab901960f2c0b482cf05061b62019c6d300b600ca01ac2db0dbd008615d82d700661bcc09783cf07ce0844010402d803200940bf8011001600b4354869d03461a9c16b81210d4100b60bf8011003a0064012800b062a1a7410280370d4e0a1c04b4019860a00b402b81a702fe004400582d705b600740948019062a1dac0348047095a0f441e6803500321dac0bf801100160c5441883d7012202d45308b1b0a46117422c824500e21362034c17f0022002c18a8069169e15a42908a2f016a0b045d3406982fe004400582db003220ea02bc02d003200940bf8011001601a409082d70106081402b406982fe00440058019005a0b5c01282bb099a1dac02b808d087e2c6424c849f075e2ddc11f4057810604cc01acb4f149a041a016c01902fe0044012800b05b60b5c01681210ed900b63af877703461dca014c19b15cd00661828025003205fc008800b003a009401482d7005a047c1938077175a145428b8a2f0ad62d3c08a402d8052083c0bf80110016007401282d7025210ec18a802d162e2d741eb80cb0796024405a85230a8a04fa016c12901062d3c5d4856b00ee15140d08311005900a6012817f0022002c16d82d700520a1c3b6402982fe004400582d7062a0aec00e8029023e028c133877c805305fc008800b05b62ce43aa4025804a05fc008808500150096182817f0022002c01282bb0052021c10880ef169e15a40608014804b05fc00880250016047c16e82db005203ac5a785690a422b7c40d402982fe004400582db05ba1dd2012c17f0022002c15d8991060a05fc008800b057600a401282dd05ae220433e8015146d00a60bf8011003a002c15d8217004a04a40148a37169e2ea42b58077062215144df802d8196005a014c02502fe004400582dd05ae208c15e8842804b05fc008814d001500460088069002200b40148057012600440148057004a0c1401a802d018a0b7437d4029806a00b4014808f0127021437c408f82aa0b743654035805a00d2042c2dd05b61b9a016c011005a01a60ac8b18804b009400840478bc217a429084e7020500b60ae801102fe05640168069010a047c02382a3028a01aa023c305040a0c640bf808d05462bbc211808f095603f402385e0811f1e2416e8790810b01a40bf801105460514035806902fe0044047820502b20c641518145060a024c0428a27016e03f418c80df021606b4318408f811e0042034c0ef005b05640bf8011028a01a402b802d01da0282083c30306322e54023c0df008d03f6046851f0bd604c45cd40ed854601aa050c205060a0214513809306320a8c53985690ad6145c06f40938632021405b8a27060a1d74319870f03aa024c4ed80fd1751015e04680a1014900b60088069060a0a6c04682a300ae03b4108802d0bc217a4273817f060a0c642908103816a037e29080b70182042a02bc0570ed102a642680991025023e2678234810b14842b48b0b0f22) (ReplayFast.packedGroup 6 0x436b404b80021bf2024c0010cb9011e0008834808b0004427404380022142020c0010eb500fe000878e807b0004352403980021d9201bc0010f1500d6000877a806700043c640318002187a017c0010e2100b6000870c8047000434c401f80021c9a00ec0010e75006e0008734803300043db4017800220aa00ac0010e0100460008866801f00043b8400b8002214a001c001000500160f8805c800300140ab800502c60154000800b002e0c64182800f0426004419180e10036036c1368291048d004610985a10b46148451780c10a2e178c52e8b5f159226f4008882d152a1444528806500ce01bc20d837907d2008c1a881c0801f2114170883a800300140058017002a0b14000800f02c629e41e58319060a006400f8323006a20cc148884880330c1400e80190bc2294408c402b945e051c15289bc803f16842d18521145e02d44de80a907c62e2c4dc8044803b28bc0a381971379006618c83230b9a16841f18bb1028d002e00281570056001402a8017040a0c6400f802d001600740058319060a00c400c8b8306460a443de400b812a2ea442f8bb30102002c3fc402d800a00540b1802b00aa00b41028af9157e1334514851108460aa4082885c805b21ac170887e805700140b18055002e0c641828a79079603241a4802b0522014c13387c480570c14029886b05b6222a00ec07514e609142b540198b46145c5148031003202043e740198b46145c51485a10a42289c2f1820506320c1401585110552037a00bc00502c6005c36c81570d5e0c5c2f980190da6015412686dc8033007400bc00502ae058c00b802f003200c200bc00502c6055c00b8101060a00b401c80d914f1006600c801b00160b5c019402d81e21ae200cc019006100ae10585a3053e16a200cc6c700b61afa00bc055000900560028157002a00b418b80170f8620e41338868802f005401684cf000a006416e801b005612e401b86550fca005c41d4037862e0c1410280c5006e1f12015c2dd0cd21fd400b84b910d5006601684cf002a0c1400284b9007900560028157005a0c1417280150f72096c42a4015862e0004102803f002a00c401b8019001e03ca00ac00100560a4407b801510f900fe38186db006e1aea01ec6d1018a1ba2016c163000900ae105830506f500961d8806280430c2c06e400b8576002a00fc1350009006e0bf800a802f0ab40cc4015801e0062008c0310b261eca004c09d003500160028009002203240774011801200540028017003a0c5c00883d90192008400f82db0ec5008641d8833011217c42918b6c803f0f640648305003e022416d85f10a4614fc2d187b50fd226f452e8323029609bc13881650e4a033408e401f85b6213200ec6d101920b6c36a4005802a002400b801d01920814182830d0546001457c8b71050205941e5801f004200f4572878880430814008874f020e201200fc20515f20c6416d802d003e00f40ed8708803f081415180110ff2041c3a540058192043401880c9040a0c641fd847b07b2007c3a187d701122e542918a27000a02da00fc03105b61cfc3e28571172a2e9c2908050803b0024064801d010a1b8417286f8803b002400a80c907b2007416d86fb00421a8a00ec69f00421ba200bc15d002b0054004802b002a002400f8017003a00540048001001e0c1401f883304b6009201fc2db006a1ec409483e70ea6130c0488515166e04da00bc0150012005c015c0e70192212200bc0150012005c00fc0c90ec60b6c3af4017803a005400481450022005c064802505b6083c1828001005620ec059812304da2a540118079003e178200bc4a1002e003c077401789422d340a2800f004a00d409d8016804b0c1418c8833004a04f201ac2db16722032015c7e505b6003c3f440258b4214845af85a30a2e0c14107813717720184037801f8a42030407d401d802a002434e86d9062e007414886d0803b0cb436e84a1001e1b5416d86d0802f007c21c801c802b002400b802b0012009400a8017002200d406487d3007a200a01ac2db007e00f43e04017802a009400b82050632025401b873e802f00240128205063200dc00b402d840a00d2015c0010ee60b6c0078784802b00b40128015001100660f282dd003100560008015008601040a2800f11161a1c02640158942010c00a800f10c100562508043169a01040a282e5001e222400a8439005620a2021c04105b6010c0a2886b0cd20132021c2db05ba2d340a28869002a10e401588188083004401f80c9100500fe16d87f4806b2c0c16080e4805b05140128009060a005c01680c9006a1e2403682910edd00d600b801105b61d2c3bb862b009900b60a280170022128400780350e9e00543ac802d0f0e0b943b7402d860a2d3421c802d003a0a44285801e806b051400882dd05b61d2c00a8775005b2d3421c87550057007409d801e802f0c141868319054601ac5a78ba90ad215ac03e80790a42145c2a28a27016e2e7405c80bf0176005a012c0090022009401686c70d4e1ae4100830504462ea42b5807700561c140c58ae2805700ac37b80bd0dca0b94381402d861a00b401a86a9172e15ac34f804905b61a8a01ac305169e15542b4818d0d7900b60fd802d0d46010435a402d840a0c5416d80370d6100960048025000200ac00786f680570b6c37240258012)) (q (ReplayFast.packedGroup 5 0x9a004c0030026001c00b803102ca001401c802d055600cc004804103aa087c010856a801300e4018803d0052088a003c0130012001c1e78038800f001c0028307042612b42f08a2f001227040264009800e001418380130aaa01e40d4803c800f00141838013000e00f41e780530099001e0098005060e000c00380530aaa2b8c1e58071084605645e38077004d001e00280130072291c2f08521079e08dc549807b00fe012407d40058002004c0028165002e01640028165002e05640008037000e002c00a82050539001e0028159006e004c0b28017000e002406b804c801300140b2801702b2004c01b82bf000f01e401c802f007a034c18e80c900ad0016002801b003a017402f81e100be018c000804500b5001600e80050002132a002c01d0006004c046800f004605dc00480a50326027c0718005000d003e502800f1329008e03e8023003d007600e8003002600040238b1900b6017c01a8061009e018a02cc06500bd0076001801d0002004c02c80171632019602d82bf0069007600180010026007402c82051632088c02d802900c500760098003003a016658c805e803b0fec00e80311632018c030801b00d60c7404c8b01058d008e03e8022801f09c4007404f8616030a025c073001d011e0a88b6a80432c64010803480230164007c0470006012c034804f000200440098029169e003a025c04f0002004418580c30026003a022c207044215a418f8b030ad6145c5cc830b170a037a01bc00100de004c0b2801900e20afc00b4031840e084401c401d802e059400080170016019400e81d502ba01bc032800b040a087c00a8569063e05245ac401780620114025806d002e0c2c0618013006d01b60018045006205dc025807500da2d7c564809108a22a2c0f6833f165d01b601885f1145e01b203ac0310a461484036c33f172a085401b4031800201b2017c001007d00a60bb8569005215aa013cb5b0341008e03381d90085004e0118027002605045da4013804e055c0b1815f026a28fc000828d17160c4c13e84cd0156004a013c15702be28fc00181630002009c13f80ab005e08540a181f914d2046c0ce807704720072017c02714f2043a013c15702c60972011c15702c6057c0008135051216cc14583131626176c266833b04b2050401380138226007c0118031003a01d401740018002004a03ec00115f501e6000862e80e300043a2406f80021f6a036c001112101ae000886e80d3000440b406780022042032c001105d018e00086ec80c3000440f405f800220fa02ec00110f1016e000887a80af00043c140558002211a028c001110d013e00086e2809b) (q (ReplayFast.packedGroup 3 0x2b7404880a4800f000c000800b002600fc0638b4e8007004c003801702ba05940028003001200641838bc700ee003a004c013001201dc006804d046e20b41e5803b0a290036018843c8013000c0098005060e001c00b816502ba00240068011009a00ac28a85e1105a0aa428840118026000c0028307000e005c0b2800e801b003c03340098012004c00380170062059400280030036007c0068043054e17842a480e905b20f8c2c88054801b001c00b8165003e069c009800d0b02012c20a827e801b05940ae8003000a0a8c11881a1086600940068a3d023628fc008400d801a03fa00dc307001f014c57183cb0846) (ReplayFast.packedGroup 1 0x4001801500260004001803f000a0c240058b4f0ad6145c10780af00ee15a4290800700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18268 : (runProg 6 (evenMask 217) (s18268,get4 s18268 0) p18268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h72 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s18268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5638 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1501 29),(R (R Z7696 u64 64) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2846,(R Z4206 u79 79)⟩,⟨⟨(R u14 Z478 14),Z5850,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R u102 (R (R Z1974 u70 70) u101 101) 102) u104 104),Z3056,Z4665⟩,⟨⟨Z985,Z6380,Z985,Z985⟩,(R u109 (R Z2328 u101 101) 109),Z3390,(R (R Z5305 u79 79) u112 112)⟩,⟨⟨Z1309,(R (R Z6795 u68 68) u92 92),Z1309,Z1309⟩,(R u49 Z2590 49),Z3647,Z5492⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z7844,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,Z2942,(R Z4294 u112 112)⟩,⟨⟨(R u76 Z548 76),(R (R Z5986 u68 68) u92 92),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u109 Z2121 109),(R u109 (R u93 Z3141 93) 109),(R Z5215 u79 79)⟩,⟨⟨(R u88 Z1022 88),(R Z6448 u64 64),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3460,Z5360⟩,⟨⟨(R Z1357 u92 92),(R (R Z6855 u64 64) u68 68),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2649,Z3758,Z5518⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5734 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1765,Z2989,Z4441⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6092 u70 70),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u44 Z2199 44),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z5237 u79 79) u100 100)⟩,⟨⟨(R u88 Z1134 88),Z6564,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2517 113),Z3521,Z5424⟩,⟨⟨Z1406,Z7323,Z1406,Z1406⟩,(R u49 Z2682 49),Z3823,(R Z5547 u100 100)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z5775 u100 100),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1828,Z3023,(R Z4561 u100 100)⟩,⟨⟨Z931,Z6256,Z931,Z931⟩,(R u44 Z2253 44),Z3327,(R (R Z5271 u79 79) u100 100)⟩,⟨⟨(R u88 Z1240 88),Z6668,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u113 Z2552 113),Z3591,(R Z5457 u96 96)⟩,⟨⟨Z1431,(R Z7542 u104 104),Z1431,Z1431⟩,Z2782,Z3873,(R Z5593 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5644 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1505 29),(R (R Z7729 u64 64) u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2867,(R Z4230 u79 79)⟩,⟨⟨(R u76 Z499 76),Z5857,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R u103 (R (R Z2025 u71 71) u101 101) 103) u104 104),(R u44 Z3066 44),Z4681⟩,⟨⟨Z991,Z6396,Z991,Z991⟩,(R u45 (R u14 Z2336 14) 45),Z3417,(R Z5317 u100 100)⟩,⟨⟨Z1316,(R (R Z6807 u68 68) u92 92),Z1316,Z1316⟩,(R u113 Z2604 113),Z3689,Z5497⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5694,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u49 (R u1 Z1675 1) 49),Z2959,(R Z4325 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6000 u68 68) u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u44 Z2152 44),(R (R Z3180 u61 61) u64 64),(R Z5220 u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z6512 u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2493 49),Z3467,(R Z5375 u100 100)⟩,⟨⟨Z1362,(R Z6876 u68 68),Z1362,Z1362⟩,Z2653,Z3764,Z5526⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5739 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1789,Z2994,Z4458⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6164 u71 71),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2235,(R (R Z3312 u96 96) u127 127),(R Z5251 u79 79)⟩,⟨⟨Z1164,Z6584,Z1164,Z1164⟩,(R u49 Z2523 49),Z3536,(R Z5432 u96 96)⟩,⟨⟨(R Z1410 u92 92),(R Z7490 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2731 u101 101),Z3829,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z5783 u100 100),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u44 Z1832 44),Z3034,(R Z4573 u100 100)⟩,⟨⟨Z941,Z6284,Z941,Z941⟩,(R u44 (R Z2267 u12 12) 44),Z3339,(R (R Z5275 u79 79) u100 100)⟩,⟨⟨Z1254,(R Z6688 u64 64),Z1254,Z1254⟩,(R u113 Z2556 113),Z3614,(R Z5461 u96 96)⟩,⟨⟨(R u29 Z1477 29),(R Z7556 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u63 Z2802 63),Z3878,(R Z5602 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5658 u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1509 29),(R Z7742 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u88 Z2875 88),Z4257⟩,⟨⟨Z512,(R Z5864 u112 112),Z512,Z512⟩,Z2047,Z3079,(R Z4702 u112 112)⟩,⟨⟨Z998,Z6412,Z998,Z998⟩,(R u109 (R u102 Z2363 102) 109),Z3427,(R Z5335 u112 112)⟩,⟨⟨Z1323,(R (R Z6833 u68 68) u92 92),Z1323,Z1323⟩,(R u113 Z2614 113),Z3726,Z5506⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5710 u96 96) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2970,Z4357⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z6020 u68 68),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R Z2183 u108 108),Z3199,(R (R Z5225 u79 79) u100 100)⟩,⟨⟨(R u93 Z1082 93),(R Z6528 u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u49 Z2505 49),Z3496,(R Z5380 u100 100)⟩,⟨⟨Z1374,(R Z7029 u70 70),Z1374,Z1374⟩,Z2665,Z3773,(R (R Z5532 u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5744 u96 96) u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u44 Z1820 44),Z2999,Z4499⟩,⟨⟨Z901,Z6200,Z901,Z901⟩,(R Z2239 u108 108),Z3317,(R (R (R Z5258 u79 79) u96 96) u100 100)⟩,⟨⟨(R u88 Z1183 88),(R Z6600 u64 64),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u49 Z2527 49),Z3564,(R Z5438 u112 112)⟩,⟨⟨Z1415,(R Z7513 u92 92),Z1415,Z1415⟩,Z2752,Z3848,(R Z5572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5839,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u44 Z1836 44),(R Z3047 u127 127),(R Z4584 u100 100)⟩,⟨⟨Z967,Z6352,Z967,Z967⟩,(R u109 Z2314 109),Z3357,(R Z5295 u79 79)⟩,⟨⟨(R u29 Z1266 29),Z6704,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u49 Z2576 49),Z3619,(R (R Z5468 u100 100) u112 112)⟩,⟨⟨(R u93 Z1486 93),(R Z7565 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u103 Z2819 103),Z3882,(R Z5611 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5668 u100 100),Z35,Z35⟩,⟨(R u93 Z1535 93),Z7789,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u88 Z2884 88),(R Z4270 u96 96)⟩,⟨⟨Z531,(R Z5974 u68 68),Z531,Z531⟩,(R u45 Z2084 45),(R (R Z3101 u92 92) u108 108),(R (R Z5203 u79 79) u112 112)⟩,⟨⟨Z1005,Z6432,Z1005,Z1005⟩,(R u45 Z2386 45),Z3454,(R Z5347 u112 112)⟩,⟨⟨Z1353,(R (R Z6840 u68 68) u104 104),Z1353,Z1353⟩,Z2626,Z3735,Z5514⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5714 u96 96) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1736,Z2984,Z4413⟩,⟨⟨Z830,(R Z6052 u70 70),Z830,Z830⟩,(R Z2188 u108 108),Z3208,(R Z5231 u79 79)⟩,⟨⟨Z1105,(R Z6540 u104 104),Z1105,Z1105⟩,(R u113 Z2510 113),Z3503,(R Z5409 u112 112)⟩,⟨⟨(R Z1383 u31 31),(R Z7207 u104 104),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R Z2677 u100 100),Z3797,(R Z5539 u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z5750 u96 96),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,Z1824,(R u63 Z3011 63),(R Z4525 u96 96)⟩,⟨⟨Z908,(R Z6232 u64 64),Z908,Z908⟩,(R u44 Z2245 44),Z3323,(R (R Z5264 u79 79) u96 96)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z6628 u64 64) u104 104),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u49 Z2532 49),Z3582,Z5448⟩,⟨⟨Z1422,(R Z7523 u104 104),Z1422,Z1422⟩,(R u102 Z2774 102),Z3857,(R Z5577 u112 112)⟩⟩,⟨⟨⟨(R u14 Z465 14),(R Z5844 u112 112),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u102 Z1967 102),(R Z3051 u127 127),(R Z4655 u112 112)⟩,⟨⟨Z979,Z6366,Z979,Z979⟩,(R u109 Z2320 109),Z3375,(R Z5300 u79 79)⟩,⟨⟨(R u93 Z1287 93),(R Z6766 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2586 49),Z3639,Z5488⟩,⟨⟨(R u93 Z1493 93),(R (R Z7611 u64 64) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2835 u127 127),Z3886,(R Z5615 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1502 29),(R (R Z7704 u64 64) u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2852,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨(R Z483 u12 12),(R Z5853 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u102 (R (R Z1975 u70 70) u101 101) 102),(R u44 Z3060 44),Z4666⟩,⟨⟨Z986,Z6384,Z986,Z986⟩,(R u45 Z2332 45),Z3412,(R Z5307 u79 79)⟩,⟨⟨Z1310,(R (R Z6798 u68 68) u104 104),Z1310,Z1310⟩,(R u49 Z2591 49),Z3649,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z7846,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,Z2946,Z4298⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5988 u68 68) u92 92),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z2136,(R u109 (R u93 Z3150 93) 109),(R Z5216 u79 79)⟩,⟨⟨(R u88 Z1028 88),(R Z6496 u92 92),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R (R Z2459 u16 16) u64 64),Z3462,(R (R Z5363 u96 96) u100 100)⟩,⟨⟨Z1358,(R (R Z6857 u68 68) u104 104),Z1358,Z1358⟩,Z2650,Z3759,Z5519⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5735 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1786 u39 39),Z2990,Z4442⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6128 u71 71) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2209,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z5240 u79 79)⟩,⟨⟨(R Z1146 u70 70),(R Z6568 u64 64),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u113 Z2519 113),Z3527,Z5425⟩,⟨⟨(R Z1407 u92 92),(R (R Z7352 u64 64) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2688 49),Z3825,(R Z5548 u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5776 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u44 Z1829 44),Z3028,(R Z4562 u100 100)⟩,⟨⟨Z932,Z6260,Z932,Z932⟩,(R u44 Z2254 44),Z3328,(R (R (R Z5272 u79 79) u100 100) u112 112)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z6672 u64 64),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R u113 Z2553 113),Z3594,(R Z5458 u96 96)⟩,⟨⟨(R Z1437 u12 12),(R Z7543 u104 104),(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2787,Z3874,Z5595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5645 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7731 u64 64) u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u88 Z2870 88),(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u76 Z500 76),Z5858,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R u103 (R (R Z2026 u71 71) u101 101) 103) u104 104),Z3067,Z4685⟩,⟨⟨Z992,(R Z6400 u64 64),Z992,Z992⟩,(R u45 (R u14 Z2339 14) 45),Z3418,Z5320⟩,⟨⟨Z1317,(R Z6809 u68 68),Z1317,Z1317⟩,(R u113 Z2605 113),Z3690,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5698 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u49 (R u1 Z1678 1) 49),Z2962,(R Z4329 u100 100)⟩,⟨⟨(R u14 Z688 14),(R Z6008 u68 68),(R u14 Z688 14),(R u14 Z688 14)⟩,Z2171,(R (R Z3181 u61 61) u64 64),(R Z5222 u79 79)⟩,⟨⟨(R u29 Z1050 29),(R Z6516 u92 92),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u49 Z2494 49),Z3489,(R Z5376 u100 100)⟩,⟨⟨Z1368,(R (R Z6882 u64 64) u68 68),Z1368,Z1368⟩,Z2654,Z3767,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5740 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u103 Z1808 103),Z2995,Z4462⟩,⟨⟨Z883,Z6180,Z883,Z883⟩,(R Z2236 u108 108),(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z5252 u79 79)⟩,⟨⟨Z1167,Z6588,Z1167,Z1167⟩,(R u49 Z2524 49),Z3538,(R Z5433 u100 100)⟩,⟨⟨(R Z1411 u92 92),(R Z7493 u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2734,Z3830,Z5568⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5784 u100 100),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u44 Z1833 44),Z3035,(R Z4574 u100 100)⟩,⟨⟨Z954,Z6288,Z954,Z954⟩,(R u45 Z2297 45),Z3351,(R Z5292 u79 79)⟩,⟨⟨(R u29 Z1255 29),Z6692,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2557 113),Z3615,(R Z5462 u96 96)⟩,⟨⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z7559,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u63 Z2805 63),Z3879,(R (R Z5603 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5661 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7747 u64 64) u104 104),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2877,Z4258⟩,⟨⟨Z524,Z5869,Z524,Z524⟩,(R (R Z2051 u38 38) u39 39),Z3080,Z4722⟩,⟨⟨Z999,Z6416,Z999,Z999⟩,Z2382,Z3430,Z5338⟩,⟨⟨Z1327,(R (R Z6836 u68 68) u92 92),Z1327,Z1327⟩,(R u113 Z2615 113),Z3729,Z5509⟩⟩,⟨⟨⟨Z88,(R (R Z5711 u96 96) u100 100),Z88,Z88⟩,Z1712,Z2976,Z4361⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z6024 u68 68),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,(R Z2184 u108 108),Z3200,(R Z5228 u79 79)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6530 u64 64) u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2506 113),Z3498,Z5397⟩,⟨⟨Z1375,(R (R Z7087 u71 71) u104 104),Z1375,Z1375⟩,Z2669,Z3774,(R Z5535 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5745 u96 96) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1821,(R u63 Z3005 63),Z4506⟩,⟨⟨Z905,Z6212,Z905,Z905⟩,(R Z2240 u108 108),Z3319,(R (R Z5261 u79 79) u96 96)⟩,⟨⟨(R Z1200 u71 71),(R Z6608 u104 104),(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u49 Z2528 49),Z3566,Z5441⟩,⟨⟨Z1417,(R (R Z7514 u92 92) u104 104),Z1417,Z1417⟩,(R u102 Z2763 102),Z3849,Z5573⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5840,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1837,(R Z3048 u127 127),Z4649⟩,⟨⟨Z970,(R Z6358 u92 92),Z970,Z970⟩,(R u109 Z2316 109),Z3359,(R Z5296 u79 79)⟩,⟨⟨(R u29 Z1267 29),(R Z6708 u64 64),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2577 49),Z3620,(R Z5469 u100 100)⟩,⟨⟨(R u93 Z1488 93),(R Z7582 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u103 Z2823 103),Z3883,(R (R Z5612 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5669 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1590 93),(R Z7810 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2895 49),(R Z4274 u100 100)⟩,⟨⟨(R Z536 u12 12),(R Z5976 u68 68),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u109 Z2110 109),(R (R Z3102 u92 92) u108 108),(R Z5208 u79 79)⟩,⟨⟨Z1009,Z6436,Z1009,Z1009⟩,(R u63 (R u45 Z2394 45) 63),Z3455,(R Z5353 u100 100)⟩,⟨⟨(R Z1354 u92 92),(R Z6842 u68 68),(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2628,Z3739,Z5515⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5715 u96 96) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u102 Z1755 102),Z2985,Z4422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6060 u70 70) u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2189,Z3209,(R Z5232 u79 79)⟩,⟨⟨Z1114,Z6548,Z1114,Z1114⟩,(R u113 Z2512 113),Z3505,(R Z5410 u112 112)⟩,⟨⟨(R Z1386 u31 31),(R Z7216 u92 92),(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R Z2678 u100 100),Z3799,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5768 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1825,(R u63 Z3012 63),(R Z4531 u96 96)⟩,⟨⟨Z920,Z6240,Z920,Z920⟩,(R u44 Z2247 44),Z3324,(R (R Z5265 u79 79) u96 96)⟩,⟨⟨(R u88 Z1234 88),Z6656,(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u113 Z2549 113),Z3585,(R Z5449 u112 112)⟩,⟨⟨Z1424,(R Z7531 u104 104),Z1424,Z1424⟩,(R u102 Z2776 102),Z3861,(R Z5579 u112 112)⟩⟩,⟨⟨⟨(R u14 Z466 14),(R Z5845 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R u102 (R Z1971 u101 101) 102) u104 104),Z3052,Z4657⟩,⟨⟨Z980,Z6368,Z980,Z980⟩,(R u109 Z2321 109),Z3380,(R Z5301 u79 79)⟩,⟨⟨(R u93 Z1292 93),(R Z6770 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2587 49),Z3641,(R Z5489 u112 112)⟩,⟨⟨(R u93 Z1495 93),(R Z7622 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2840,Z3947,Z5634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z7711 u64 64) u92 92) u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4216 u79 79) u100 100)⟩,⟨⟨(R u76 Z488 76),(R Z5854 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u103 Z2020 103),Z3061,(R Z4675 u112 112)⟩,⟨⟨Z988,Z6388,Z988,Z988⟩,(R u45 (R u14 Z2333 14) 45),Z3413,(R Z5308 u79 79)⟩,⟨⟨Z1311,(R Z6800 u68 68),Z1311,Z1311⟩,(R u113 Z2602 113),Z3651,Z5495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z7848 u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,Z2953,Z4302⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R Z5992 u68 68),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,(R u44 Z2150 44),(R u109 (R u93 Z3151 93) 109),(R (R Z5217 u79 79) u112 112)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6500 u92 92),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u49 Z2490 49),Z3463,(R Z5367 u96 96)⟩,⟨⟨(R Z1359 u92 92),(R (R (R Z6862 u64 64) u68 68) u104 104),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2651,Z3762,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5736 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1787 u39 39),Z2991,(R Z4449 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6136 u71 71),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2229,Z3301,(R (R Z5242 u79 79) u112 112)⟩,⟨⟨Z1148,(R Z6572 u104 104),Z1148,Z1148⟩,(R u113 Z2521 113),Z3528,(R Z5426 u112 112)⟩,⟨⟨(R Z1408 u92 92),(R (R Z7376 u64 64) u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2708 113),Z3826,(R Z5549 u100 100)⟩⟩,⟨⟨⟨Z314,(R Z5777 u100 100),Z314,Z314⟩,Z1830,Z3029,(R Z4565 u100 100)⟩,⟨⟨Z934,Z6272,Z934,Z934⟩,(R u44 Z2259 44),Z3335,(R (R Z5273 u79 79) u100 100)⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z6676,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R u113 Z2554 113),Z3596,(R (R Z5459 u96 96) u112 112)⟩,⟨⟨(R Z1438 u12 12),(R Z7544 u104 104),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R u63 Z2789 63),Z3875,(R (R Z5598 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5653 u96 96) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1507 29),(R Z7733 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2871,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R u76 Z501 76),Z5860,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R u103 (R (R Z2027 u71 71) u101 101) 103) u104 104),(R u44 Z3068 44),Z4686⟩,⟨⟨Z993,(R Z6406 u92 92),Z993,Z993⟩,(R u109 (R u102 Z2360 102) 109),Z3422,(R Z5322 u112 112)⟩,⟨⟨Z1321,(R Z6812 u68 68),Z1321,Z1321⟩,(R u113 Z2612 113),Z3691,(R Z5500 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5699 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2964,(R Z4332 u100 100)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z6012 u68 68),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z2180,(R (R Z3182 u61 61) u64 64),(R Z5223 u79 79)⟩,⟨⟨(R u29 Z1051 29),(R Z6520 u92 92),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u49 Z2496 49),Z3493,(R (R Z5377 u100 100) u112 112)⟩,⟨⟨Z1369,(R (R Z6970 u64 64) u70 70),Z1369,Z1369⟩,Z2659,Z3769,Z5529⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5741 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u103 Z1809 103),Z2997,(R Z4474 u100 100)⟩,⟨⟨Z894,Z6184,Z894,Z894⟩,(R Z2237 u108 108),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z6592,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u49 Z2525 49),Z3540,Z5436⟩,⟨⟨Z1412,Z7495,Z1412,Z1412⟩,Z2743,Z3843,Z5569⟩⟩,⟨⟨⟨Z406,(R Z5786 u100 100),Z406,Z406⟩,Z1834,Z3045,(R Z4581 u100 100)⟩,⟨⟨Z959,(R Z6292 u64 64),Z959,Z959⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3352,(R (R Z5293 u79 79) u112 112)⟩,⟨⟨(R u29 Z1260 29),Z6696,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2558 113),Z3617,(R Z5466 u100 100)⟩,⟨⟨(R u93 Z1484 93),(R Z7560 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2810 u39 39),Z3880,(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5666 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1531 93),Z7761,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u88 Z2879 88),Z4262⟩,⟨⟨Z525,(R (R Z5960 u68 68) u71 71),Z525,Z525⟩,(R (R (R Z2053 u8 8) u38 38) u39 39),Z3083,(R Z5194 u79 79)⟩,⟨⟨Z1003,(R Z6420 u104 104),Z1003,Z1003⟩,(R u45 Z2383 45),Z3451,Z5340⟩,⟨⟨Z1328,(R (R (R Z6838 u64 64) u68 68) u92 92),Z1328,Z1328⟩,(R u113 Z2616 113),Z3730,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5712 u96 96) u100 100) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1734 u38 38),Z2979,Z4369⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z6028 u64 64) u68 68),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,(R Z2185 u108 108),Z3205,(R Z5229 u79 79)⟩,⟨⟨Z1095,(R (R Z6532 u64 64) u92 92),Z1095,Z1095⟩,(R u113 Z2507 113),Z3500,(R Z5398 u112 112)⟩,⟨⟨Z1376,(R (R (R Z7127 u64 64) u71 71) u92 92),Z1376,Z1376⟩,(R Z2675 u100 100),Z3793,(R Z5536 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5747 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1822,(R u63 Z3006 63),(R (R Z4513 u96 96) u100 100)⟩,⟨⟨Z906,Z6224,Z906,Z906⟩,Z2241,Z3320,(R (R Z5262 u79 79) u96 96)⟩,⟨⟨(R u88 Z1228 88),(R Z6612 u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u49 Z2530 49),Z3575,(R Z5444 u100 100)⟩,⟨⟨Z1418,(R Z7516 u92 92),Z1418,Z1418⟩,(R u102 Z2768 102),Z3854,Z5574⟩⟩,⟨⟨⟨Z455,Z5841,Z455,Z455⟩,(R u44 Z1838 44),Z3049,Z4650⟩,⟨⟨Z971,(R Z6360 u92 92),Z971,Z971⟩,(R u109 Z2317 109),Z3372,(R (R Z5298 u79 79) u112 112)⟩,⟨⟨Z1278,(R Z6712 u64 64),Z1278,Z1278⟩,(R u49 Z2578 49),Z3632,(R Z5470 u100 100)⟩,⟨⟨(R u93 Z1489 93),(R Z7585 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u103 Z2829 103),Z3884,(R Z5613 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5670 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z7816 u64 64) u104 104),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R u113 Z2921 113),Z4290⟩,⟨⟨(R u76 Z541 76),(R Z5978 u68 68),(R u76 Z541 76),(R u76 Z541 76)⟩,(R u109 Z2115 109),(R (R Z3103 u92 92) u108 108),(R (R Z5211 u79 79) u96 96)⟩,⟨⟨(R Z1012 u24 24),Z6440,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u45 Z2395 45),Z3456,Z5357⟩,⟨⟨(R Z1355 u92 92),(R (R Z6847 u64 64) u68 68),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2646,Z3741,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5732 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u102 Z1756 102),Z2987,(R Z4429 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6080 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u44 Z2197 44),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5233 u79 79)⟩,⟨⟨(R Z1116 u24 24),Z6552,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2514 113),Z3506,Z5418⟩,⟨⟨Z1401,Z7285,Z1401,Z1401⟩,(R Z2679 u100 100),Z3800,(R Z5544 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u101 101),(R Z5770 u100 100),(R (R (R Z244 u70 70) u71 71) u101 101),(R (R (R Z244 u70 70) u71 71) u101 101)⟩,(R u44 Z1826 44),(R u63 Z3016 63),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨Z924,Z6244,Z924,Z924⟩,(R u44 Z2248 44),Z3325,(R (R Z5266 u79 79) u96 96)⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z6660,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,(R u113 Z2550 113),Z3586,Z5452⟩,⟨⟨Z1426,(R Z7540 u104 104),Z1426,Z1426⟩,(R u102 Z2777 102),Z3866,Z5584⟩⟩,⟨⟨⟨(R u14 Z476 14),Z5847,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R u102 (R (R Z1972 u70 70) u101 101) 102) u104 104),Z3054,Z4661⟩,⟨⟨Z982,(R Z6370 u104 104),Z982,Z982⟩,(R u109 Z2323 109),Z3382,(R (R Z5303 u79 79) u112 112)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6778 u64 64) u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2588 49),Z3642,Z5490⟩,⟨⟨(R u93 Z1498 93),Z7625,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2841,(R Z4190 u79 79),Z5635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5643 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1504 29),(R Z7725 u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2864 u24 24) u64 64),(R Z4226 u79 79)⟩,⟨⟨(R u76 Z489 76),(R Z5855 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R u44 Z3062 44),Z4677⟩,⟨⟨Z989,Z6392,Z989,Z989⟩,(R u45 Z2335 45),Z3415,(R Z5310 u79 79)⟩,⟨⟨Z1315,(R (R Z6805 u64 64) u68 68),Z1315,Z1315⟩,(R u113 Z2603 113),Z3663,Z5496⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5693 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u49 (R u1 Z1669 1) 49),Z2958,Z4306⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5996 u68 68),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u44 Z2151 44),Z3158,(R Z5218 u79 79)⟩,⟨⟨Z1042,(R (R Z6504 u92 92) u104 104),Z1042,Z1042⟩,(R u49 Z2492 49),Z3465,(R (R Z5368 u96 96) u112 112)⟩,⟨⟨Z1360,(R (R Z6873 u64 64) u68 68),Z1360,Z1360⟩,Z2652,Z3763,Z5525⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5738 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1788 u39 39),Z2993,(R Z4450 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6148 u71 71),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2232,(R (R Z3311 u112 112) u127 127),(R Z5243 u79 79)⟩,⟨⟨Z1160,Z6580,Z1160,Z1160⟩,Z2522,Z3531,Z5429⟩,⟨⟨(R Z1409 u92 92),Z7390,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2720 113),Z3827,Z5566⟩⟩,⟨⟨⟨Z317,(R (R Z5781 u100 100) u112 112),Z317,Z317⟩,Z1831,Z3033,(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z936,Z6276,Z936,Z936⟩,(R u44 (R Z2266 u12 12) 44),Z3337,(R (R Z5274 u79 79) u100 100)⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z6680,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,(R u113 Z2555 113),Z3613,(R Z5460 u96 96)⟩,⟨⟨(R Z1439 u12 12),(R (R Z7545 u64 64) u104 104),(R Z1439 u12 12),(R Z1439 u12 12)⟩,(R u63 Z2796 63),Z3877,(R Z5601 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5656 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7735,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u88 Z2873 88),Z4254⟩,⟨⟨(R Z510 u78 78),(R Z5863 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u103 (R (R Z2029 u71 71) u101 101) 103),(R u44 Z3072 44),(R Z4693 u112 112)⟩,⟨⟨Z997,(R Z6408 u92 92),Z997,Z997⟩,(R u109 Z2361 109),Z3424,Z5325⟩,⟨⟨Z1322,(R (R Z6817 u64 64) u68 68),Z1322,Z1322⟩,(R u113 Z2613 113),Z3725,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5700 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2965,(R Z4349 u112 112)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6016 u68 68),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z2182,Z3195,(R (R Z5224 u79 79) u96 96)⟩,⟨⟨Z1065,(R Z6524 u92 92),Z1065,Z1065⟩,(R u49 Z2498 49),Z3495,(R Z5379 u100 100)⟩,⟨⟨Z1370,(R (R (R Z6991 u64 64) u70 70) u92 92),Z1370,Z1370⟩,Z2663,Z3771,Z5530⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5743 u96 96) u112 112),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R Z1815 u100 100),Z2998,Z4486⟩,⟨⟨Z900,(R Z6192 u92 92),Z900,Z900⟩,(R Z2238 u108 108),(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z5255 u79 79)⟩,⟨⟨(R u88 Z1181 88),Z6596,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2526 49),Z3559,Z5437⟩,⟨⟨Z1414,(R Z7500 u64 64),Z1414,Z1414⟩,Z2749,Z3847,Z5570⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5838 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u44 Z1835 44),(R Z3046 u127 127),(R Z4582 u100 100)⟩,⟨⟨Z960,Z6350,Z960,Z960⟩,(R u109 Z2313 109),Z3355,(R Z5294 u79 79)⟩,⟨⟨(R u29 Z1261 29),(R Z6700 u64 64),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2575,Z3618,(R Z5467 u100 100)⟩,⟨⟨(R u93 Z1485 93),(R Z7563 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u103 Z2816 103),Z3881,(R Z5610 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5667 u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1533 93),(R (R Z7775 u64 64) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u88 Z2881 88),Z4266⟩,⟨⟨Z529,(R Z5968 u68 68),Z529,Z529⟩,(R (R (R Z2054 u8 8) u38 38) u39 39),Z3089,(R Z5202 u79 79)⟩,⟨⟨Z1004,Z6428,Z1004,Z1004⟩,(R u63 (R u45 Z2385 45) 63),Z3452,(R Z5342 u100 100)⟩,⟨⟨Z1330,(R Z6839 u68 68),Z1330,Z1330⟩,(R u113 Z2617 113),Z3732,(R Z5511 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5713 u96 96) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1735 u38 38),Z2983,Z4397⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z6036 u70 70),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,(R Z2186 u108 108),Z3207,(R (R Z5230 u79 79) u112 112)⟩,⟨⟨Z1101,Z6536,Z1101,Z1101⟩,(R u113 Z2508 113),Z3501,(R Z5408 u112 112)⟩,⟨⟨Z1380,(R Z7165 u71 71),Z1380,Z1380⟩,Z2676,Z3794,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5748 u96 96),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R u44 Z1823 44),Z3009,(R (R Z4516 u96 96) u100 100)⟩,⟨⟨Z907,Z6228,Z907,Z907⟩,(R u44 Z2243 44),Z3321,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z6620 u104 104),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u49 Z2531 49),Z3581,Z5447⟩,⟨⟨Z1420,(R (R Z7521 u64 64) u92 92),Z1420,Z1420⟩,(R u102 Z2772 102),Z3855,Z5575⟩⟩,⟨⟨⟨Z459,(R Z5843 u112 112),Z459,Z459⟩,(R (R Z1894 u38 38) u39 39),(R Z3050 u127 127),(R Z4654 u112 112)⟩,⟨⟨Z972,Z6364,Z972,Z972⟩,(R u109 Z2318 109),Z3373,(R Z5299 u79 79)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6753 u68 68) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2579 49),Z3633,(R Z5471 u100 100)⟩,⟨⟨(R u93 Z1492 93),(R (R Z7587 u64 64) u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u103 Z2832 103),Z3885,(R Z5614 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5688 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z7835,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u113 Z2933 113),(R Z4293 u112 112)⟩,⟨⟨(R u76 Z546 76),(R Z5980 u68 68),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u109 Z2116 109),(R (R Z3104 u92 92) u108 108),(R (R Z5212 u79 79) u100 100)⟩,⟨⟨(R u88 Z1016 88),Z6444,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u63 (R u45 Z2398 45) 63),Z3458,(R Z5358 u112 112)⟩,⟨⟨(R Z1356 u92 92),(R (R Z6848 u68 68) u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2647,Z3756,Z5517⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5733 u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1762 u100 100),Z2988,(R Z4430 u100 100)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6084 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u44 Z2198 44),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5236 u79 79) u96 96)⟩,⟨⟨(R Z1117 u24 24),Z6560,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2515 113),Z3509,(R Z5421 u100 100)⟩,⟨⟨Z1404,(R Z7312 u104 104),Z1404,Z1404⟩,(R Z2680 u100 100),Z3820,(R Z5545 u100 100)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z5772 u100 100),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u44 Z1827 44),(R u63 Z3018 63),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z927,(R Z6252 u92 92),Z927,Z927⟩,(R u44 Z2250 44),Z3326,(R (R Z5270 u79 79) u100 100)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z6664,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u113 Z2551 113),Z3589,(R (R Z5454 u96 96) u100 100)⟩,⟨⟨Z1428,(R Z7541 u104 104),Z1428,Z1428⟩,(R u102 Z2780 102),Z3868,(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u14 Z477 14),Z5848,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R u102 (R (R Z1973 u70 70) u101 101) 102) u104 104),(R u44 Z3055 44),Z4662⟩,⟨⟨Z983,(R Z6372 u104 104),Z983,Z983⟩,(R u109 Z2324 109),Z3385,(R (R Z5304 u79 79) u112 112)⟩,⟨⟨Z1307,(R Z6793 u68 68),Z1307,Z1307⟩,(R u49 Z2589 49),Z3645,Z5491⟩,⟨⟨(R u93 Z1499 93),(R Z7626 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2843,(R Z4197 u79 79),Z5636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18268 ok18268)
