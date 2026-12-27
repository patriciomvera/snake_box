import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 17181491270) (lf 57349)) (node (lf 8412526040113556504708) (lf 6641539514444890226704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8265105211006091182126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 747672310840082440) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 3383707) (lf 140751447720016) (lf 1122313)) (node (lf 846771849111306380) (lf 7896125277042280857616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5033746447) (lf 1008918473160097864) (lf 5033746447) (lf 5033746447)) (node (lf 17248886993) (lf 1153035863212032012) (lf 17248886993) (lf 17248886993))) (node (node (lf 6420178585566483398790) (lf 1008893184392323102) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 936830092259754004) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 107214463893556) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 810742495758942252) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 114359611818040) (lf 17248821469) (lf 17248821469)) (node (lf 3359007) (lf 891802892078989348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3359067) (lf 17181818990) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7822176171160722800656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 918833285130944564) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 7305793433487435923464) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 774708755769425936) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 8264898036627138740254) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388905489) (lf 9298167937122211463254) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 9529917454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 107213658587176) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220161174) (lf 783718698971414568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108003719927611542) (lf 1130531059885998102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 25636487230) (lf 10066788374) (lf 25636487230) (lf 25636487230))) (node (node (lf 19059408916) (lf 1008906383028650038) (lf 19059408916) (lf 19059408916)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 134151559610406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 127550328864824) (lf 9463472261)) (node (lf 92919941079177) (lf 7527055287578597376016) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 639588116658765836) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167489029) (lf 918823943845543952) (lf 5167489029) (lf 5167489029)) (node (lf 12282388627) (lf 7527055295275178770462) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 16980549813) (lf 936826793724870670) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371881738282) (lf 8264961092519480180776) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810587) (lf 91269867438118) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 1153030366324899862) (lf 3260675) (lf 3260675))) (node (node (lf 1843359) (lf 112163272884296) (lf 1843359) (lf 1843359)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1153030367398641702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 936857580050448454) (lf 1543626759)) (node (lf 11745452171) (lf 7822239221555506102288) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 918839882200711232) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 108861046964236) (lf 909419) (lf 909419))) (node (node (lf 17043571204107) (lf 810734798842003486) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025196665124454420) (lf 7896026205547059920926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8560036929110215540756) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087049461892) (lf 810743593928343587) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 7896161319033439420456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 15570526312) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 107763145932836) (lf 3408145) (lf 3408145))) (node (node (lf 55528894308389) (lf 963886879429279828) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 7822284274044454305838) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231)) (node (lf 3440961) (lf 16509747256) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 17181573200) (lf 286739)) (node (lf 88859811120682653817520134) (lf 7526983229984559317008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 819754093060210740) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 107761266884616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205138888510980100) (lf 3506559) (lf 1071984262045827160) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 8265096187314162008080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504246260973486094) (lf 1135023662652096584) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 140753462198480) (lf 6124985643284297842702) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 783713206245908614) (lf 1134993975838007326) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508503) (lf 9298113863140357341214) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419557713788950) (lf 1130538756333289492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585663037500) (lf 140747421188116) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782210711) (lf 954870335466537012) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 138005084799032) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 1044925280483475492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 1044942872669356088) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 6641602564839673528336) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1135006070465953844) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1153029265873731592) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 810727101253836816) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 6715389548831227346974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432081) (lf 1130493675550572552) (lf 14027432081) (lf 14027432081)) (node (lf 68727329300565) (lf 9530179598) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14026940559) (lf 963862685005709347) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558581) (lf 6715425583125804515368) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 11007123492) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249050817) (lf 10067050518) (lf 17249050817) (lf 17249050817))) (node (node (lf 1288063580368977934) (lf 918839888039215168) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 864796144030826654) (lf 1008900880974020652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1597603) (lf 1130517868967493702) (lf 1597603) (lf 1597603)) (node (lf 3506477) (lf 891803990382542886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 140753058463800) (lf 10000375941)) (node (lf 92919873962120) (lf 9297942718657935556624) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 954863182198407222) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 666609714423037964) (lf 16980484325) (lf 16980484325))) (node (node (lf 112709673787531) (lf 954870333050617872) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 1130538755527983112) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 8781713106670514438158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3556941843) (lf 94568939323436) (lf 3556941843) (lf 3556941843)) (node (lf 1548443) (lf 7896071247040891846696) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1130531060959739942) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1107967979624792086) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507280) (lf 117660831105096) (lf 123158188507280) (lf 123158188507280)) (node (lf 1614019) (lf 7822230230848925761582) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445)) (node (lf 3211577) (lf 1044926379995103270) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4765048839) (lf 3342711) (lf 1044943972181147718) (lf 4765048839)) (node (lf 24741897609229) (lf 864770298124697616) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1135012667535720512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 129751768203276) (lf 909359) (lf 909359))) (node (node (lf 25840603766799) (lf 878307491057238046) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 140747891392526) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1112522164304265398) (lf 127553281785876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371463) (lf 95668450951214) (lf 47830836371463) (lf 47830836371463)) (node (lf 532541) (lf 9298122875837170237480) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 15973179502) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 127554355527716) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 918829986596061230) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 630578718380752904) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 13154058308) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 16375513176) (lf 1204357)) (node (lf 127005338443943) (lf 9297870661063897497616) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 127552476479496) (lf 1908967) (lf 1908967))) (node (node (lf 9740205152083120300036) (lf 107214463729699) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 9298167898639304491024) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 7896161338824648720460) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 82472901722126) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 810740295393411107) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 6641602578033813061672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 10403102742) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 7305649325995941199894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237129) (lf 1008913530995081268) (lf 1237129) (lf 1237129)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1153049058962374692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 936857579513495608) (lf 2483101701)) (node (lf 57728185999399) (lf 7822194185559232315408) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153030365385375752) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 819744752043212816) (lf 1140957195) (lf 1140957195)) (node (lf 8781505959233624260750) (lf 7822194193255813709854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 137997836550152) (lf 5839167571) (lf 5839167571)) (node (lf 16980549875) (lf 17181032462) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026940553) (lf 1008913530189774888) (lf 14026940553) (lf 14026940553)) (node (lf 1405158271937331252) (lf 7822230227550390878248) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054346977352) (lf 1130512369127571492) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2105569) (lf 82469278122006) (lf 2105569) (lf 2105569))) (node (node (lf 10671546511) (lf 954870336271843392) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 1098969576328593446) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 1153030369411907652) (lf 13221666949)) (node (lf 127554691580040) (lf 7527082309176361648144) (lf 127554691580040) (lf 127554691580040)) (node (lf 12249124497688531386380) (lf 7822338321638029361206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484269) (lf 90169349013516) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552868493) (lf 1134996725959720976) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 10403020812) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8559964871516177481748) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 954857684640038947) (lf 5704687637) (lf 5704687637)) (node (lf 1564827) (lf 954855485617012776) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 13154607172) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 747687701855387684) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 138546787188803) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 819750794525327406) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 138004682096728) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 13153894456) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8781695123058330501190) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 8265006115321614434320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 17181016076) (lf 16040960233) (lf 16040960233))) (node (node (lf 25840603750407) (lf 918823944785068062) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 9298023791147809767454) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 140747420925972) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282159251) (lf 1008901980485435427) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 7084333445201925619756) (lf 8389107765) (lf 8389107765)) (node (lf 193520556769360) (lf 16510050422) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293463) (lf 17181212708) (lf 3293463) (lf 3293463))) (node (node (lf 99517145063557) (lf 1008923977362178134) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839069255) (lf 1135002771931070510) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 135253084520516) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 130857453863016) (lf 1204359)) (node (lf 127005875364007) (lf 6715371526736136437776) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 7822284277342989189172) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 891787497708126216) (lf 15638241449) (lf 15638241449))) (node (node (lf 92918464454789) (lf 734173610343907344) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852390) (lf 6715371534432717832222) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 9298167931624653324364) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 7305658328797149446158) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 864783491727163427) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642742935) (lf 7527046293573482151976) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130511268676403222) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 91269531746326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 100066497462326) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 7527136367765052981292) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 140750776483896) (lf 4630618117)) (node (lf 57727112224777) (lf 6641611572038928285712) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1044909887320686600) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020038157) (lf 878307490117713936) (lf 3020038157) (lf 3020038157)) (node (lf 92487031301390908245950482) (lf 6641611579735509680158) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 1130517864806744072) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 7674737325460087685134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 810742494416699427) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130537657895387172) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 1153029266813255702) (lf 3187075) (lf 3187075))) (node (node (lf 14966579343) (lf 1008913531800387648) (lf 14966579343) (lf 14966579343)) (node (lf 17248559295) (lf 9298113870836938735660) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 140750777180230) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 1153029267886997542) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1044942872669519940) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 9297969740255699828752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 8265096208204882935862) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 7231871351402665394188) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 774708756708950046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544182333624451366932) (lf 137998105247756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 747678905762365460) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 1008900885470511148) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 7822338313941447966760) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 13959913552) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1008918477656555596) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 8264961095818015064110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 17181925464) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 15570108472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 1044949469739286608) (lf 11208417415)) (node (lf 130303739125925) (lf 963849490866438160) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747527) (lf 8265105220901695832128) (lf 7449747527) (lf 7449747527)) (node (lf 17248936145) (lf 1153029266142167052) (lf 17248936145) (lf 17248936145))) (node (node (lf 96216999387271) (lf 954849988058832926) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098977826827436180) (lf 1008893184392626206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 1130511268542185492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510779624) (lf 1153029266679037972) (lf 16510779624) (lf 16510779624))) (node (node (lf 14429708439) (lf 864790095440904244) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 107762541953080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 1098968476816965668) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 9298077843139431333934) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1153011673687425032) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 127556637229126) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 13959364688) (lf 155655)) (node (lf 1368103) (lf 6715326490739862650896) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9298122879135705120814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139051561) (lf 8560036922513145774088) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 22541129293831) (lf 3408255) (lf 8781695128555888640080) (lf 22541129293831)) (node (lf 1062952877763674276) (lf 8265060158517142978576) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698319) (lf 1135019264605519944) (lf 7449698319) (lf 7449698319)) (node (lf 1153052362330144976) (lf 1044912086343942156) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 711647915559436422) (lf 1008893184392585246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508531) (lf 9298077834343338311710) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 1130533258775068692) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 8560226080294565445652) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 918833290969448500) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 10402594872) (lf 17248821457) (lf 17248821457)) (node (lf 3408159) (lf 8560181053094384680996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3391835) (lf 891820483057057848) (lf 1597579)) (node (lf 8486322021408760414342) (lf 8264898028930557345808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 954862082686779444) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 7674728314962298044424) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 774698305241579536) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 9297915704756752678942) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 1130480481410842632) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 918826693899681832) (lf 9731956877) (lf 9731956877)) (node (lf 1107986125593821334) (lf 7527055300772736909352) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553853078) (lf 1130537656955863062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 210014640652350) (lf 107762206408726) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 19059408908) (lf 1135007172595253302) (lf 19059408908) (lf 19059408908)) (node (lf 12819292335) (lf 918828887084433452) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 140750642962500) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 135251071254566) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 135247849783352) (lf 10000343173)) (node (lf 128104447402149) (lf 7822203192758487072784) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 8265006136212335362102) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726061) (lf 1152999579327774732) (lf 15906726061) (lf 15906726061))) (node (node (lf 5167751181) (lf 918813493921603600) (lf 5167751181) (lf 5167751181)) (node (lf 16308953267) (lf 7822203200455068467230) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1130533257969762312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 8560226076996030562318) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 864785690750451747) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 9297978760649094119464) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 3285391) (lf 936831191771381782) (lf 3285391) (lf 3285391))) (node (node (lf 1581201) (lf 116559171977288) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 8560226090190170095654) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3162487) (lf 8560226107782356140102) (lf 2617368583)) (node (lf 15772016811) (lf 7896026197850478526480) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 954868679756546112) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 114358605185036) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973579) (lf 819744752982736926) (lf 1140973579) (lf 1140973579)) (node (lf 93091568025198314593222676) (lf 8264961087021922041886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 16845488142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 810743594935025710) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 16846225512) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297))) (node (node (lf 88253503491431971867082756) (lf 963886881576763476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 7896071250339426730030) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 140754334679156) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 2097208) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 15570108504) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7822131135164449013776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 7527091336166825705524) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 108860778528776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 140753058463832) (lf 79791760605864921497911300)) (node (lf 1062952877763625100) (lf 9298113855443775946768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504262754050588686) (lf 1008923970718318664) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140753462165712) (lf 7305577264003856629774) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258007) (lf 8265105202209998159902) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104419007622332438) (lf 140754333892628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208915598835772) (lf 90170020102166) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 138005219033144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 1107975676206186532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1071964470836232248) (lf 1089541)) (node (lf 22542605918217) (lf 7084324422609508073488) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 7822338320538517733428) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 7674737322161552801800) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 810737552788455440) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 7084324430306089467934) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206673) (lf 1130494775062216712) (lf 15101206673) (lf 15101206673)) (node (lf 68727329300533) (lf 127552879132686) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731940489) (lf 963862690173468712) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 7084360464600666636328) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 16845668388) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 135249997512726) (lf 17249050849) (lf 17249050849))) (node (node (lf 157234323775510) (lf 918841539252813888) (lf 157234323775510) (lf 157234323775510)) (node (lf 1581121) (lf 1135001672419442732) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 108862053744710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 936839987327336486) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 7674737355146901635140) (lf 11074117765)) (node (lf 127554691580068) (lf 6715425569931664982032) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 963870381587365942) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 963849490866135056) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 7084360459103108497438) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 82473304375316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 107213927022636) (lf 5704425491) (lf 5704425491)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130538757541249062) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 140747555405846) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 123151745351715) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 127553751547992) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 140748629147686) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1071965570348023878) (lf 9597689991)) (node (lf 59926403964941) (lf 7527136352371890192400) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 7822338327135587500096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 130851279847436) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080514063) (lf 89620801454110) (lf 2080514063) (lf 2080514063)) (node (lf 103915996881045) (lf 7822284265248361283614) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 140754333843470) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 134150351650836) (lf 17249001717) (lf 17249001717))) (node (node (lf 47832447049751) (lf 107214061240366) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 9298167911833444024360) (lf 8389140541) (lf 8389140541)) (node (lf 123160269340830) (lf 16846274670) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277077) (lf 129753378816036) (lf 3277077) (lf 3277077))) (node (node (lf 99517413531813) (lf 1135023665269669972) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 16509747288) (lf 1335429)) (node (lf 100616656707719) (lf 6346436645261274316816) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 9297978767246163886132) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257833) (lf 134149546344456) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907719) (lf 98966985793588) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810447) (lf 6346436652957855711262) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448841) (lf 8265096220299510841420) (lf 5436448841) (lf 5436448841)) (node (lf 7986896979) (lf 90169483231246) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898505) (lf 810740302842593320) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 6715389554328785485864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 16845553686) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 738672808166719510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220745) (lf 1135006073083625524) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 11140530214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 108857557303352) (lf 4630585349)) (node (lf 57727112241161) (lf 7895981161854204739600) (lf 57727112241161) (lf 57727112241161)) (node (lf 630859) (lf 8265096207105371308084) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 936823495189987336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3020005387) (lf 864770297587589136) (lf 3020005387) (lf 3020005387)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 882790748243132424) (lf 5704933395) (lf 5704933395)) (node (lf 16443662549) (lf 882783596854050830) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 1134999476013858856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1405154423445291048) (lf 7896017203845363302440) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549291054346960968) (lf 137999715860516) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105537) (lf 1044917583901818902) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 1008911876090232867) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028284) (lf 9298077842039919706156) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 140748628885542) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 936856480538820676) (lf 13221798021)) (node (lf 127554691563656) (lf 7822230214356251344912) (lf 127554691563656) (lf 127554691563656)) (node (lf 12249124497688531337228) (lf 8265060179407863906358) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 7231862344203410636812) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1134986279256612880) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 7896017198347805163550) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 16845471756) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896983) (lf 7231862348601457147924) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981059645083369476) (lf 954857689941966892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056383) (lf 963862685005971496) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 16845930564) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 138551552344136) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 7527091332868290822190) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 138005084799064) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 13288128568) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 9003056051943247773766) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 9298023783451228373008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436432455) (lf 7896161332227578953792) (lf 5436432455) (lf 5436432455)) (node (lf 16040960209) (lf 882782497342423052) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080497671) (lf 918821190502998046) (lf 2080497671) (lf 2080497671)) (node (lf 846776247694688404) (lf 918821190503039006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254355) (lf 16845537300) (lf 65426915254355) (lf 65426915254355)) (node (lf 140753999134952) (lf 7305793440084505690132) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 499757) (lf 783720897994670124) (lf 499757) (lf 499757)) (node (lf 23623114840) (lf 16846340214) (lf 23623114840) (lf 23623114840)) (node (lf 3326231) (lf 882795691481956388) (lf 3326231) (lf 3326231))) (node (node (lf 125906229469349) (lf 1135024764781297750) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528711) (lf 7822338317239982850094) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 7231862342004387381256) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 17181474884) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 17181769832) (lf 1335431)) (node (lf 127005338427527) (lf 7084306408210998558736) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 7896071253637961613364) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 74772696727560) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 711647910458277904) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594852366) (lf 7084306415907579953182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 8265105231896812109908) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 747675609374965774) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250851340) (lf 864783498371137576) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968320663) (lf 7822194198753371848744) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 1130512368188047382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25636552814) (lf 747680005273993238) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269899) (lf 107214598111286) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 7822284272944942678060) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 11140792358) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 114355115524152) (lf 2483200005)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 140746615881736) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167521805) (lf 79169669324816) (lf 5167521805) (lf 5167521805)) (node (lf 12282405043) (lf 6715398556030482104350) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 85221278679048) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 891790797451083790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5570207763) (lf 810742501865848876) (lf 5570207763) (lf 5570207763)) (node (lf 499755) (lf 819747495990444072) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 891795195497594902) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 1135012670153392192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 8265105209906579554348) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 140754334302278) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 891803991590617126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1062957271447437380) (lf 1543577607)) (node (lf 11745468587) (lf 7084369458605781860368) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 9298113876334496874550) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 7674593209172499939340) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 783713199668355102) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 819741998432305182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486623764) (lf 1130531059214909452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 1008913530458210348) (lf 12147925125) (lf 12147925125)) (node (lf 1400987) (lf 7896125290236420390952) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 16846028880) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 9002758795676143108132) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9297978763947629002798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 15838576696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 1062963868517204048) (lf 13355901063)) (node (lf 103915460010125) (lf 1008885487811231760) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436399631) (lf 9298122889031309770816) (lf 5436399631) (lf 5436399631)) (node (lf 17248919785) (lf 7674737324360576057356) (lf 17248919785) (lf 17248919785))) (node (node (lf 96217938927759) (lf 954870333990141982) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 1134993975838048286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130512368053829652) (lf 65426915254295) (lf 65426915254295)) (node (lf 17181884648) (lf 891794095985967124) (lf 17181884648) (lf 17181884648))) (node (node (lf 12282159239) (lf 98960878764067) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 9297942734051098345516) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 138001863180344) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 140748494667812) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 6198817656675055681552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200121538) (lf 7896161322331974303790) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 129755660517446) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 286727) (lf 3359055) (lf 127557308317776) (lf 286727)) (node (lf 30239724216359) (lf 7084261372214724771856) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9298167915131978907694) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1153012773199069192) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 40133315338247) (lf 3441023) (lf 1153049061915164752) (lf 40133315338247)) (node (lf 1062944631225090188) (lf 9298077826646756917264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 963886874261880904) (lf 7449665551) (lf 7449665551)) (node (lf 140753462198504) (lf 1062926485121859596) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 783705509597364358) (lf 1008913529518686238) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 7896161313535881281566) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 1130534358286712852) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 918833285130903604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 7822230229749414133804) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1153045214564942032) (lf 16845045816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440927) (lf 9076689887159191650340) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3440987) (lf 936856480001851448) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 963869282075738164) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 882780299661443080) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 783715955024183312) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 1130484879457419272) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415253) (lf 108861181181966) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956873) (lf 954855490918711336) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220062870) (lf 8264925063722461151272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 1130538756467507222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105597) (lf 108861718052886) (lf 2105597) (lf 2105597))) (node (node (lf 156134677839884) (lf 105564055601216) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 954857684640268332) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 140754334285892) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 17181229094) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 17180590136) (lf 11074084997)) (node (lf 128104447402121) (lf 7895990169053459496976) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 6051198665889813790732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 954852740864573456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 7895990176750040891422) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 1044913185855569934) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 864783492264230952) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 1153035863883120662) (lf 3293443) (lf 3293443))) (node (node (lf 1843345) (lf 116553870278723) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 810743595270570030) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1130537660848177232) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 8707800042780114944038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3211639) (lf 8781587036667273412678) (lf 2617434119)) (node (lf 15771984011) (lf 8264961079325340647440) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 963875879145504832) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 9395961868) (lf 909415) (lf 909415))) (node (node (lf 17043571204103) (lf 864780749256523806) (lf 17043571204103) (lf 17043571204103)) (node (lf 99517816152213) (lf 9297978755151535980574) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 85221681070094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 114359142055956) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 878300895061114926) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 9298113868637915480104) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 15838961772) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 114360215797796) (lf 3490065) (lf 3490065))) (node (node (lf 88255274378863047984037892) (lf 1008922871206674467) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964839618) (lf 8265006131814288850990) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986798663) (lf 5460866824533992112136) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 108864805060676) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 15838576728) (lf 1106053)) (node (lf 100617059377319) (lf 7895918111459421437968) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 7822239241346715402292) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059530792) (lf 114358336749576) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9740205152082650513412) (lf 107213926793251) (lf 140753998102616) (lf 9740205152082650513412)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 1504262754050555918) (lf 1135024762163740744) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 140753327947984) (lf 666610816082149390) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1187857) (lf 774711505823563816) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1130493676490096662) (lf 135804116164807) (lf 135804116164807)) (node (lf 208915598770236) (lf 738672806019235862) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1237141) (lf 1008905279020367907) (lf 1237141) (lf 1237141)) (node (lf 4362592287) (lf 819749695013699628) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 140748494929956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3318163) (lf 1107993268392067128) (lf 872488965)) (node (lf 57727112241189) (lf 774698305577123856) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 7896125296833490157620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 891787498916200456) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 810727102260609040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 774706002158518302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734800) (lf 10402988040) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329169461) (lf 129751902421006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 963877533915988008) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 810740296735686696) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 137999715598372) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249050817) (lf 882787994900561942) (lf 17249050817) (lf 17249050817))) (node (node (lf 157234323775502) (lf 954868679756480547) (lf 157234323775502) (lf 157234323775502)) (node (lf 1441187619047702584) (lf 7822338316140471222316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 138001997561926) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 91265371144230) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 891820484265033796) (lf 13221601413)) (node (lf 1044928033423917192) (lf 7084360451406527102992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688531386436) (lf 1008906378532159542) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 82472767504396) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 1008885487811190800) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 810734799177547806) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 1130484879725854732) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 7231799298206673846292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941829) (lf 918828892922937388) (lf 3556941829) (lf 3556941829)) (node (lf 1564851) (lf 9298023796645367906344) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1269816) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 9003056025554968707094) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 123158389325896) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9297969756748374245422) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 138004279394392) (lf 15906676933) (lf 15906676933)) (node (lf 3309881) (lf 9003056034351061729318) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1098987168514900038) (lf 10134560903)) (node (lf 59926403915789) (lf 7822284257551779889168) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 7896125303430559924288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 86866250981406) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460773) (lf 7896071241543333707806) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 882786895388934164) (lf 16577896681) (lf 16577896681))) (node (node (lf 10256777044238822162438) (lf 918841538044854318) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 16375832692) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 134151425392676) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 963865983540854830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 78074452492296) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 129755526299716) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 2097240) (lf 1597573)) (node (lf 127005875314855) (lf 6420223621556246741008) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 864790089333997620) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 17180983304) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342520455) (lf 116561319460899) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 6420223629252828135454) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 8265105227498765598796) (lf 6510223437) (lf 6510223437)) (node (lf 7986896947) (lf 7231862345302922264590) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 810740296400142376) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 7084324435803647606824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 85222217941014) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 8560027923010472411158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10067542152) (lf 1135006070465912884) (lf 10067542152) (lf 10067542152)) (node (lf 516151) (lf 9297978762848117375020) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 107762542116932) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 107763280150566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1044943972181000248) (lf 1409392645)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 876619) (lf 9298113875234985246772) (lf 876619) (lf 876619)) (node (lf 68726792478765) (lf 8560226073697495678984) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167489035) (lf 864780748316999696) (lf 5167489035) (lf 5167489035)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 1130511267736879112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 78071231610894) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331240) (lf 8264952085320225423400) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 680011) (lf 1130533259848810532) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 7305793441184017317910) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 1008911880586788928) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028280) (lf 7896161321232462676012) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 1130537660177088582) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 8560172046994641551398) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 8560226106682844512324) (lf 7231862348606289805445)) (node (lf 1400875) (lf 7896017190651223769104) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9298077847537477845046) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 9002749775282748817420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 1135014318145765392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 85221546852364) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 8560027921910960783380) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925139) (lf 954870334929666092) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 1008898681950765096) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 13288824902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 7822239238048180518958) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 138005219033176) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 13959299128) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9076843028238220197958) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 918813493921644560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747531) (lf 8265096213702441074752) (lf 7449747531) (lf 7449747531)) (node (lf 17248936169) (lf 140746884055052) (lf 17248936169) (lf 17248936169))) (node (node (lf 3154370575) (lf 918841536971112478) (lf 3154370575) (lf 3154370575)) (node (lf 1098981675319574692) (lf 954849988058873886) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106587159) (lf 85222083723284) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753999134952) (lf 882786896731209748) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10671546503) (lf 819754099167117364) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 7822203208151649861676) (lf 8389107757) (lf 8389107757)) (node (lf 23623114832) (lf 2097307) (lf 23623114832) (lf 23623114832)) (node (lf 3375389) (lf 891802890870915108) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 1135030259721961507) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655336967) (lf 7896125293534955274286) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911047) (lf 7305649318299359805448) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 114362497499206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 135255768875116) (lf 1597575)) (node (lf 6715398561535624495238) (lf 756683907067609104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908905) (lf 1044909887320424456) (lf 1908905) (lf 1908905))) (node (node (lf 11342585993) (lf 878288798419763216) (lf 11342585993) (lf 11342585993)) (node (lf 11142328850567594819598) (lf 756691603649003550) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223377) (lf 9298122900026426048596) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 8560036925811680657422) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023080250851336) (lf 864783491928686632) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 855784546461073558) (lf 8264916056523206393896) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917328870719638) (lf 85222218203158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 7305658333195195957270) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 156134677839884) (lf 954863187500105782) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575607) (lf 7896071249239915102252) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 127554489745446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 1044949469739221048) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 7084333429808762830864) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15772246155) (lf 864791188845625398) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1153049057083326472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217707533) (lf 79169669586960) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 137997836812296) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 8560181040999756775438) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 810742495423397932) (lf 3422740499) (lf 3422740499)) (node (lf 516139) (lf 7527091329569755938856) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 11141341222) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 8560181045397803286550) (lf 3219847) (lf 3219847))) (node (node (lf 1302673) (lf 1135014321366990912) (lf 1302673) (lf 1302673)) (node (lf 140750441922748) (lf 9298122878036193493036) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 114359611883600) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 8560181054193896308774) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 140750642413636) (lf 2617319431)) (node (lf 11611234443) (lf 819734301850910736) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 9395699724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401540) (lf 783715955963707422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 7527091324072197799966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 1130537656284774412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13798700558169410289718) (lf 7305658332095684329492) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14295408773) (lf 1135001675037114412) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 8265060171711282511912) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1269848) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1153012775078117412) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 864786790799114286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 15972810808) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 1071971067906162768) (lf 13356032135)) (node (lf 130304812884133) (lf 1134986279256653840) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747471) (lf 9298167925027583557696) (lf 7449747471) (lf 7449747471)) (node (lf 15906709713) (lf 891789697939456012) (lf 15906709713) (lf 15906709713))) (node (node (lf 96217938911371) (lf 963859941058854942) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 7822338308443889827870) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003847) (lf 1130517865612050452) (lf 65426781003847) (lf 65426781003847)) (node (lf 17181868264) (lf 8560181044298291658772) (lf 17181868264) (lf 17181868264))) (node (node (lf 14429642887) (lf 98966985834548) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 6715425585324827770924) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 108862053597240) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 8781532974780047196196) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 6346391609265000529936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661100425350) (lf 8265096203806836424750) (lf 117661100425350) (lf 117661100425350)) (node (lf 15503777959) (lf 747672308692598792) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 130855172161606) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3408207) (lf 129756331606096) (lf 548871)) (node (lf 88859811084653856798556166) (lf 711647910793822224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760168) (lf 9127264264) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 40134926016521) (lf 3473791) (lf 1153056758496673872) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 7896161305839299887120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1504262754050588742) (lf 1008922871206674504) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 130857723298000) (lf 140746884317196) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 783713206245908618) (lf 1134996726899245086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508519) (lf 8265096195010743402526) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617969311018801217558) (lf 1130537656821645332) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208915598835820) (lf 1044916484390453268) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 118208171532423) (lf 954862087988478004) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 138004279394360) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 1153030367264423972) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3473755) (lf 107758045659192) (lf 1597587)) (node (lf 1384489) (lf 6420241635954756255760) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 1008905279020531764) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 8560172030501967134728) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 878297594512916496) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 6641602572536254922782) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206733) (lf 1130485978969063432) (lf 15101206733) (lf 15101206733)) (node (lf 68727329415221) (lf 114358739402766) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059465) (lf 954870334661230632) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 9297942731852075089960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 747687708499165220) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050849) (lf 114359276273686) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302559) (lf 107215269199936) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 963864884029227052) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 936857584546742342) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 882796790993584166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 1099005860212703288) (lf 13221568645)) (node (lf 128104447385737) (lf 8264925050528321617936) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 918834384642572342) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 81373255860236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743115) (lf 954842291477438480) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 8264925058224903012382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 1130537656016338952) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443416757) (lf 1062927584633487374) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 7822284270745919422504) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 137999850078246) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 1044917583902081046) (lf 3326211) (lf 3326211))) (node (node (lf 1843393) (lf 116561319460936) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 7527082325669036064814) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1130538760359821392) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 1153035864956862502) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1153035867104346182) (lf 4764917767)) (node (lf 1417261) (lf 9297978747454954586128) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1008911876090298432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 127552744914956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 864777994370547742) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573477) (lf 864777994706092062) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 1130531059349127182) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 9932832788) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836371475) (lf 864786796906020910) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 8265105207707556298792) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 16846258284) (lf 15101321375) (lf 15101321375)) (node (lf 3522833) (lf 11006574628) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414891845003001860) (lf 1008922875703066708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954875284410613892) (lf 9298023799943902789678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 114362363281476) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 15972810840) (lf 1138821)) (node (lf 96218610196615) (lf 8264852992934283558928) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353596925313064) (lf 9127526408) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 9740205152083120300038) (lf 94568939282476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 25841409253391) (lf 9298122862643030704144) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262753647902734) (lf 1135030259721961544) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986913395) (lf 8559955861018387841038) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 9298167906335885885470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 7231862349700968775702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659209) (lf 1008905283517022260) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 7527091331768779194412) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 9003056033251550101540) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 140750642249784) (lf 1409359877)) (node (lf 31338833174537) (lf 7527046280379342618640) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 8265060178308352278580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 8560181037701221892104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 878300893047848976) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 7527046288075924013086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 16845438984) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 135249460641806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026940557) (lf 1008898686447255592) (lf 14026940557) (lf 14026940557)) (node (lf 35737953542185) (lf 7527082322370501181480) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549287205854937160) (lf 891802896575283236) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304224555201) (lf 891795194289520662) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1288063580368977934) (lf 954868685058244672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 7896125292435443646508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1044926379994841126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 8560181070686570725444) (lf 11074183301)) (node (lf 1044928033423917192) (lf 810727102596153360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12248998395249496195084) (lf 1135007169977581622) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484301) (lf 7674521151578461880332) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 738675560435449868) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 7305586274501646270484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425477) (lf 918841537910636588) (lf 5704425477) (lf 5704425477)) (node (lf 1564843) (lf 918826688061177896) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 2056248) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 138549404860488) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 138004547862616) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 1153049059096592422) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 140750776631366) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 7896071233846752313360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 135249326424076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080497675) (lf 107212987498526) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460757) (lf 8265006123018195828766) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653250196) (lf 1130494775867523092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001705) (lf 891794094777892884) (lf 17249001705) (lf 17249001705))) (node (node (lf 10671546515) (lf 954858789453594670) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 6715398563727063498796) (lf 499765) (lf 499765)) (node (lf 193520556769360) (lf 16846323828) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277079) (lf 135250937036836) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 1008923970718318627) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1008901980485648430) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 130855037943876) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 129757942218856) (lf 1138823)) (node (lf 100617059360903) (lf 6641584550441164013584) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 7527136372163099492404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 882780298319167496) (lf 1908965) (lf 1908965))) (node (node (lf 9731907717) (lf 116559171977283) (lf 9731907717) (lf 9731907717)) (node (lf 11142112669538808283150) (lf 6641584558137745408030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436448785) (lf 9298122895628379537484) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 91268994875406) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 819747502097350696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 774711499716657192) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 137998776074262) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513899808129212) (lf 9076536757075279380502) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 864791194952532022) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 864785691287486508) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138001863344196) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 108862791794726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1098987168514752568) (lf 2483134469)) (node (lf 57728185999397) (lf 9297933711458680799248) (lf 57728185999397) (lf 57728185999397)) (node (lf 614411) (lf 8265105214304626065460) (lf 614411) (lf 614411)) (node (lf 68726792429645) (lf 1153035862943596552) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140957189) (lf 864770297789153296) (lf 1140957189) (lf 1140957189)) (node (lf 7717969971) (lf 9297933719155262193694) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 140747018272782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937314856) (lf 9297969753449839362088) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 23220338762) (lf 1130534359360454692) (lf 23220338762) (lf 23220338762)) (node (lf 3162371) (lf 8560172038198548529174) (lf 3162371) (lf 3162371))) (node (node (lf 12819095695) (lf 1008911876090257472) (lf 12819095695) (lf 12819095695)) (node (lf 175926223011896) (lf 8265096202707324796972) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852630117) (lf 1130538759688732742) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 9076680881059448520742) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1153035866970128452) (lf 1105927)) (node (lf 3154485291) (lf 8264952072126085890064) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 7896161326730020814902) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 91268860657676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 756694358199435294) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063486623812) (lf 85221547114508) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 91269397528596) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 1008900880973791267) (lf 14295408787) (lf 14295408787)) (node (lf 1466523) (lf 1134999473396187176) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 16845946950) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 747687704002871332) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 963882476215304227) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 7896026214343152943150) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 17181139032) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 720952) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 1153049061244076102) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 954842291477479440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436432399) (lf 9298113881832055013440) (lf 5436432399) (lf 5436432399)) (node (lf 16040927441) (lf 882782498684698636) (lf 16040927441) (lf 16040927441))) (node (node (lf 96216999387275) (lf 954852741804097566) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675319574676) (lf 963857187447832606) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 137998641856532) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181884660) (lf 8560172037099036901396) (lf 17181884660) (lf 17181884660))) (node (node (lf 12282224791) (lf 864790088797028387) (lf 12282224791) (lf 12282224791)) (node (lf 1024061) (lf 7895990184446622285868) (lf 1024061) (lf 1024061)) (node (lf 193520556769360) (lf 2097403) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 90165859516452) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 1135030262339436640) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 738665111585325064) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 13288276038) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 17181802604) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7527028265980833103888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 9298023803242437673012) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 140746615619592) (lf 7449976939) (lf 7449976939))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 7527028273677414498334) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 9298167936022699835476) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8781397854696597929998) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250834952) (lf 92369916067880) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220161190) (lf 9297933724652820332584) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951382) (lf 137998776336406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25636552766) (lf 747680007421476886) (lf 25636552766) (lf 25636552766))) (node (node (lf 19059081228) (lf 1008906378532012067) (lf 19059081228) (lf 19059081228)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 130853024677926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 140751447654456) (lf 4630814725)) (node (lf 10920940896786378440740) (lf 783705504831881232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053954476615417994) (lf 7527136373262611120182) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484331) (lf 78074720927756) (lf 16980484331) (lf 16980484331))) (node (node (lf 3020005381) (lf 107212047974416) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 783713201413275678) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 8781541969884674048014) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570224147) (lf 819749701120606252) (lf 5570224147) (lf 5570224147)) (node (lf 417835) (lf 7822239234749645635624) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 9002902903167637831702) (lf 3227907) (lf 3227907))) (node (node (lf 1581215) (lf 112155286896707) (lf 1581215) (lf 1581215)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 138002668650576) (lf 7852564517) (lf 7852564517)) (node (lf 3473717) (lf 9002902911963730853926) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 1153049061109858372) (lf 4764803079)) (node (lf 15772000427) (lf 7527091316375616405520) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 9298167919530025418806) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 810737553727979550) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 7822239229252087496734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 747682759824424974) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 747678907909849108) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295670933) (lf 1135014320024813612) (lf 14295670933) (lf 14295670933)) (node (lf 2056347) (lf 9298077839840896450600) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 2056280) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 11006312484) (lf 3375377) (lf 3375377))) (node (node (lf 29140078370853) (lf 1135019264605519939) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 16375513144) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1107999865461997648) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 7822338300747308433424) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 954875276826345544) (lf 7449698375) (lf 7449698375)) (node (lf 17248919761) (lf 936825694213242892) (lf 17248919761) (lf 17248919761))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7896125284738862252062) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 137998642118676) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 1153030366190682132) (lf 2072827) (lf 2072827))) (node (node (lf 14429905047) (lf 98960878886964) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 138001997414456) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 1153029267752779812) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 6420178585559972954128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126457193447558) (lf 9298113871936450363438) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391821) (lf 135253218738246) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p34589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce43a1886310961b742c4860a83530f2425e84b70b5606a41f64eaf85860d82744c55d08d920ee36386f8903f0aec18f43fd831a20ec1e58083010a043402e805900ae3b5c7cd83fd09a21e547ce8eaf07b23e7c2788e888d770dac1d9452f8f1e1f2228ac743103e14ba19ac33507560722287c85b0f95001e02d805f000e3c9402d805d10763c62003c11500be143c7fa805d00be143c0038f968a230f240ea80530051001e287810d00be016400390d31d49001e287805f00b2001c752400585a60012003c2a5053e001a0d4c45d0c5d001600280010bb216d475f400780be143c7e9818d1dc606a47f283c91ffa355c0d881d705fe020c042810d015e015c081913d001e007c0c580070b8e17c428a83e907d6088c22e84b709d2090c7fd862f1ec60a142d582d304da1aec5c0400789e2017c7fb83c91aae355417f808100ae3fe42ec851108b6145c7ff80071ff6173422e83ed098a1834884852e88b7116c2aa45118792144425b8fff000e3fec2e6845d07d9116e27883c903ae14ec22d851b0bf6088c3068253109617543a183ed103e131429745158afe116c256450f907606a4086805d00b2015c1fec3cb1f2a34f474b8d3f0362040c89e845707fa003c2c685150a1e0fa41f5855d0aa91da674f860a8007000c00087689d7f182c0f38e9f8f1e212274cc5d500a60fa241dc0571dc9001e2f08007000a16bc30f860b108e1ce441d86d50b151fbe41687ee9d1317d420141a983520bfc02d805f1d123c9417f81a91d12016c02e805722563c62744c10d031a3a248698e988ed3054c3b4852e8f1f21bc3c74e998106021402e805f00b2015c74c8ebb1d16075c11284d10bee17c475f8eaf1d793a2602b912b0796020c042810d00ba016402b800700021e548698e9b1d123a7426885b31d5e0f7474f87eb0bea1cf4201881d09e214ba869c1b1020d1e562f78456828305041b047498e921e52056c19b01593abe00380010b6617648a541a98352434c757810d038212b2869c11521a5452e305910507b90f6626880bb07b1434e02e805f00ae434a757c1a901060214086805b00ba017c02c8057095a44fc2c1857f0af60634800805707960ff422b85ef1d5d44264258ee990b6207a757c10d09e2146428780bb00ae452c77491090aaa3abc89ec0ab02053ba6774914d201506a689e81a8a29f0f2c1fe513d80b6017402f805900ae44fc0d881791d4a44b474b41a9817206a222bc3cb07fd06a60d48115015e44f4042810d00ba017c02b845721a73fd47728f9888af015c02f805d00b6016489f914b0ab2160c2bd90d322a2096c22b914f21e544fe79283cb227d454602e805f00ae40041e583ff07fa17f42878d3f0aa9453e02f805706860d2c86e900107fe451e2fa85fd0551434e5cb836921a544f60d490bd821a0722772c3cb227906a60df80af010a04541ca80b90176016402d8ee5035242f48a341a9a26e06a2772c05b00ba017c02b8ff51e4e3e641e585fd080606342788ee52006453626883d88353016402d81c7175206a45565109a21235ca8a5d10319c11a6e17385d30d361b3a8a4c1ed0051451e0e38aaf03522ec289bc37b0ca643ca3c0d1370f01451632f82aca28712248a0c74f0f0d42f61cf837b21e619fc1de41a983521d563aa8780901342f44044eaf9d5e44262ed9108a27f3c9478c913d8bfa0ffa89dc5fb044544e60eb8224a26f2204417513582ae0574014513384b60ab2898c55d09cd44be1e58402a25b0f2c2fe8402a257075c2fe8224a2530dec1de5127837e31f2892c64f2229201644088048ed7216c3b5485590ce2152887c55908d11da68878768a2471bfc38b512190de1faa88fc5fd0445205e4408816a23b439c418474f8e9e20223aac755223720bc2ba5119a16a20c240dc83710351d363a68818a22f1fbc4168792a22b1584237511386f643ca1ecc00700020f64888c52f0fd6443e437881ca21b1ef44358778a21720c43bbc74b0eee0682884c007000216cc1ed91078c1644163f5886f1091440e0cb819b020544061c7839917b921de3de886b10ed43fe12d82a8a1fb426c43d50fb815e18c487950f990fe21c287bc32706aa0ac287ac1d903b60d82879c25b050d43c61a382a8a1df1bfc1c1865b0e3143b6035809f001e040a863c389218d43ae3a78763023543a63ef90e790ea1dda3b2d0cb075d1d463a88764a1cb0dfc12d81eb21c6118414150e383d60dfc14050e186d60d9c5d550df8fbe1eee43a87baa1bb0f341e78554a1b70dd484c50d98962142286bc0d303ea0a22869ca2d155a434c85850d5828e1a8c27450d381d62ab2868c2bb2199433e07590b0a19b096c1bf8360a19742d43ef50c981ea281a863c2b5062543162e883ea821321b43cb4107820e005c08450c38fba0eba860c88b0fcf0ebc3a9c7530fcd1ece3a987b2a17f1ce441d858aa17b217444350bb853642e644387af90ba1eba3d5c8810f5542de25b84e8a16b21d443950b380d6040a858c38d076606b4857c7dd215b22043c050ab835a42a64448789906e1e2243fc88110fd429e0578286a14b0dfc14150a38766428643f88810fb9427e1b4909d876602e43f281a321371d443be50998172068c84bc11b076f1ddc43a8760876b0edc19c83b4a12b0da40d05093871a06aa848c43908cd423e317835b0aa9) (ReplayFast.packedGroup 6 0x1ed63ea83408f471f441a042b98f6e0ae23d0c7b5057109663d082588e831e8c12c400b8e82002a39fc73f00151cde39b800a8e8b1d1400547478e8e002a8d2c5f507f545d603491a4864b0f2c192515d882a457217ec3cb05f9458e0ea91748b771c048b140378b7600da06ec19701b9138637f84e09ffb08dc7fe445b8792116a042c3c9010905160cc81448d431c04350422183ae088210fc1d7043d10fe1e6843e8403075410041ff83aa07fa0fdc1d503f507f60ea81fc843b075c10e43e787920f9a1f6c3c907d918be381862e8e2b1bfc38a47138dfe1c4a388c6ff0e210b1e0ed82c683f307540fc41bb832e06ea38cc6ff0e31476e1bb870a87d30f241f443e587920f9289dc079227544ae03e912a9d330f2474c50ef8ac243ba8ecc45f07d1475e1aa834f063d475625b851aa3a705bc014518b883e462a145c2e906c10a1614283470515461e37386f88edf01940e791b50ede461a8c9c41f232547460388456a39f00f48c951cd80e2472e2fa845688c7173423150d1874643423bec77d068220dc3eb481d846220728e4c6250b55462e01e8ffb220a464a8a9c23123150246118809122a6182a89dc1d7063644ea3fac3d90fe9463e184918e902721d44095193878216cc8c951c7834e07228e2d0e9075920961e1882489871a642aa814309850f761e083dc8413073c104481d839e177c40e51b1821e022a112c07903ae0c6c112512d805e0232412c4f907ed206629b881910d62092437c077225d21a603e912c90cb44148bb48538a2646c23ccc0650f3120f62ae84e88013178400447cf90de214a3b9c01f02151b7644087cf0681002630f86dd10ca21a443787db107a1dcc2c5800902d9470e30d85aaa38304dc268803d02a546e627c83c3237146fe1c082f2a37308bc2f491b9060a469288fc1d7223d13be373832289d713ac29d84ee8fd701a43f551bd86f60a028ddc6e70a410fae1e483eaa373467c1fb481d860a0822231c3c9009a118a3f5d1a3233e02460e780908a671fac268886f103a14ca8dbc61f0c7946d609b816ca36706c4081519fa33e1fe2231c46507d1116623184590aa946c62868554a35f012406b51ad90de1fac8a8515d80be468a111c1d70445179e0e7805d0123179c8ae408f811e000404851aba1ce1e0a8d4c26306c145568aa87eaa34f00cc8a851a5839e17a410451a38786179427b83f6a34301440ca484f8ff220b442686048f3b213c3ce518b860a0b5c3cb918aa33f20b43cd519d8a8a119a8cdc5f30dd246662cf866ea2a30f042de84cf07b9148e1e591508a4314842a185229dcb01f47725197896e147a8cac6970ba216aa8c9c4d107b9463e1e080670812140c8c6918f02d943161e490c4a3230c348c5484f8fb6213c303518f87fe1fda8c6c5e50a060fda3add17700be21340468401905a1d6a192c5f900e21002191c323069a0c927fec1cd1ff9462e0e79186a313073c18382310412454c30651878bbe019410443fb87960fea3ccc1cf026e0c14104816d0edf1e641ffc85b0edd0bf603b83fe85f30bf41a282f8a30b0e6c38f9183a15206aa88fc07d223d46060bc85690a3d45fe8bf8c1f06ea2dfa8bfc36b06ca0d9c5c4517d83aa012c0fc517b871a3afa8bcc0eb01da2a523d3c85d0f4d45de2ee860aa2eb17541005173814e03528b8c66f0d0d07961d1831c806f073401b826d03c945be0eb82258bf608928b6c10504ba029c14447d986821fa43ec516b8626221644287c590d61f128b4c2830516097406b5167814e035a8b2c19b01ad458e25c86a0a2c3029c081515f83b20974014515d860e08228adc01b0b55218642d8860a2b3075c2fb85aaa2af04243ab515590de1d628a9c109108d1fce3f9886d0ead36266c482d31a0d454602383eaa29b16ac380869d0aa9452e1a087dd11021f3a0f4c1cd222e07a2439c38b075d1d2e439874b227f20c42b943db87820f6a89ec86d0fe544260e681e48d331c0434c50d3878216cc20d83da8d331a642aa4ffd85a616d401d81e69ff716cc20f860a8f8f073c0328305040e1e5e199879710da1f1a7cfc6cd0e293b5e219844e81bb05e42b481ba81b3036400780dc9d7f1cec2b94863872e03d40d646c987161aea35bc6c90d6e16aa3e5c3750c761c323a1c36b0e7b15d439dc3b30e7320d441b87e48e2f14b42b745898dfe157c35f87188a13142428cc74d0f09145e2b984d3034113862b0871689bf1bfc38a87170d2e172c2d5445b80a20f9a201c4bf004e006428f851d0bf20ffa1fec75907b3002c39e873a815301ec05443178aea0a8e39081a990fe20ba054c3cb0a3217e420140858b8e0f9202dc5b503c90016002805b00ba017c02b913e800b045402f83fd1fea0ff402e805f000a3e5a041c4df09c21552003c56d039100161fe805f00b23a9402f83fd000a355c6aa8057021a06c400390d302060a8c00f818b062e0d8408680830392160c800408387764002003c0a9053e0402002c4f107fa001c0418085021a017c0c6817f1dc63fdc1ec8fe521a60a8c14f82a50362075c02b8103227a003c00285f10c3a088a002c05f1ffa3f4c7718d571aaa075c04080571ff200147b185d50352088c0fe81ff0bf6433419ac2e70df106a62ea8ffd1ff217647fb8fd31aae355427881d7042206a422d857b0a2e3ffc19a87c70f96)) (q (ReplayFast.packedGroup 6 0x451606f9144a6071ec414d53018b9e07ea3d8c7890f614bfe12b8272a5fb18ec38448778d5a21da97dc61d04a54be62198450a5ef1c9c97ac6c10e294bce10b81e4a5e3193432185aaa5df1a8c8ed52ed871e1c7a975c3710d5a1c2a974c1eb057a0bca962c38325894b9e1f7851a818f033406352e5865e0eba971c3d109c9031e0638028a5c30aec17b52df8a8a11b296ec7d510f54b6e3b2870aa1970ebc865870ca5b3152c23647db8fb61132442c8850e3d4b5e219844ca5ab057c274487786e221dc38552d38f8a1e12962c55b25894b462e883e8a59f17dc10f52cd90fe1c82965c4bb02894b261158f9ca58f03e415348158efe2052962c72b256506be07a81aea5870ddc318870ca58307ac17a52bf896e147295ec6a305ed4aee1028310a573051c17c52b780ea00a295ac09504a54ace3289122a56321ec401856ea55f194c0688286a283450424542998f5e0a62855c39b21561c7a956c5f907f54aae07a86690916201c405874f0fa61e2c44381af0a021c8a954c43325454a9e3348720a54b46ac0d0487790ee0b7a951c7211012122a950c35505054a7e25b84e4a53b0d3c141529787a23a6422780af0509206640c9296a5371f544445299873e0ab294bc3f10db614a42588504a52b1b6c38f42cf856a1b7213ac2cf04e94a4e943844ea5230db4061928f82a20692946c5f1043d4a2e3d9880aa5131144943c8010ef5206e40d8888a50b17e48e852838da21c7a3edc7db10f54a062e981faa4ff10fc2aa527d89d249ee272927980a221d293bc04f03f149d60b186d1064149ce10682a6a4e317240fd526f80f6453a936c7630f0d1fce02e84150bd202343f983f6a4d7134401e911107b949a62e49267808a07f2932d24105aa14ba931c03f2482445c8a852618bd2081a26ec81109b9482e03a920aa4bf06c43b9c0730ee6062a8c9c7930802023e047808ca2ab01dc8e5402f805e44b48aa9192a3c713548f1525d8f6614da433c07510cd496e2ef8ffa8f4b1b743d28272a4b31f741d941e385a6078a927c5d5249d495e00681fea4ab013c2e982f103fd494e02683e6a4a3175402983eca36300b402c91b0811f0014047524f80a60faa926c00f087d1e463c881e6a49316cc92451b380e646ca925c5c7106d4636028918c906f013441b524987ba0f6c2588451101b200440651b3825246ca90fc243243d490616a9240a48f01ec3ca52458b820f6a921c5ef05f9455e2f1802d021e455a920c5bf03cd48fe0af82f6a47b10e4317523b85760c82297c52f06651e463c88152a473178c02e811322af0a540459157040d48de2fe8220a46b441c1ed5233807a0b4c0f3420980ca0c1410452318ba607fa74fc03f0812079c74f9176a45f0aec1d18320a45b14e428f522b8b1a115a914c37f21e5489e0af90b6a44b05cc0a252238b9207f2910c03f0b82488416987f10e92079a910c4d107b9487e2f885c9243b088c11081ff21a207f290dc5d503fd48661a78286a42f17540fe51f38b6647ca90ac82509f2145628a87f68feb04dc050803507861fd44125213808a07e2908c0710f29483e038809e8f231dac3c84471808e027a235c46b0a7a11c2906c6530d0d21962d988650071482e1528f178bee44e2433c2a510cd3c4e78984f91e2d48261d28320a40f1ba4260869f028948164249121092e434a412c0671049480e4178572a40313e478651ff873a0ef23dac7a70f6947f62b987d3106147ee2fd8220a3f30b0c2dd51f784c616aa8fac8490c093e167c28f10a3e71fa48f8d1050c0947be3778f70a3db11148694531a34613dc29851eb8ab61c42774c5af0c0914c63fb8ee90a612076032881ca3d31f5c3ba45338a661fa28f3c55709cd47960ac81449daf16c4305403980723b5a8f1c5bd07b94786287800aa3bf011c7c5c5c707d13c5e2818f8a9e273c4c27b8f16a3bb0914037809ea3b30b040a2486b90d63d7a8e7c55d09ce152c2344f8589f213ec7c2460f8c1e3a4a8dcc78b0a6d183e8c48f6508f63d8a306c60f0b0e18328cac8470c09463627190c4a31301c48a7485b80e2216a87bc499144534c621d80ac9a5f34bc6988554a18f12645505099874643da847cf9f0b6600f4424912107b93e7e2d986089daf111c86948818dfa1a5c37d48758b9a0fa2436c2ff0dd121ae7b482311e9d219e2fb822090bb1dac005485b8bde44ba261d0dd098521162ef91888eb7105c3ad484386e64262048c5df0121210603491b8907f1c0c84748378792476241ac3c9232920b61e1918c80b7073402d482b8dfe3e7a414c4951dad078e0e681e283cf07340f343d787820f5a1efc3c107bd209e19490c68417073c10543f787860fda103c1cf040d1fa620f91ce8f171fa43c5477f8fd21dfa3b3c7e90ecd1f5641b87d4900720dc41a47db906e200a15cc7db05711d063ed87408e8f1f6c3a347d1905a1f423a2c82d0e891fe641687f88ee320b43b8480190ba20023fec85d0ff91e7e42e879e8ec721743b147bd90d61ef23e9c8750fa51e8e43a87a28fff21d43ff47d791021f5a3e0c8810f811e8642d87a084b3219c12c473790da1cda2c5c8450b15208e421858a904321042c5480f907e162a29bc82b0a6d203641385368faf208429b47d5905214da3e9c8230a6d12d640784b48fa3203425a43418fae0d023dbc7d30681) (q (ReplayFast.packedGroup 6 0x35649028f9e8fe700ac01980311aa234a4232827f01b5081e0478a6300ea34f4531820715c2023c03983511aaa34443f98d5c94c7081c5318d5495c300b46684a6399c2298c6b2420795c2023c03e8ce500ee00341a88d650ce64da469e8d69199e023c02b8841040e1e6c200808b19eb4dc46b042078bc6081c14a8ce099cb023c03b807d00ae0d446b28ae10ce61fd46b48d511a7a33846b08cd10846455a570c08f00ee01f403d801b06a2359469e8ce11ac233446888d590bbe00b42149239236235a43ac8757080218942fa91210212213401c91911aa235c441a8ed71ad91fd622e8e9886a33594113894f06a2430c3fa8357011e01f44a783512186089c3fa8357011e01d46aa8ce114c7121423d8d690ce635623facd61047234a21a8c35119590d5e02585cf04fe07f21a8c19103263534113937f0fea33548ee809f00d601c469e8d110a92153c28e835706a20c741ad8305054e35746aa8ce109f22b8453147f58fea4774037812b011d1fd66a087f519ab04ac049808e8feb345403281cf1b0633d42a4854f013e01ac0388ce50a3a35f427c85e91af24d7c2318d8119aa10343fa4d799b0633d42a0854f09ce35e42688407190935366a6937f801a01040474d4d9ac2089c9bf8d3d046235329bfc06f011e04ac04f479188c245922dfc5bf05b21e429bec12d26f7010404f53798332066c0eb807d00514dde2d782330c114dd603a810aa20b18148828038a6e70ddc3865371884610ac6ca523780fa48da9b7c1970391430e69e82331ac1217685690c282a721740a947f389f21fca9b6c5e90f312106047835b0a920d442a78cd1108233840878cad00da01bc0388d11054e35546ae851d09f22b8669e8d1106a20d5c0cb8d4d063a0c1457080e917ad2106035807700ea01cc6568d551a7a34446ae841510823532864d0c9147d4dae28f91889b5f4dac6d78409083e36aa9b5cd8d1b32104c6ca4dafa6d636ba9afc5cd008e4d7a9b5c4071b954d9e0bf86e706414d8653a80c314594ce650f80c31425496e35886a0a39306341904ccf806200b46675193809e4ce28a8c0c3144d176e02f83f68aa718948ac408f8aa633448c98d611aba35349b38cad005a08ec215808f0eb21004890878f109a176c1e483cb1aa235542ee8ffa8bb74d846a885b322a2496c7fd85db1ada34f42eb85d91ae2172c34b81d7239235a29b0c199033614449b08d29005216d40eb860b0bbe34f29b3d1931ac235746a6855326ce4dac0ea81d71a52092c11b891ea6d7464c6b08d5d1a9a154c9b3936b0332066c01483c9079635446aa85b3032606446788d1109f249aa9b5c047008a010c6a88d2919e208dc9105367883e4d9c20f84251aa235649b4c5cd26bd4d9e0238d508bb7176c30553658b6616d46a880531a514d8e0fa8280a6c3014c0288d291ffa33c29afc45d07d14d7602f823501194d6e117808ca6af165c32e5355890a33828c9c94f0aa535d61838b28929f19ec6ba4553929e359466885531aa2011c6568d5d232610542159356a327011c65680531a5200ac9aa9193006d4d5611a8d4c8aa733446b2894f0aa615042a783d1089611bc9aa826d1a5201140278cad19e23574273842109a231fa9abd35b1ac14d562a0855307a211bc6688d650896253c1a4835b050e4d5c0278cf107a215042a793551ab94d5e2a0855307a211bc6688d650896253c015834906b60a1c9ab8cad1a52112c2dc8d4d046a00dc58c879304a61fbc1ed840b26b71e546aa53579a52010c678935705a635329abc34906ae4d5a9acca2d01762e8a9abc2f317054d5627384d117594d4e08182aca69f17c4110494fa6a64d541a4835b050e154c0cc83510a82066c0cb8d6519a235a4694894f04da11bc1e4802903ae0aa469e934f052a042c670535586920d6c1438553033215040cd81971aca33449a98d2904da253c236846f079200a40eb859d11b234f49aa822708ae00dc6aa878d0bd201a40848207051a042c07a8ce0a6ab075c69e890d045a19dc6b0494f9a5209b40cc819b129e112c6a883c9005216541f4535399a235941a4835b050e154c0cc8541033607542889353005211bc6a883cb089635544e08409081635841238caca6a706640cd81fd03aa164c0145351871a0ec24a7c199033625344a78028a69f06640cd8937126a00a2415c55f070220aa28ac4f70a2a468a9a6c20f042244ba9a5c0c303454d261068250a68f057c0ca53458c3a06540278252a687190432585aaa6830f3c1e5851ca67f17342e584e48fc315a437381890a3d1f163e287e0a67b1c0c3158554a67707640eb82a6a6730bc4157533784c20ab299ac3c9079a119a365c6490c7e16aa35cc6b90d9616aa999d323266344742b9532f893a4cb6991932ba23a15d2994c57702364c9e3b38838a64b152c2a2851e867706b413bc7810ae509c613b833b04e14c8e1b980b903454c8620e841b1c794c7e82b8e290852417a98ec06f05614c6e04e92faa5ff0d9c97f52c7868e0d0c10792c6855f174c10042ab855e0d3c155528988664a2298cc64f08cd4c5e25887d6a62b475c154531381ea0a6e334829aa6230ebc987d0a10e3d1cbe2ad872ea17719a485d8722a61b17ec10f530b86fa448a984c07504394c1e1cd8720a60b1ef416e528b85364a2c24552bd828e4af2397c72f2245) (ReplayFast.packedGroup 6 0x4c8c5bc5409a6462e4a0b7c16f2595501e9918ba8a79f0bcc17c8ccf0d464f3aa02c16b28070eb4a00d0af03554ffe0f593fd256a45ba9fec61d03d6092a9fdc0af1d112166311874110b218f29fccc4d0936476c0d0811d0d46051c043929516814fde3ef87dd1ac24fd615986dca7e70cfc1488310a7e3066415e90cca7df0ddc9f381a0a76b03fc9da503f83ea056c17c4fc79f8e3d14182903ea7db3a849848f92a7d703a41cb81aca7d31e449f3d0fd23b54bfe97f93e58f4e1dea9f1c79118a54f863c88bf6a7bf439c1bf93c2a7bb07d48b353db86fe19340fb8288a7b335843c153d780f208829ead0e907654f4e8569258a7a3363427553cf8c621c229e6c4b119c94f2e0b18194a793189414153c796f24eec5c953c5a15a218a9e1d3c306aa35829e1d365050d4f061028f92a77f0aec6b053bd84aa0d829ddc205065a3e4a9dcc355068e0d6c8fb53b786aa0d1c17a53b581fa00a29d9c15500514ec615f86a0a75f0bd417b895b809e07f24acc95912b616aa9d6c70d27574bf443e53a9857a00a29d3c37f219a43d415f85aaa74b06340dd530390c60e5c98153a38c7602f43e5887910024be29a5c3750c761c3443d909b26951d463a887e4a7430aa49cb82aca73f4d9423651f7a1ea47dc1b0539d8096488a9cdc0ed17b14e4e1c59392a7330e249ad539780ea088a9cad0e907694e4e1c48bd8a7230afc1b0521781d206b217dd21705f54e3e1b090f504be16aa9c6c0ed01d62b1a9c5c79116b94e260fb8284a70f1a742d5538580de08729c1c0eb03594be624b92f8a7031a8c37c42738c7609ca9bfc0bd02354df612f923c8ecb0e243b25379a3b64dde0a393718d4613aa9b2c0af21a54d761c681aca6b70ec43ef9355a1ce1e4297ec75307654b561d28360a583097c31752bd8576335295bc16b03554a561bf81eb199e0bea939c54b08cd49b60a384eaa4d3057c2755261a1ce4c8a924c1f304a5491615d923982ee0c82919c5ab23e2086418f521786aa0a22904c2e5051148160a381a0a3e31b8437285aaa3c744241a68d3c84e702f413951b1857648228d3cd150d09467e0f58252a3230dfc0fb916584b60a0a68ac66b0cda16aa3a4c39f1a2917a62158748841317a410451638bbe4dda865c36b2195456e02e935aa2af10549ae4e9f8b823a7a432c40f10c914ce20f8532a22f125497c510986fe4b020f1c03b03c51f461e387d0896b0f1c25a42b983a60ae23d0c1d30f411d060e8874084b3074412c50f186e64d2a86cc395252933461c08cd0a1a70ddc0d150c380e24df27cfc03f24893b5e03492609b5f10848d34dab807a478a6d3c37525f920b6033882c84ff173c13f4d8d80a6485a397c37d0e5d360612392689afb014c8b14d79873642b443f8d719aca06ac36881630a3d35b61d890e92695118e74c8463050135a643e87530d9135961cd871e9ac30ddc87390b503424af48ed4d5d841a07926acc6e10dca4d0a6aac559094e16126a8c36707593536856887f03563506184871e9a7b33642d58701057e4332694c2bd19593366108866d21fd335e66c8cd70aa9142628481aa9a4f06b4936811c82a7028401a81529a2b43c41de4d118ae606a60d4871e99eb149c86c4cf1874649ca672c4330a6d338629c854319bf1b1c96a4cd582ee0e9418e4cd18d821c4a667c355068a07ac1414cad85520ab405392b695c30dfc0f592a12581298e1a78343129f194c1434841817631823f9c65b09c11fbe1bb87918176068a13fc04b04fe08023adc5cb0aa51d6601985b30eb51d262d991f1234d0826412919f0411153e200884d0c1915266f68eab04663a5a02bc1990336015a232c8bf01d623ba1a8c6bf0e29042e039810a805f00bc1a88cac87b70f6c6d58da7083236321edc3db1b2a10346c843db880e10146de435199aa35942a4854f06a2023c420807100da14741ed8d611aaa34446ae846509f229e2232cdaf26be356420784251b550f6e1a8808f1aca19c403883da86a34dfc1a88d6488c3064428f43f7807e170488443db9aaa35a4035935486a3066c06a82078ca6035a091c01d22b500be6b2894f005d01662e09232805f3594103802f08c633d2017c02f1ac1015e0ea804b005100be1038057001a013402483511aa233c40918ce100b200bc6ae41238246065c8b0405787ee0f6c1e5820706a235949bc846508c21d2402b87590115015e0cc819b00ae017401481d51a4d1d2610383f708ca11841ed83cb26f202041a881dd049a1fbc04580590f2111866b2819b021a03543a4911708c11e463c8808a8fdf35943acc759224211823c8c1990336015c02e802919be048c44f446587b60f2c9bc83f7040e0d440cd80db22ca099c086846500b61e4c200808b00ba01640918cde88cb35940cd80db04fe34a21fbc20707ee35921edc20706a235940cd8d5500be17741ed83f701161d6420091210f1e21343a4846101b64d943044461888211842328d5921a635423a4c3511aca099c13f805b1a510fde0cd87f287b7017c6b2819b021a0f6c015803301ae11946a843db821a0d446b2819b07b6035c3c880d5088211946ac826704fe35448698d290fe21d2402d43db821a17740578351009a012c9b28d511a52298c06c826700b61e343c9913d0fde0fdc1ed8433092e4922531c04d1aa217741a88d6508c2)))) (q (q (ReplayFast.packedGroup 6 0x3aaaa44c6970b8a16aaa15c37706aa333c87186312855521e6a78d3f045e32baa3dc37706fe1dd443881a121a64bbc3868147015e0bdc3188355050d3a5e0b1947a9d233a8474883051d2d52161bf9476a90701ac04f800f0201045e86983b7022d52061cd90d902d6460a172c2e506c151fe11085fb03220c8238ec3990e3951f663c86db0e390a761bb8391053a1c743d686db21ce31e40d0817928f7051c0ca4e059f66381411a8f5c8e3b19a438e50b9853a42e495347af8e3e3584441471d8e3a221c3d7829ca8eb01041405127a8d231f41bf912723930e74a3b5127a24e2c3c8e4946918fa0dfca3a9479873e51de39983bca8cf096c15390ff01be197ca3381aca8eb3014a1a80e90e663e949848eb0a8df0ab415385f728b701bc11153a7a32219ac33693a71a2947260f5837f28de0aec179946918fa0e748938b0f28b6301407490ab0da24722a39c19305e551be8938b0f28d231f462f83930e6651ba9d3c701274d51c69698314a8df2c3c0f5946918fa0dfc1de834d069e0e7c17990e3180a051c05792170f06439c0cf5127a8d2449aa36ce651c1e043c7544d3da322190c69e546b84a6092c8b7c06f22dd3c5e0378f16a8d30eac0515467a1524c1aa32c4d30e1543361d390cca32319348c8429d8cd20a72a31c6e703120c82a30c3b30fba21fc953545f88921c328cac6d50db242fc8ca545da61a44ac10e80790a410a76076829c8ea30aeca0e90d10e021d42a2dc3a304b60dfc0f5820d050643fc338824aa8b3157485b54418fbe1b22a1ad43518bd50ee1b5870a81475104051945706d20e3c1d9943b0fbd515e1c094558e4a50e2a29c6d11ac95106051942d8ca21c94668535b8eee1f7a94ad1ab242d478e1b4935a8ea30aec86883a30e0648ca051c0a30ea20e3c84f8bbe9c3f1b1c0af82f88ea3028c4fc89f7021a0dfc94a8e1f0146317c1b489f913ee0e3c08687510c62194c321802f19321e4487387df075a0cb45b593fd0422478a3a8cc5f04b60dfc4fc89f7050643cc0f581f516d60cb49b78d4f285a072465083a70db643347f082bf0ea2509e2f986e8a3c7193497886b523c5387e1bf80a313f227dc0868e1f252b0aeca1352058da2197c3914eb7a7aa481270fc369071e0ecc0518c5f252a0da43ef90e70f22326432981a3015e514462f8b6b065a50d4a208eb7021e387aa28c1eb0509510662f8b6b286a0cb49c28fb2a52b028c6028369071e0ecc3ee87df0fc642b443f90e70f3e485c86c92050f222c3c6509415193205e4329819501024a5436386eb23021484992853b0a465104237529585f24a540ee8b6b286a0cb411e41f38d8a07cc17c544f8ca60a1275bceb726123ecaa26c3690716512e9ea8790a89346ac3c85447a74217ec1545445a3564e0aa21c1f105f150ee873943aa88302bc0d1543fa78a1f72a1ec20d19a935b61b48d6ca8770da43c89323176150e632784e0a86f0da43c8543596d608146025433a15a50361c69382a8130dac867539ba23e1482941c8791b4d34a63ee90ad27051d461a683551a51028e9cd80a306d60e3c3a882bb07660e8c3ee87df215a21fc8739283281a49d66b2927503554a0e3ee887f07464a0a3a8d4090ea1504e927940f8a76152c2375409871e0dac1d987df216a4bbc1c7836b07661f7443f871f0da2501e30e86f88ea34e6c051810d03920e3c1b583b30fbe439c3ee887f28124364a0783a701ba037ca03941309361d42a18ccd5039150be30e8684a80f0dac626940707124f52a09cb1d28262d529d4c1db2751509ea0e942703914e6e051838f051a4e6a9fcc38f27f145169839145035950b66a781c9074e4fc49da80dca85702bca14c70d21fa434aa05c0af0c6248a29e3c53925bd40fe1a682f2814740fc051836b071e0ecc3ef90e728160e3c1b583b30fba42b490b87df21ce50341b5838f07661f7443f82bb074a4a0e0bb92830641028e1b593c7071e028a9e3d3c7207d509e0cb83a502ee0c848f894258e06097c1b0541d86fe07dc36282f4a78f0e2c1bf82bb283940fe81f939306d60ecc3ef90e7278e502aa10d38d03594f1e9c9903f06d60ecc3ef90e70fba42b49e3921728194f1e07693c7207e4e4c1b583b30fbe439ca04920506d60ecc3ef90b525de1f7443f90d90fc61d8c873861d26461c345dd863102f2065437c80810da2047438e84910cbe1a1a9e3d03f01da4e4c1b583b30fbe439ca049323163a0cb49e393091d411d461968087075a1d4408e53f990e221f49fbcd4d0fcd4f3e1b593d2a07f42f481f93cea3a705d48e953cfa7264e6e1b580a2a07f1b243ef90e706d6481436487df216a40fc06f837f06d64f3c97782f705f20d340ee80dd27361b243f1879f0fbe439c3ee887f21b22d9c869832d040a043c11e503fa7260dac81f80a387660dfc13387df27ee439c85a90d30f22476c38680a30b6e216281fc36b0d921f7c87392050d921f8c3cf87630fbe42d487387dd10fe0dfc1b5810d279e4bbc81f82f705f20d340ee942528424f8c32993f8a84343645b382052841509606e8179032a508e035809ea843322c5b3832d010e08f29e7c37f03d64f3aa0fc6690e3950761b5941ba8220ecaa0cd3d50341505e36286170df950560fb86c505f1504e24d8842a82335843ef50eba1d61e1aa07d323177550369918ab4a817) (ReplayFast.packedGroup 6 0xeb486f82dca9cf0dac96d54e584aa1b72a71d4e318220cbc62154e386560cb460e54e18176380aa6fc39f0779443688682dea9bb1b0c2d554db86563ecaa6cc0af1c070ddc70190d2a9af0a1c141804b2461535633e86faa9a7008400980d6a9a320fc09154ad879e0f2427241b3809601241794117a92e1f72051c1170e4a52b40d980a3173e02e408b93230ef620041c0943918de20ac63a8433092e113c1e98c66a99f02e473854cd85ee013c17a4e4d9cae0c1472654cb837243749da54c9a93e1c4aa63c023002a03526a6c3951a9a1dd2a62c39b0355530e1c086cd0abe1c62a60c39b1a9952fe1cd81aca97b1574237854b09d952ee23e8720a9730e241d652b98d464ae2a5bc65f01be0aaa9d1d3a318dd4f8e30893e2a183430439054b383b2075c15454a9a1521c7a9d2cfdb1ebe09b472e538d855a0aa403a9160a0eb040c99d4e6b85e652940fe4117a95a04340518c7d03662e7c991938d039239ac1d382bb02ee0c843688cd5041a2d2c3bf887d0eea21fc05c92ef022e037c9d28347055a197c38d41178172045c0438c669cd752b408680a3188606cc5cf8c7d26461dd443f938d03920e9ca5b907501ba31e4735865f277b0e5436d8722a74b065c9de82f70a8e4e92735c10d014606cc5cf938d03920e9c0cb8e6b055a0d1ca5950758366028c5cf80df1086126c6334e6b8146310c0d98b9f017226d44dc938d074e0d5415e82a9055a037c0d893b5022e210ca5494431cd639747268b4b2742447c23c8309047618442fd9074a96f52b40d980a3173e0ff463e54b585761b1435a9232a3531c0c8d454b385ee0bd4027810d01724ef41ae8cd322e60ab214fc29f03c9442643f9109072642b443f81ad2956037c36e8255055952c62488686830b06140c0802880f3523403c82a6a95f0aeca1e54ad86f251e49c654ab872a359418581aaa59b4b343ba53918e024e42a54c04900960be2a46c2ad054e17dc1114deda91a37b408781131cc5529e850946386ce0eca4edc3a528c527664ec89db005149d61cd90ad10fe49d2a52c2f30ba60bda15cc2b90b154a2e1cc80ed0cd2125c219928aa9471ffc409844f0a6a135a96ac2bb25a94dfe24b937e86831e241a054a184d61e8aa4fc2f50b9e4ebaa4ec0bd0c7609c2a4dc8890e455266040811ca8fb15843278718a77b4ef4a3e549790fe3592a21c15b288552561c783b2a8fb0dcc17a82f703ba051ca3e52a787324a9aa3ed47d033942761b4838f21394e369c681b301462e7c99187750f562e7c5f2949384ae0a6e1cc80ed0535522e2ae8466a9134f143ba538d837e4e32a42d09b11110ff635193e6811b0ff404653e7a7ce4c8a9c6c37928ee0434083938d07723ac2a3fc61d0d1951f69f2826ea17308dc7ce4e038efe42e26fec0b9022d37be6fe8def046e380aa3dc393288951d629c84e6a8d3153429f84e6a8431dd490bc399215a485a9f1c5fb0de914262588508823703b408d43b7876e047a9c5d38b25933da49648e10a7174e2c11982391e9d4f66035806f054d4bce0bd92f2a53b4a741de53a79c2a3e941158f70a71737c41168dfaa6130e7c94ac72d077946be1bf81f528e9061e2b481870375449e39686510d0906cea1681b28e3b02ec0cf41b38e3a06cc1cf83a72179442632f930683671c741a6912706fe06cc0f591090f5f0bcc14ed2950efe21f497741b38f5e51a45f281b304061c7489391af074a310c9c2829ca52b051c748c377034106ce3d794690e3a46bc1d28c43036606dc7488be4a35f1ebc85e4d3d8c221bea3d7c71d073a1ebc1a7834d06fe043469e81eb21c60a0c1798653235e005c89c81930be2094a69ec71d073a1ebc101912706fe087c98493850be20e741d08387069e4f649c6948b15424a549c547af8e3a0d341bf8d3d0e3a0e841ce8387069e449c1bf87af17b22b8c90b878321ce0ddc86993a727c54f6656393d90eea42b4a105473897a1b7c35a93b0a7c3096439f53d986ee434c9d393e0a7170ddc869938b274f02bc4a747af8e3a0e841c3834d224e0dfc9d3871d07723e9438e83a1070e0d34893837f040a2b1c3d78d61061a524a9d3cb2515424f6490b4d3d83d651cc124471da90a42f4a429469136a26e438e81970ea2065ca42946928fa26d44dc871d04b6449c6218d3d274e447c9d085fb28f621fc86c8c7902f21482a3ed485021a0724a349485137226d438e90ff032e4e9a8c1c39b23064c1a69ec25b06fe07ac1418631005e34f2a33c19505e21be2a15c39b28cd50a615d831ca57b38540358eb0a4730ddca1450b990fa1c22103c20705013aae4388ea190fe436238ed469021a5214755871d1d4208540e4837f0576065ca12910903d651a44da89b9217205dc129948906413a86a42810d039251a4a428be518860e44755871d03d6080c85c82530be244e403a8079037615a4a3e471d821a51fc75081c905762f94101923900f20c84368871ca4730aec11085fb24713a865f28b4b043e4c242f880ed1d413aaea3494851d56310c08692bd03913aae75581eb049242e60f5912706fe064ca1582f29d5751a4a428be528d22d2c102839121713a460768e909bdb37b471f81151d4d3a866f68eab1d41524e3c181aaa92332bca47cd4f0476358aa3fd38500de0aeca3f548d9bda379c0888e0ca91737b49f68eab8476)) (q (ReplayFast.packedGroup 6 0x22220d4c1a90ae958c61a6834305e958be1c7873cac430754b1053dd86fe0a0c9ee8286ac5b0e3c18b562b86ee2e82950c0d703ea4a840d942bd89760af2b14c42320a54b560cb92d4ac4f1944a615625809a0faab11c36903455876b0e9059081641a2b10c1d90505587e2048e2cac3b105c211904cac373f5c70782351ecd58661b59494ac2f493c235561582c61482b09c631005d489625f9224ac23493c17c55efa13643c2aecd5ef2bb22872b07ce9907ca116c2e882f8ac1b38341178f98910b17142e482f4862b221418a50afa15e518ab05c38f2755410e88c870a9e633cc4821830d1f5958261b49350abfb0754afe51e595d243c455540cf819e00a215ec2bd23c9581e2ca85a30cb958162e79266a44b0af491253578b1a4d5ab01c38d0765580699f865ca71f0dfc9c755ffa1ce068a9d9cc45256e31ea024c049276557f60eb8248abf7439c87855f9a0c241e420b8e32abef17341f255f580864ecaaf9c071008a027a964c781035509de13b81aa9bdf4b2411d82311bdd57c60d88194abdf129424f8a1e9f3b57bc7c98f9d047637eaaf7d5ef1c2208c470355ef846608bc7ec55ed82f21472726ce4d1cb901ce0398075285157ae4018574a01f0a5480755e980e601ac0ca55e78d464eae1b593ab287557961c695e38aea1e040d655e187120c4254aca95065a2aea42ec85d0359577e7cd83051e5157761c586c928c62adaaedc4a509462fa2aecc4a3169d4aee1c892baabaf0e3419d55d586ce0dac51b55d396e20dd45f3514590fe42b412d83a3228956fe04e86152b7d57468d592b6803300640068160a9bb1acca6e55cfa1e243a4a3155338abe54caae6cd8d260245f68be846a8a4b12bc29255cb83be3dc2ae4c08f06c1571e0a894eb29f155f61bb90e7216a434c38680af2af9571625b8d78ab8743e438655c182f6085c19155b7865e56daadfc21504a156f610691d719e156ee2e78200a9c7538c5a08b3506522d2aab2d565187548c691881ff0b9e1c4a3dac00f0f6956e6007800d02054e1e86e93870aa9195e32b86bd0e2556de0ef8f5e9dd70b541698eea9ccf395c6f382331ccd56d60f8809b04910c4e15a8393062555460769550a51f0dbc94755b383be2d2aad8c55f09c956be2e586ceab5b05c4a9455238d8e48fa166c16b2a450b2e16582cd034956ae1c7944aab5308cc7d255a7845a38d2886c6a3221954361d1950cab4b4a04980917d1afa49dca5e55a3a5024c0438955a186fa0e7494a559f856a4432acec37d06a1566e14a8fa485bf0d9416f559986ca0d9c5c3483fa67a20faacbc36b0e19564636f9590ab2b383c70884131c15564e36f86e325e156463719342a29b17e48a6558f84ae0db43d155518cd25542ac6c3710e1146662cc9198a19f0da486747f387061fcaac5c2b5071252e43e28310ab1313e47e95449a8924e0a83ac021003641d2ac3d0af297156161c18360a9fb53f40d0558383de092aac0c61d04a144361b7910d29f10406010801b020110fe055843eaaff007c00c8104a8f751ec3c8557d8c620a12167c391059d1df61c882b50ef955ee69483b0aaf31944a6b8712aa170e7c1bd950aaaef0b0c18f5575841a0e8ca1542dd856a0b72ab9c20d074643fa860c38f2181130626086a0aae3556c390556f803e004406b556da15a21fc8a2556b86d20ecaa25c369289554b60d091db028e54b286fc2b50652437aab4c6d10a41559e87394f8aacb0ca462f5563a3b655863689502aabf53e487e92eaaa57439ca95555b86ee556aaaec1ed0136094aaadc88311161f9ea7487e6aab30dbc1d9555783aa075c12555558dce1beaaa9d4e90fbd0d462af8350aaa310cc24b848aa21b0544886554f83da034c142554d820a06eaaa5c04101ad55261608320aa8f21c43ba836f03420b448ed550faa1e1f72aa2c64f0e21550e36d8826aa8315a48cb553ba15a21fca5f930701be54ea982c26b0db91ede98287b6a24b0f241e694c7224919562b08654aa7f54ec391538d868e4e32a92c24b2a4a0942a9ec6bf0ded54ee32f82b08cab195435e8710aa7317bc2d55537a9f22edaa9ac6bf0df954ce35f8710aa6301040ca47b5801a0412166c2d3059a1ed413742cb86da0b2aa97c3a3041a54bc3c488891aca4c1c368865f262954be1cd94bf0356037c0b187ad8f5a33c2a96c6a3216d3576856951e8f5b0d546ae429b8f5a0a6a14bc25707160a5c3d1820305663352a95c7df292953a61bb94e8aa530b046ae55278d461bf2165c7750ef61b743d382caaa4b011415742cb867e0b2c1375523872a1b6c8b590d8aa4305240a687468e930c4439182030cbe1d22a8fc39b2705547610b82a6aa370b041b055198506545e02595158b9207faa89c2c32a231acc2dd550fa15a52faa7ac0b929e95436856887f24ea0d548a2550b84b653cc4418783228954261cd9444aa0f1b9c0bf84ef246e1482a82c5c90509540e35186f6aa0301140ca53978be24e5a9f0c62327c153fe0d08f7b29fb0b648ed54fb8d861bf2a7cc36f02a2068243bc15110ed53de3ef94b8a9e70ddc87390b529e553d60ef8e5d22fa3d7a8a2c39b22894ade1c992b6a9e7434c87d870ca9e31b4497654ef8cbe4e8276cc2d91db153b6029921aa9d71de43de82daa9d3439c85a81a125a70b5c8ed431382d60c4c96981aaa1bf) (q (ReplayFast.packedGroup 6 0x358a031c063085210ac2d8860704661fd47728d428feb07542ea87cf905a34fa303cd972d8617d46e896c30bae181c74c84410486363413388490f9e46dc6ad87f51b9d16c60318d97048653b492786c70b61184e0318cb50baa090c6c685e719820d741a58613197204d63fa8837050d018e031841f1abd018e2f396cb198201c491582430bce5b2c6608071008a57cc1e581d5105a07fc6a480631b8210646e64063839e0b241e0835d0aa2049c0968ce719b602b403180292bea04d4680815309a237322f3c1d50b9254e2121c5e71dca090a6f1c6791b7518360198d6f0c1a357c8d688488487090c6ab4ccb806647b2416c7030e020f2cb2544e38cf2332a121c4e3195e179c1218d63044e105c30685e71bc65b0c2fd821504221c0c38085d50792456420b85dd108e44f42ed84f11ae635ac41684851a26497c6714de3ada6354a6dbc7010bf60c6c3744d459972184e2128cbc8b6316bc2d88de10fea37122f3c4e304a2184c2f347f98b0636fa2f3c1d50b9254e4b6a8d4f09c61c0c38096c30b561fe46c7803326d6089c2f386ef1b75179e6a28db70bce1e6c200915a8ff3151c1a983590a9a1fe42058de3063e35cc4cd86db0a3627226f1c7f9081614fc2a686ef0dda13944e38dd9099e378a3fcc7f91b421bbc6d247f99a86089c2f3879b0ff245746cb56d589c632baa9cc7030e020f2ca9c56d3844e1d62b68c42b1a8d5b3e2098cbcad9710846e656c7885636b2b5fcdcd082e32f26a5cdbb1b4a102c6654d258db6362c6a583051a494dae9b58cbd1b5a102c6cb536ba6d632d420a8d8ea6d7101c2108cb689c75b1cb6584e3250a5b3c6ab4d1b9b0a104c6bf44e383225b2cb638241048e089c9b596bf2d9a5b3c6d6924f1afe351468d8db709f61e6467d84e30df14dae0c885470a9a4daab67c4131abd5b36b6684090826365ab66cdad083e363ab65c2471ac55b1e12396c71ac55b260c88d20ad8f5b1c1208d3f0212353c40e81911a255b1e1238227108e18346b156c58bea35aab61c7030e0207541e485d50b555b062db84cf088a0f5ab5fc5dd0bbe3512b5ec5b30b62367ab5dc06f008a090404f56b98956129c06c86791ce15ade2e8967cad6b0e64431866929371e24a4d56b38952194c34456b1871a1cf2b55c0eb093a579297bc3810ab64bdab52c7df0fca534687390b51006145e28b91da83d317040f444718c3a11c23cbd6a529a238c2289c79722e911c637784712d56011c00685131c2a400420a90149c0b3814b58906f08224202b58c415084e419a702ce3b1c6e10347184df99c0a08bc1148df8ad3f5a7c8339051083241bab55c471001a1bbc28996aaad5f0b54b56c4d316615aae80a96ab2001144e2f6845688e31bbc23885132d5e3fcc2109014a9a34144210906e8a271bbc80a861707d21bbc23896ad2d5e109c289845d2011144e30b83eb07d2157437790090cee115480086170bda4ab43ca86df0a1a144ca6856af8dde3852b56d015082a3852b52d6a51c76102c82e56a5880e105471444718dde11c4b5290152d57101c7f9569fad3e41742029080ad3f0fbc206969ead5310e4236447188e25a9637796a48a5f0c1429756a7922e246c1948912ad4b484480056a384523e92238c6ef202a103423886ef20114af6236854b19bd11c630b83e901021bbc33b84a908e24af42429020ad431bbc7f15039a072101c817569fa0ae101c833569d83822beab4dc1472d330e3c1b59418ad2f149c2b9530f871e4c3cb0c4fb99e720c147dc5695a1ce3a42af5d5eb25d95a4e2ab84e49f833f042038fb8ad2338242038e0a9c33385c2038e189beb3d947198235207537ce6f984071be95a3e2b292bead1b155c272968b8a8616129bdd64d26f55a262ae84e483d307a41ef568780de0882b42c6e7223d5a0e8228f8d046a38ea94ec37b25394a961bb92a4ad030f4c296905c9f0f15648ce85849eff3e1c2038f7eacff0df4389567d8aae42da17dc37f03d60beab3dce91235746ac0d5550faa1e0ed2b3cc36b0aea20bc418887f216a4bb438593818da24e0291fc2bb247d59de3279670aceb0df43969438ab3b1ca4ace56738bde0fea988c38f262159c639295328c8b191491e566f81ea4502b36c36f034158fe1cc8d10ac5758fc21184171fc9495e10f821d0b1a495a0fdc1f903f600342c68222a2af00c48ab465786d258aa260c3830cad05be0ab816e858b0b14260566b86b600bc3188349050d35c61cd8d70995b52cc65652ab87364aaa9a2c09b268959a61ca8bceacaf0da4b2b55ffabfe1e0a151c2a30ae55876b0e95f92ccf389420d8e38accb0bd4b31d18d05e5403e754900f1f3559861ba870aacbf0dcc0d1565d82fe46ea9e8c15f0d8e4f4470f562b86e658aa64ecc9d191a149c6444c9d8a5614b464e565bacb2272429389c6acb314ac29689e2acaf47140d1522582aa4892b2ace0d04563e62b29ce091f2a08bc7e856518ba20fb2b27cbcf29022f8ab26c017001a0352b25c5fd0b5559265ff85271805591e1cd8316ac8b44ec28d5643847208ac7e1426584ca18bab20ce1708123862b1fcfeb08163fe2b1ed029081640d2b1dd00b1c1e08ec7eb4b6196c22d442938b5296c314b42958b60ac730da439e561f9c4a587c71c56379c2238242048e0aac6b152c29e84e8ac670dcc0d055ebabd6) (ReplayFast.packedGroup 6 0x358c665912110921fda033cd6700ce00cc121835700d2354a033c0330922253c0318243169e1fd42f3803903aa358c6b382330b9e1f3a01cc0670072179c6ab40398fea138c6b18caf0072359c1e587030e0207542e796c50b5500e66a985d90066018c12185b30c0a2124890803909da1fa41eb884b24aa0822276c2430aa2151c29f854d10d90f5e03185d9006616cc3028849224236ac26783d70326144a271c3cb0066018c381870103aa13b42c384e31b3637742fa85ab0ba6377c6e696c10fda1dac0c881931a4234046c382d72381138e6a984e300e2075441685d30486447c2fe9187225d138e01983cb00c61c0c38081d51ad617d42d585d31a7e177c6b78d5f09c65b022c3c0330922253c0318243196a1114a488b4e89c7448427144ed8066197c31894b089c7212477440338fea179c6b18d5b0066138c6ce86791b49138e0198d5b09da019c2dc858709c63312276c0331ab613b403385b99bc636ca276c3cb0066356c03187030e02075427685d70b56174c300808129221832276c6010102524427685af00c6441c1e587030e0207546b58d5f0bea36bc2d585d31add00ce6ad84ed0b5e180403185d90b921fd46a98caf1a9e5244019884f0c12448442684011abe17a43f4915b1ade090c0ea85d324aa16e2427c5d90b5e018c8fa47f7a2c634fa3fac0671aad17260338d570b0f090c2c345b9905a33ba2c3c1312be513b66b3867f1aed019e2dc809100ce19d46bb40679ac60244276806708f711ec67140678486219c6698d3f0096019c1218233195e01ac090809e89db354c0318d630bba16cc882409188f235aa034c44719a5019e6a98067129e018c1218069012211145a740918b0e1724048814700ce018c12184ed28d21c0437f86cf0dda0b246df8dc709a2000a276c1470a7e153427687f71b8916e60338d5a8b0f01a42dc8091007a019c0318d630bba1824847884909a244848f68dbe80d30244033806300d2370c3fa8dc10bba423c2688dbe80d302440a3806304860754a34884f0ba621942c387030e023734308806890cb090c2a885470a7e15342ee918b10ca21b66e7835719ad213e048814728d2018c1218b5109a213546e945159bb61bb480e4091848614fc2a6809124aa139428a484b848637841ab8cdc8a2b14540488067048649546e280630fef213c6df47f58cf6372228ac515088a111c12185bd99a60d5c6b345158486019c4a78063169d144e1218445088e082668183571999024667f806700c6090c1a586ff06b20754a3482090ba652940488d0684130fbc2a3854d0412146c68484f716a5082667e87030e0211e468285f300d324842d5406780c6090c38086ff1abe145428985dd0b7a174c92a94690d9e0b2403385b31ff6462c4258cf70a1e01a468486eb1a1501a61f783c30e061c042a3854d0da213dc034851b125a24a467791591a0a19848ca833280cf16f42e987011abe090c92a85130bba14541f780630e06151c2a681d519f235ec3fa851d1a32019c27c8825041224b43fb8d430b560ffc2fd91b5061236823fac5bd0ba6357c121925503aa018c28a8cf9032232d402f912d0eae44f43fa915d1b4116f628985dd0a2a357c03182430e0214fc37f854d03aa1394b5e8cc11b3e182c423884b227a143c4128d190b7a134c67c818f196a02448ae85db059236842788d7b0fea0ccc2c6886c8b7b153429f84e50b79330628985151abe1d642ee80631982133c2688cc71a0e063c7fd8d23108e44f44124cc18a9a14fc27285150b7b018c1218b508a2714546af851300c6090c29f854d1b3616f42728ddf109f133c5a845bd8a26366c28a8d5f00c6090c92a94691a02161e2688b508a2b144ca4882430b7a49546a98cf30486018c2898d5f0b7a495428a85dd23e514566cd8d0109a2064469084f9242a161c935400389ee000c28a45bd9abe144c031884f1b36377cb6485bd09f249ac0c98d00909f35bc4278cc11abe018c2ee8cdb19cf08c46a74cdb9a86133c90a4cc1909e064468782311a2d213eb5e884f0a261be2427c5dd1abe018c121913b109e2094689484f8bba018c4274cb988fe1f5a3fac1090e061c0449085ab0bf617cc6a18d9d0cd23b5a048cb5716a21ab4596406980d20242289c6811aed018e03185130fea3a649b5494f8486154429f846906ae119a3fac7f5129e33049258cb899831fd4121894f06ae144c03185510a7e119c3408d4a929f090c2a8853f129e3634234867d08dd253e1ae834b129d1fd63fa851300c633046d884152d7d1fd628980630fea105cb6347f5ad9e32da289c06304860114289951529da1fd4b668db08feb018c121851329da0114a8a8cdb08121fd266dd6cd1b3532e665c8d5b081a357a65cc0631aad144e03185131aad184e50c80eb1531144e30982c900da01bc65c841319b6351c68f83050462144a66dc0631a3532e6309806b1972358c2f58d6b090a338a65cc613003a1c0c38081d52d8616ac2e48d9b0feb101c6e646138486011404f81310486011404f806306ba0d2c3038d8d255e3a62303c6070c2636b42028dbe8c2710642038da88c0f363c6c9840d1b2d018e03186130486011403895f307960d742a881d50c0e430c09380ad00521fd491291888feb090c1ae834b03f207fc2e782868c0f16c46ad84251abd018e03185b18bce))))) (q (q (q (ReplayFast.packedGroup 6 0x90c1fa84191fc90fd61e58ff4877f090c1e4840d080e3f9a104c20907960f241df43d787ae090c1fa8405086f0f2c7fb43f5800a400a1ebc3c91fd10efe17d8e21081a388a17dc419080e38aa119c41d08224132104c4210465001617d8005041227a41bb8027003a00541e480230262233c0c9858709d6276435193e885f70bec748877f10fa476c351877510fe082412183cb07921e5c34087330df253c44dc42fb800a08244f48377004e007400a8023028e0bec35191db10e221ec856909b0b0e06544ec81630f22233c0de81c3120a424c4dc42fb828e0f242754209800a124412183cd07920f5c21b84410aea20bc4188839215a439c85a87531d22434c8ed9373028e00d405786a30b6e18c423794bd0a72232499180b112aa144c49382fb13120b5c10483bf021e0ed4a5f89b1037e23ea1dfc3cb0792386470d420985ae22541e583bf079206449a0965913c6409c81983f5041254843f845138922001421b85751062439c86980af216a4dcc3188e91028e0f248ed86a3297a0f5c4648243044e021c00a801d0486027c87388c92646255485a93730c62476c748859307960f249ef898903fe0b646f98df6886f12b41ebc00509220ddc1e481bd038615d44178831107242b487390b50ea63a448ed843705ae144c9a883d71361144e1e48512886f439c8698e9106ee0f2421b851387ae23ea21bc3bf073606b407981ab026e054c1f9c1d103a61e8a002c4910486148c29685771062439c74890b523b6133435286a90296434c01a937310721d4c41987fd105e21fc289955f077e1f5c2198435086e17a4304876b115e2244999863d10a21cdc00283f3085d1dae85a93730c62476c35190e721a602bc74881470b260efc00a860d039248a417c81fd295e1dac31e888d128e250442892ed0db242fa3b5d3232c3222e2306c37928f11826098824307960f2404886811fe517a624882430a4614b42bb883121ce3a4485a91db099a20bc3eb84332abe17a44b68965095212442bb8831216a4dcc31888a726664f7c49b45e98922090c29185e78a5a17562bb85a5905e166e43f92a68a47144caaf84910b42166c2c98027003a00542d283c90046148c4c8812f0262023c25489d908661754318863b12b2514414289310006048cb2945d58fb64dca289d55f09220ddc28983df0fbe20c42bb8523037a070c4829603137117266de85831bad16f63fc8dd88b73132c3eb45799cfe15e4743458787920f3c898829d0b0d16c605d92928b0f1574a5643dd8b0e160c2bf83dc8b0f0f2482b8d931b2214422a7c38f0761148e46780a3132114462be858121b913b61bb90e7216a517c86943d7a1ce42d49bc8e9086af15a4af6424387ae27341ab88bf093a0f5c12189cc86af0f5c4e68357048715d41eb83c9105e20c441c90e7216a090c3a98e9121a6476c9b981470d4613ac4e38513099a414c6cb851086af0f5c4e683cf0922148c4418783106212542b989c109da0d5c29c81bd1ae223ba291c49106ee0f2487390b521a64dcc057945f0c6211ac4e04513a1ce42d474884d523b50f5e0e283c9079e144c4e0855909da160c1eb89c709ca0a748984515828e4fba1ebc55909da0f741ef8dd71bb20f5a289c8bf06ee00541e48023088202ec3c880d70efe21f48ed86a30a26271c3988e7907be3a1a289c3c9079e5a4a288d55f130213144e68705079241746ca90270a22158c28990ad0e6623bc4d381c9212604c49e54513837e06f44d388bf0d924ccc4b5894b21ca4344490832d1335144631880af079a0f2423789c108861f5a276c3cd07924cd423484e38c6211ee057923887bf133c26893ee87bb0f246d18da507af15ec86e4357879a0f241e7965b0aba1394a4584690d4618c4a6c4243a16a439c1e491db1d221a8c0a384d309d6271a119c3cb0792109c20a904a841313541ef4135a026140c794412383ae16ac09180152439048625b9475257d0246b15963681171b3491f406b9d3203446c64069a00a08dc7ea4067807e0f72019c5f91069000e00180331ab5018e371851a80bb35844184033806617541218d8d06ba0d2c09a4039904a345a001c003048600cca76854d0a7e337a016cce71a7d000e01985d500061c0c1e4870122b235ac01985d5005a148c01c40499aae35cc27b8d5e800700cc2ea802d0a46019c6af80330baa00b429196c30be6000c0318d571a9e34fc1048d72800716c40248033048653b46c680631d32493c6ab815f098a0b241a5835905ee194c28a8d030006373a016ccaf005a00ccb61805d0bfa355a02ec02d00ba16c46ab405d805a355c01985d50792018c381855106be151c29f81d5229a353c69f805d108a35ca016c0332d8600b46b185eb012100b665786010092090c031805f291e153c034808b005a16f2034c049048604542de404980d232bc12180331b1a18c41ae834b050e01ac6ab824300663634318835d06960a1c23d8243006653b402983c906b215340ea804880d7090c0198d8d2be6034474c404980d6048405391610a22474c0248144841308c43f540698c62124401996c300d2179c2fa868680d300ccb618069048600cc6c6835d06960a1c05784912d86018c37f86870cda523c5908b5706ee068ca4292a680d317ac033cd6b007311e46ab40338fea3b946a9803300ce018c01c87f50bce) (ReplayFast.packedGroup 6 0x2bec566955f15e923be30a91c28a63000c69d82d31a11017e02f84150a6122767728d5690d7000c6954867a2960eba432cd45085210ac6df422180de1634110484f944e03ac55242a5854a19ba416c12f01b11fde24e857483374f540d140a7800a0a1c14180a7229101ce00283a304b60aec86893f1033659ac0d9802900e654722dec355068e0bca029c0531b1a48a490d427183be09c2067c0050192033a1e5c0050b9e154a02bc00500ae023a1abc357079639fc2228e7687971124225905286af41ec742844720b500de1b48ebe804f4a9c8548862800b009c3ee85930009009e01b8005071e009c2de83cb215a21fc97686d106ae424c0b1852106d2272427d8ebe86af0d5c01b88ee87b70d9497243c989061f5a1abc03707b6274c0028357071e0da475b83c88f9f0da41fac49d0e790d5e00281c10b7a0d5c1c783f510721d4cab54593871e55aa121c4b10ade20bc43f88170e3632e42824005800a090a288c38f115d036e2b987390769008e856887f21261444976401d86d645ea00aceb12b364082002c01d038600140df87f710ca219c9f5878911124a9a002c0db06f600142c980150046449c32896750e5a1f3c0e1882c8f9f0dec0e192a10f9d20b630e81ff22d11f3e90c83bc8b431ca4668458790d6227411490b881b7070c2d081c70b7a036c24885868b43070c0e380db0e5a1f3c256458787b64cac41641e9aada446a00ec39f0386001400e802303d2537c1a381bf26a507a6396884e81b700dc06d967503d1036e0e385bd1262241480385a10cf600dc00a802301b6161c74049058c620014344872d006e24122d0c0050b42164c34586870e5a1972482c9c1129618ec4e9474b8e961c32474c35d12092356b2a8f649173000c140489d9f2608b47ec4005800a009c2de40058cbe24dcb16865f000a24dc474889d117226ac18b85750672235245cd62d1171227649b80050cbe2272474c9370cbe070c0de962d2c8e23a249bc0051263125424c89c0925b40f48128409206122760df81c31139233e0ef8e50841307fc1414005800a082433c87ce800b001432f88ce924338a44908e30919f0f6c18b88cf073606fc3fb4929ab864c1a002c491041215b4002849913a5249e1c694629243102471e490b81be02bc099490580060a0a47dd321263d23d61c092f491ab4d5441848cfac5a26f2464c00306ba0d2c141489d862e15d419c839b106222749aa88f4917f0e34ab548af86d63afa453c32906ca561c95b489586f20ef2448c2bb1cd522360b5850890db0da4b58486787b625ca432c3db11a9213e01b81e89097200441948458e720ec2416c8d52646257a3e7c7cf0fe6449240ac4950ae91ff685692b68ff303b442147f787b6242a3fad03f07791fc6001921c879f0e94922435787960f3c1ab47ed8706194438947eb87064aca3e7c4a90413158410444dba9f2205426d45c98b9258f470e479784ae03d498145e9857617a23b5c55f0e5a194498546a98ca24592304c1c3013d17a6360838105ed1726b2084170846408a2dec03713990f261e483cf0abe139a2d4c39d0639161e4e080c3129514be1c78d108a23058cab44465906242d49754437865e0ed21fad65b0ae50f7619694b887af0e2475f43cd894615d21dfc1632125091e3639268848b10cc3e94243806e269a104c3cd07924c62013c0370412009c122824307ad091600e8197048e1192013c0370412009c2c18ce90489091e097808e848b009c2c18ceb07ad009e2bf85a9004e007400a80230252041488181032996090e37f81e8841300dc104824313a64b1439585850ace0714477894b003a008c45f8103298e03ac05c8e428413156c0f4c3db13a504d609a8ff680b3159428e4037806e082420681e900b20f247f34059806e082420981e907923fac3408058841307a41e583c91fc907a601b840708320fd402c8037083e101c1e586811ff101660f4801d002a10dc1ee803704120efc113803703d20f2c1e4851120a2107c0c8819320ee3d0477f8247048a3dfc7e082d30a5e0162288c22707960f24203841320be06440c982451e723be49b68fc0877f0f2c1e49038841300dc29584f1077e144410483db13f1144e7fc841f1fc910de1e583c92d3d00de1e48437006e144a096c5650b0900de2de81e90b0e091421b82271fae3e6c01b878d021245d40c895de806f0f242de81e90b0e3fa41238f670b92403411383f7006e099c732812d298d161e21b83c90b0d172633e867f21160f2421b840920b916f600a801d03d2027c1e583c91fee04c42894587a01616062048fe88a27400c2028fe887bb04c404f41e987920f2c1ee962b0a2607a2291cfe908163fda289c6810f2d0f760f485130d020f74291451387920f2c3cb43dd87960f241ee8233880e104c71342098d7e144a0f4c209046500fe01f81e88a470f2c1e4961e8a270f241e795b08a2359644f8852913d10f76710841f1c5d0f5e1e683cf07ad08ce1e583c90466389471684051c6508ce1e583c904660f2c1e49053081641821edc243000a0efe1df83cb079214441ee83db0922160c2e484071b7114461df83cb0792181c24885830b7a101c6dd43dd87960f341e483cf0a225a7c1ebc57f0af615521dfc3cb079a0f241e783dd09225a7c2c0857d0c0e0f6c2aa400587920f2c00283d7077e)) (q (ReplayFast.packedGroup 6 0xc1c78c484987021b04a6445978b2e0aec2cc858d0aa1211e9ca932283cf17cc891862503cd1a6603b914e81071a6404186ce906f11ac6be8f64906b0dacb0147f59106222487387890fe92096438887b215a426c3fac1ad02a73a440a990d28f331cc430e868a86b30d6437f834b00060bcc367478d8aca4752031c565096e018a0bdc17102f6033a3b4d2c90ae10016002938e8eb700149d44759800a57d23a8c00529b9061600281848d9700148e946b9800a564235bc0052b25182e00294b48c0f00149da4605800a47da2eec0052771176e00287508b8b001465645b5800a35622a9c0050aa516b6002875a8b5700149784551800a48ca2a6c0051a2914fe00291a68a6300148f844df800a44d2200c0050d950fde002934286a7001435c40c7800a031a18ac00522bd0b660029158856f001435b41e7800a137a084c0050b5500a6002802880b70de43fa40498b6a1da47fe40399a2215cc19c90428063011c1f34001800201246a78003046e34aa016d1fb06420872000c02d1dca00146af8039006200b40eb80490c02000c38185510e02151c29f854d000234bc2ee805b0212079c2fd85ab106a16b416c9177108e44f441285db1a1a063c65441e7800a15342a880030a8e14fc697805b03ae1c0c380851b16a61be42e891590b5634dc108866917d904260168d5f000215342a880030a8e14fc697805b009200e4018860106960d6408486d10a363094b3186f8821300140168d5f000215342a880030a8e14fc697805b009217741e180390062075c10187030e020d2c37f83591a7617ec2d588350b5a173417a91771a6a25ec6148c25108e14743738163044a30248b2839517020c5431a82b7217d016e00184f109ee13e469d8db71a1900060028049005a00e401881d700061c0c380834b0a8e0d642a685b5021217448c685ab05e6175c2fd860b0a3621243c78001165a30940f382150076302436d8d088003001402485b5005a00c4380870303ae00e408485d10b56175c3058847227a21243c786ff231a15342a385fb0a361a8c6af835307ee468c27b800116a6323402d82112cc22fb42cd887087ef35fc1698cfa86a714c46c54109800a0124016803903ae18043818701021217342d585fb0df1042602485b51abe00c4084893705b217748bb8847109a44f4200882506a6063468b435385aa455c691818f198d0426001835906960bd402480310c021be4368810911d22e02084c0311aee1ccc60a838f00cf529c97640399abe00c40248d77021221ac2da80391af6363c11b85dd22ee2124423884d0f1e44f42008ffd104a455c67c8d19031e32d201cc5b500ce35fc2ee8039047232c430285dd1092211c890913d0fd2209467b818f1a2d00e62ee85b50eb245dc8c58cb1108e33dc0c7913d0071019e11b926306a6019c3ac8d5680cf16d438085470dfe153465b8cc71d3e45dc164884922421e3c0338f9f07ee131436785cb0dd6330c28d8cc90c7613dc6464353846e48840c98cf282133b940164031809200b46af8413113900b602486011aee000c1ae834b06b200b43cc824f128e219408483530062181c6548cbd198e107c65a85d1231a19fc41b82f3194a330c65182890b89181e001835d0aa20d2c2a3853f06b2153421584231a66374c6cb85d1231a19fc41b82f319fe373c1448cd70b8b0b4c1368b1086a736142158cb082135b44655403180060d641a586a305ea1804127802d06a600c46548cbd05aa104c3038cb701520c746538305165100c6001835906961a8c17a802d0856105c6998dad0062250492085c50f1a02a4084881d1a3d251e4a38147009218040018799049e00b437f8b571aee1cccb4c8b44928f35dc024802d0c02000c3cc824f0dfe2d5c1ac834b05e62cb416c86a306a61bac18f8b3b072a1ccc5a2832929cd1e660c8894b00060124300824b005a35dc1a583530dfe0d6418e879916762d5c4a38b450da21bac976836b05ea222c5968753065252e23cccd770092252c398835306b20c740018601049600b41a5819305e6353c6af8d3f19e6344ca71852b0bbe1e624a5c7331aed251e1a98359063a2cec2a3854d0a3e34945a949419b0a0b546e949379b6a0b546bf45c586b20d4c18f8d851a8e17146ea48ef970a030c61546079992000c6548cb106a60d64655831f0b8b08a46ba40499ac617146bb89370de214fc2a680490b8e13946af8d6f0c0e32bc6a984cf0842308a024c7010e0623bc377893706a60d6402481d7063e1ccc0eb8d4f290e5a9a024c0050e021c0c47786ef126e1bc42a3854d2a7216ac28d85f10c0e0124a438b3291df0014afe88ee926f000c1a5835912631bc417a46078006353c69582d51add17166b18d770322064c2e280410256477437786070de20b62303c54d0a8e147c001835906960bcc6a78d5f06a60d6418e8d131ae60c2427d8c0e8b8b000c1ac834b05e635dc1ae85510a7e1534140867b126224dc4a091df09ce181c2e282d917022e141e98d971b3e134c67c42d980060b62303c54d0a7e139c37f800306b20d2c17987010d9e1a0430382d985b234b469c82d719d9181e5c0893b2a72181a16ccd8905aa0b6467b49418a7e15342a8835d0696000c140835905e635dc37f8931126e477c5d98b8309ce557c5d649378d0211b2498c0031a56334c1368d66920b) (q (ReplayFast.packedGroup 6 0xca43b2c36b0eca1c2a458c5271d7d22ae3a9961891430da445048a5a97e52dc98348a18762595c3ee87e5015e42b440181ad0aea037c248813290cb0e2c6b64515828e59f207dc1d703b20e9c07d439d8d02411208bc7dd28c5040608b83b4805f00bc080834303b6075417a82f3031a1b04351839d03ae0eec37695570b0e1454499484d831e0eee1dd8609109a3c82304c30d10ca3e4a1ddcfe110ca3caa1cec101005e0e741a181db03aa0eec48b82f3032657f21ddc34303ae0ee60ed81d505ea161c37883a183ae07547b896a31fc504061dc802f073e004c0108101126a070c45280d5299d040630483b9005e0e7c1d081d707764c1c3d781c302011ebe32f801487771824444878927d622ac444878927d600bc1ce83bb038622c21ddc8890f124fac441802f070e0ad4ac783ba8c1300bc1cf839d07420e1c46c88df11c6237415a860887730ee40174609ab1e220c95343bb83862282017c02f069651da16ac1db03aa1ebc17a402f83b2076c017837d05a900be4e7802f0776187430443bb83ae07544bd402f939e00bc1dd46098026006c30443bb83b2006c0ed836113a6023a017c3bb139e00bc4e98e7103aa09b47b84b339cda09b47b649d38026008409580d4939f00bc4e795fd03ae07544e993a71219274eafe801300422ccc4e98b3b038603524e9c1d703aa09b44e94b3b83ae075472b8de704563942599c1c3113e4c8c3ba90ad037e235c9f59075121d273e0ec81db07760b561b081c3139d04560ea961a805f00bc87a811505a927e67b68fa10456384a07dc0fb054d27c620d923493b31bbc18f45a983ae07542c3867b1fb50b561bc82d5077622ac4ec81c303aa22840c881df0b5222c44f4c32b1ef527661bc82d5115607540eb81c31142077c4e9cdf11ebe08bc7a749ab9ebe381c1158f929157070c45542d5938e070c44f4115805e43d4086859d0026006c4e99607022a19f422e845705aa555c04f42d583ae0754126938b0122247a08ac0130042043406a837903ae07544ec95fd022a394472b8e5d0452244c49982d51c050456afe81d703aa26ac46a811513c7381c6f882291bf527664e3810d0026006c04f49d38776407a4e7c0130036008406a808e937b07640ed837b2c42584c1b0465b8cb60e0cb1049a987420df487a493f87d2139a103c37b002607640ea8021040e588249dc5652b8923961e989ce90e74a9c850887291330ca41da4451838e22640e2845111ca26ec46881c1120e0e34694955891e30ca4475d57d29ed230685a90e706e22302472c89906e2071439888eb116a0704472839b11e214e42a2857b270651243c189a921ce434c99180af128a194c23648f19aaa51244d448eb8e6222640ea83712c321f7c87390b5118353a4a7f4899838a11444558993038e07044bc940911bd16a60eb81db0b51213e14a884e864f0ad443b418983ae076c1d281890dce0c9a228c93b0e4e070446081c51132071c47289cd11d611444d888f088a3004c01280bb286e10cc24b877b10021144318953311ee05840a88e4891831c9c0e289cd038223ac49f89bd11812736009802101aa1fcca6948c191824b1445048c1871a1c9c4d88d6d1181271e30e9556937b070449d88eb137a24fa4e0c38d1a5126f61c683652af526c62ad8d55094e193c96f493f838a071c0e08727116a004c00d8021020603ac49f87f301ae26a405d8e40927f22d4009802101aa251405c8e4091fb3c4c7c28f8091d724ec393855b03ae24fc4d8834306a21c5447b86a3038e239419488e309de23f4258827d0a5223aa4d8c1c711ca0ca419788e311ae076c0eb831d032257f24b7d5330cfa54d249fc96f038a24ec96289bd038e075c0ec89c7073624fc4a2899706de02e44d88775215a21fca6294bf27d60c2406f953f12cd24fe1b28329127e02e4a8489b1802627040ce814713612726195832f132d271e009802101aa26f40e387270ab6075c00d81db063a0c7c0b181912bfa271c37687110cfa040c6f649c783ae07546f7891b121a0e348d59322937b071c0eb801303b622d4194838d11620c740b1818d035626c44e3496f92761c9c1a18351070e071c0e2896f116a51144de496f92760d94393834306a20e1c4e393d513820e8ca7c88c527d625ba4e3c783215a439c3ee9559137927064de832929f226724ded4f9135d13be0bf84ee92771c9c0e381c1038a25e446f88ab071a51140e288ab264650dc49d49b98d7e42da49dc93b0fe6260a4d8c7270ab654cc35f84eb09d24da4b4549ab81722432189c3290625269e194959e83db026c0f682488d9b1b34913499b8bde21ba4c8c2ad0aa60a9a4c4c11d264e15d217dc0a314f508ceb15961d05f608cc7104981855a52cc303497b8496161c48648e9857601cc380800311d216b417a4973802e003406b496d848e3a6470f4535889e14d426c496b8716573a4b2c38d27a64faa246c49b07e212324afcee71d9613e47714955871a0da4851464584c619123c0d51f0f021fda4a7d3270239060e25f81830a3d252e23984790fa6220c38d494786d64eb21e5c25b22660a9c87983cb050125061b4935b076924de87390b52a5922760a39694889b212c226486ba1ce42d474890d50e15136eb37886284fb054426d427984f209f41b0469f8bda1a7c084486586120c147d1484d9e56) (ReplayFast.packedGroup 6 0x200c8698e91297e028401a87370eba0714062881516950cce1d1933b04b60a9c10b83cb2266197c5a98cf119460ccc1c68c2305464d9c5b4852b16ad0cce1d1933b04b60a9c89988e9042e0f2c32f8cf1071a0bfc8c1930724ea2224aad87750fba1e24488891521a63a441da94bf014204dc01a833300c24782651c3a32676096c153913311d2096c6788a9707464cec5a98aa32266197c612c38f2ae1308e0e28b6a981f0a14604d4ed08d5060612d8cf107464cec5a991330cbe0a9c10b8b5b015e0f2c063819906c20d8c1bd8c0904f6434cabe877511060e8ca86871b0e421b441c7832103022a6a604cb4d03460e3c966406980d23d925adc3a30e0244cc381825b054e0b6432688c887970e8c1a282c10586031c1e54b538746096c15382170dfe0e0c5a980c70332546a5a9c3830dfe0e8c12d966b1d5e0f2a474c37f11d12d460a88940969f0da48bd49f3969e2d7c4f9887f25da2cf63688b2f8e4a54f24f9c38d169e2d7c4f98b3d01162cbc1b29258969f0e341b58b4f16b64964856887f21264bb427d917a969f27cc59e8b3bacba27de77284ee93e752045ad89f713e62d7a4fbc4b70abe26e466f8147165e0ca44a049f3a9022d6c1b493f92b2e18c44f99351065253045978775048e387c0d18d8d015e48a40138b2293e712dc3ee87df1af214e449b49eba7f250ea4f3c3a306aa0b0c4c849e18e72518a4dec365137926a61b289a88ff312743fc43598e020d6213cc00304f126c639589b093bb065c86649d38006487a096c55702591a7e0ed869e9373157c4dc41838ad2060a4e7c37b29bd27362ab929e81170e0404545dd869e17724e4c64726f90b2e1b982ca93870ddca964551874615424dec3292b1526a61c490de93470dbca7e460b8746182a139c37504e526861c893f2933b0e6485d45dd86ba17724c9c2c30d41263ea8687dc908b21142b9498b858205c40f2494d870625324c3c0d1289d260e37f958491e30da447848e391c64d42166c2b5059925d64de802e85bf0ca415a82de929b1944b10489786d20544a0c46a987061aa2144c3692831023e0478383021a07640ea865105121c944e6408f821a004c01080d512ea1c944a6808f0ac2224c4c180a30c9e1c44b3b86a3131e279c4d388971341260e24e897512f70da4b17497592ea25ea4bec38f0f9d25ee44989b5265e25124a6c94d12eb59d4047494d912642f2489c36f0f2121964e48979065a25d2047c9c7011e064c4328913129a25760eb81d512a7394472b82291cb9244e0ea890d1246244c05e8e511c8e0b4c72e486583b607548df408f938e00bc00d808f11261bfc0eb81d903aa254c4a68e471ca22cec497891b121a248c251884301be25741a18381054e244c48782d310c9257687a838712f5254e4a9895c92f724bc48d890d06ce1cf24aec9c703ae06344ae8917121a248c05e8e4c92bb253459d4953805e224c08681d703b650c248fc907270523de3ee956a91bf19cc1554893a5ee1142412c1970dfe26a2367c3771d7e14ac48f458b8d561a9c2c54189865a0ec2012c025098a0bcc4c7899311ee1b3c4178831215a439c85a90952876051c35181891316224c0e5889711be0e340d6909300c2059c0a946cf91ee13144a986cf0d462094a1d495383ae051c84a88970eea13bc46f90ad10fe262c849857311cb13ec6b246cf91ee0da436788e503451b3e47b86cf11cb1dd485688e50313062425b90b70dce237c29c83bf0a3d1b3e47b84c506d220943679372904b224c0eb81cb10e242b444b84ef11be262c1c681ad212601840b3882491ef0da44ba83890766251c3ef87e521ce42d440190d30d9f1b3c472c8e5131523ae295857291cb15cc295897c8d9f54b42ae8983089215d2012c5950b4e1b3c1b481d711ca00944f5899329f2439c3ef88312d2e27cc1c783b1065213bc4d14025804a261c1b488c511be225c4ba83892832231446f889712ea0e241b488eb2d4a0ec2475c8c511be225c4ba838906d2075c1d987e510064eacb4b84d3131605e4aef48c586d20e34147d6a507650096012801302c20a3a44bc1d703b63352147d55f03ae0a3ca7483291062267427789e10ae614ac4e1428faabe0da40eb81db12ba0a3c9a894b911ee33544ce428faabe0da40eb81db03aa1f743ef90e7216a4254869943b26e605340a482d1051e06f466a88c5133a4c8c4758952851f42b444b81cb11ee0e34a0181ad0dba019414780a104d64f824aec1d703aa3d4476c8fb091cb0bcc4fb898f2abe279a44ec369071252e444e92da8a2b1a8c28a42f3838a0bcc22881d51c3e15943988d550b2a004c1f681d70036271c4ae809f2ca625ec4f588e513b925ee0eb81d51bf225ea4aec1d50eee24ca4a6c0b901762532483c36927a50b561bf82d484fb12c413e489d8d461f7c44e82f885e70bcc22881d50eef582c351969b05f10bce0ea84511c3e0da40eb81db13e627ac1c784b10382241c3bb89cf05e60d0c1bf831d12ba058c0d5878321ce4c8c0e288d085e70e3c228836903b60754179814703421dd4856887f0fae06b42418722939f27cca4089a28eef075c0ed81d50da21b6c4d18323063e058c1a181ab05e61e0c0a3877692f70e3c1b492db25722502134c7dd0fbe1b7487382692cbd24d63a983b491c71f74856887f114923763988d5491b3)))) (q (q (ReplayFast.packedGroup 6 0xe6c1e083c7078a1b2a451d307113b11f4a5f489b887200a23edc7db0f95146628c81aa8a2b42d48738e910a2a476a406c565232d156608a802507c6139a1e0c1c50781146628c850689431a241e1c6b103ad013602690c48783234439883c10ab2129c46e85450ace0f0c32796770caa22b44d843c3878e0f141e1889b11a61f5c3e988711106476cab08d6487870f0c1c684a1114627441b586b689430e34406849b094120361c6836b11690f0e1e188ed11fe126c8339081255a49bc40643c18782230c1e089bf038223cc24d889c91a30f042b281c111a21cc446e88c311e6277c2ad858509222272468c3c10382159446e838f06d6230c47988b58d6e2272456d62508cd22ae97e880a91472274476489f87d2273232dc5570e5616142a186bf2ce25a3493c84e88783196c1e0480da10e13ec7a2465b878e0f143eb8775286e20321e0c1c507820f1c1e2865a89431284484489d871a1282449c5f905f90f064e883c111a521961f383e5001a48aa250c0eb10c90f0625083c0911f22b44b180e911c1219e87393648b630aec4ed43c187820f142d8943690cb0f0c1e29143035921368579382901b0f1c1e281c5258a228c8f490f08fa32034227475986d64d423a8c4fb261d1b2e0e288b723724e0a35cc7dd117d1ade1e383c50a6e1e2c3bf81ad0222068a32dc8ab0a6d18662b492be83df07bc30c82528c170adc0dd4607892a2a122edc0a3152116ee1c7825706ce219a2dac25b068a0b0414190f3009600922d5c5ab20be102c83b45ab8846105c82845a9879a447448945a784b6075ca1794d68b4758c4a14445d84523e6219ec45d2bed066e19e826b033516761cc849d0b2f19a418b459586ce58ba2a8c2572515153632886888a7f38541178fa485f70bec613422b8a7e386c1158f768a7f08a41178df68a633d5c11a8fac809f013ca8a44e3a1b22fb226fc6a10b7614ec2a5846d24a1004e009891c82f7004c0bd41e78026079a267c0130b2d01ce0098072814f004c05340cf8026033a019c0130065114600993868803004c3ac43f780261d420c2c01303090ee600986ca8743004c35c435380261ada16ac0130c150ade009860684f3004c2ed4207802616d20edc0130b550766009855083af004c2a641d5802614fa0e5c0130a61045600984de8213004c20040fb80260fda063c01306a5023e00980c6805f004c15b402980260422012c0130051006e13c81fc8027004c00d802f004a0d8c1d081d701f607542c386f1071e3adc17c402f80360d0c1d081d701f607542c3859d03b2076c6118f930d0219d47ea82a90dde3f5c18f802f081a47447e9402f81f625a41028998804b006c1a180130756075c07d81d50b0e0e840ed89d910c90086196889c80370e840eb80fb03aa161c0ed893103aa07640eb80fb0b0e0e8433d82830cea1a0400985a30b3a16540e585a70dde224c378801b065e16a47ea8fdf1ebe3f747c98fe10b6e077c2f1861f0d1e223c4a48959217e127c42891b680370e8439280250027006c0e180210026075c07d81d50b0e0e840ec897908a226d44d2867b0d020a0c4a281df09323d92010c01303ae0ee407d401386860d2c4ba802103ae03ec0ea85870742165400981db0dde1bc470f831f05f226bc4cb802f022a27e426783eb2ca500be0eb884c80430d0c1a5897503ae03ec0ea8587074207640ed86ef063e21944cb867505523e4c10289668037004c010802f003622d43e8837b015e035cb10865b0c6248e4468401b805e081c017808f13760b54047802f121a07540ec84e305060d0c0eb80fb03aa161c1d082270026006c0ed86ef063e027c44f44e389c626ea486c3a103ae03ec0ea85870cf60a12017c0fb00260084017894501aa22d405c895c91af19a43cb489f90ca308a412c5612a890e861d080fa8b7f134c01d85be8d9f0d94b17447b8aca44ba07dc9c701f50bce13483ac81f711ec48d88d7104a24cc179892f113e03ec487838b0d9d227e23d891b104a235c49981d703b6227c660838919aa245a44fc47b12362094179892f19562432412c8d7011e06f444f447b83aa00bc1bd81d9050618c446b8825126611ec3e848d79246235c48d894d005d235e46b8369071a075c1d987dd215a21fc4528027121d248e46b8cc312360e3449982f3125e1b3e660890d2696248c1b593ab07661b3ca0c86a32d4a24ac0a394591249330e49981d903aa00bc3e8837b015e0a0c318923899830dac0ea83b32afa1f7a3e8c1d903aa46f4017413b82761f42364d43f0d91224e44982f2997b0cbc6b64cb981864bfc8784cb7a63e23ec84284231c6d32d61148fce996341247d9822d1ef532be31d8946995b159446e4caba65e227a654c38b07e9329e364859b8b361f72652d2b125d5328e15a87a29847075c0ea89aa96d312dc8cb96850a392d6e6c6804f09d52d4e88f96448c4b1a2c312868c96931c9c8f5475b83ea1d6a48ec0ff01fa00a40c295289233187448ac251008a092a3f8c06f008a174c3f84911826e018439b4049846e012242fc85510bd16fe09b85be91d31b8416183208797185ca7d43338dee11c437e4181837a0e8c99d825b054e085c1e58b5b030259ac1b0837b2266197c5a98cf104ce0ccc54d9183169a4d9c5a4839b123a2464086816302d2059c19086d10e46220c44490e70f12) (ReplayFast.packedGroup 6 0xef41a78287015e434c3ba90e7215a21fc4188575094a2bdc62593eb09c5203e407802e92931294996480f98f216745f1425984b2203a139c273137d24be1bb944884e700bc0df89d1125e300464a8bbb12924f94139492f938a24bc075849d12c52746399802f06f60ef41a689d11802325458589d5a8421fba4e8c9c717ea2bfc9f587831fc63584a748c2c938f0f3441890e70fdd271605d80b9175d26fe4df8c6c8eab1d549f549bf805e31e45f184a3017603b44b149bb8e6251fa4cdd0091d624c1c23c865f2002266c34549b7892e03ac4ae49b58c3a1bd24d7d51f1565269635788611041266631e891190aa203a1e0c3c11221162e1e0858a8feb0f043fa41538782054a046c3c10119265e1e095208e7f0f0439f400b8782002a3a3c3c10e8d1cde1e0873680130f04004480f8782203a411c3c1104520861e08820932b0f0485f474587821d121ecc3c107b1261612e818492ff219c3c149798a8620f24bac611274125a61bd91c892cf1ab4ac6427384ae09ca464c3a7032e194c1bf825b232248a49c888c901a6075c9f8898092c7425c869495da1d652fa4acc58320b91796332871b0bca121a41dc61d1075253615a92ba9013554440492a692934c8c3f78bae928b1ccc44a493daa4a17ec10686e890bf46dc42f86ae926715d46ae882e926353cc418492f958a1fe4559492b83be27a2492c87f28a5248e1d3817711d2086419085b583b616d248ec669092a4aa248bc631197123de30e93ff0df522d624a81238866218c07a8669228100be0918a8d005e22d2479c38f06ce5182091c8f30e4a048a479c91714662a3c09188f70e662914537891d11e615d248ec831123a20e248dd567106124260eb82ac8247048c547891b0fe62a0424a8123151e246c3f5855f150e19442ba883121ce53e46688a5482470ddc4848a6f024658ba48ed0e7216a1d4ca798e9123b60ed41bf82d714a9048e0918a81093e29e2350c4950cd258b2091c91b0ca623dc52288c9005e28341d3825b121229bc0cb8a79093258b42ba865f1062272434282a9216a53ccabe861d0c2211c430b91db068a0dfc13d94ed02461a8ca0786a0923728cc48bc90914de23cc2ca4909805e06fc50648f7873219a418b88f3893229e241ac7df1069238687888d3a23a2052465c6a3107900be01780271489231e1cd90ad10fe52ac36e41f983f24a045ad47359d3213aa15cc25b07464344a159391119208640ed413d86fa4a52017c13d14aa0e6c465836f05722a3439a8a6f07661f743ef90ad10fe439ca6294bf0e3e1c84a7c80610bc22a1c4638a8f073621fc390865f258a1cac51995cf1502193ca1c8645094e1a0c1a18347005e17c4a9d48c787820dbc1d987df21ce4eac4a390d31d22187c05095210b151cd615c81c715190ae609e8a5506de0e6c15c8a6f07661a463ee90ad10fe52fc4638720857304f452a82b9151e18d61be930885730e6c15c8a6f05124eac61282d7118e543a15cc39f0e66537c7f183472ada1dd443892d32cd904f64708a8d027a2a3c1c088d314660e6c15c872b287223ca09ec8d314660b24465813d14de0ae61bc873529bd04f61e083730736518c4a393ab0fba18e431a819b215a21fc36e94c50e3e1c8409e94ab0d22178415c48f39502573c53748e18ada069c30681c891a70e6c1bf860d14de0da41d987dd0fbe42b443f94bf0e42231c54692c529e62a3a463c47d10d922f61cd96571a9a588a45ac1c11419223e1a192748d971dd4417887121a6517c2ba46b783d64c6a2c9c09d026513864188814878f0e0c3f983e52bee174438943c58f06220c45143c18d96164c1e083c7078a1f4c418857523fa06fc27088b507361adc0e188bd0a5a231a270c59309c206fc39483c7078a1f4c3c1888306720dbc1b9871f0da21bdc36088e1127a52fc4e781c3111d13861e283c707821f5443d84e126e61f4c41885750f06220c469891b067222b448444e18d960f041e383c523fa1f5443d88f30d46476c27089ed0a5a2742270c6310d96164c1e083c7078a1f4c4188575122e1dfc394837d0b42138447b849f0892068c1b7897e91ef2614a7c89d491e718c42c988f30e5259fa479c6cb0b260f041e383c50faa21ec48b877f0fa620c43998333138a27441bb85168d97164c1e083c7078a1f4c418857509221f5443d89170efe567447b81a10346051c05788d323b61c34a2f86a30c6258d43658e89037e23ca365c8f70b265674469839b0e661b2a469c91b12120e6c469491b837e164a469c3c10b260f1c1e287d3106215d435b88d291ef164cace83c7078a1f4c441833906de0ddc38f89950da21b1c39986f691cf1c9437b86fb0d121ac445bc6110211164e1e383c50fa61f7c45b859307820f1c1e287d3106215d43c188831146239a45bc1bd07820f1c1e287d3106223dc3fb88b6805f157c0178710922f0f1c1e2853691a7070c469490f87ee1bd430b951300512436161925a920751cc66886c102121b8c37b48ff965e192431f88f98dc61b7c01448cd84c206121e0c3c1119a26dc47bc3c5078e1f5c1c788f6919b070c1e088cd07820f141e385370f1606fca8f890291db0da4a0248d18efe53e2461c25f04ba49fa45ac8f90a5a23b2456c89d0e410f060e383c08d970f1c1e287d30faa220c43d95630e3d0f061e081c111ce)) (q (ReplayFast.packedGroup 6 0x15b425680d71bd9100e2ae8a79079b1b8c5374161893a0582104c7250fe50586104856d095a25ec2ba882f10fe100c3298a45097e0f3406580d3004a058465b8179151a1c7c368852100e2065226ad0111dce13547f4440382f2194c2b483a701ba224c20183cd01a6182a65bc4ef0426541a522c1790ad2460428e86e3250a1c6e22b801903290f36a098284841315a410487250b4e0f1c3f587ed0a7605e48c0851d0da21bb49428cb7199908264bd820912f605e42ba882f10fe15a406e88930a76152c25f83cd04b629143058cfb2cba26fc368871a879b037c2ba8831216a439c67683cd0ca611b467580af0a5a4ca2104c387074e0c5c1e6865f04124832681d5070c3a5552104c653069e0d0c30e8617181e0822680cc6329f23052449c1790ad24604449851c99ff0fac8484cfd9c0a011cb4f4cfb8362148267cc6512ce133de1c78721054614b4529955b15151d562518754935f20c441c8753135d33ce3c190ad0fba26ba677cc6b138e31da675cc1918ee434c4d18cea99db318c60a955f18d133ae7b280af2c2d33a663089c718d1303e069954f181d339e53b94f9149d338e53b8cdf949e557c53e4cdd8b6e002266dc5a915e5335e194832699a72a3438f4ccda20206a2665ca011416557c5084a5594aa032c0124cc990c628f2315c6811f390b1e8cc82c70cdd10fe315843e998f07ac8524cc5804e290a226c4330899330e1c7882f27ee20e265cca8b150a29f41e9852d19713306503852d141532e624f9052995729ac5468a3d0b2f12542cb4c7b892a29fa625c53b2459308e31780288cb30d5490441f783ee4edc9ed46478cb2191c0144a5594aa00925deca151436287433484992c59253e4a78576974f1bac17b4b5ba83a0012172c00305c92a3e1c78a8d873259a2543c5bd0501182e1d3860a950312f428f42c7858e5092490c6ef0a4116ae2d5892094f34cf44e44a6f896e0fdc47c83e12d11295618a8d308e371b8ca77871a948b3b948aa90fe879b16741e64a3382fe48ba0b9c17d02e5283632890f2879b2f9c5e18be1079a2f7a4f7c25b0501274e2ce8be0879b4bac88c83cc938b12dc2ae8cde82e705cc012491d947a0e5c07a8a3d123a29aa4dbc11b02de1fb404686510fe615b41be942d077a0d3ca6b89b18c3a12b4346484d8726212e1b794488e5706fc046411b82de1cb4046c16f011a0f5408d44b3841a55da1eac72b0c9e129c32a9677136258947c3411b823600bc0b7808d258a2714259838f07aa512c4268afe896731b44db8aec87ab2ebc4db8ab284f70e0c1a8411b8382023613d8c7902de00bc04680a3186e046c600864f0ac21c9432a967728721c4464d83450d461ac44d381d718ba19140ec411b814630dc1b280e787165182046c27b18f205bc0178c95017650dc3bd880125f218c424b876302363004219844f0efe028c61b89ef071e14dc39285a72a662eec64d8d6d10860f4c1ea84b3023e0cbc07380e30119169e39283830ca21fb426086b10b4d132e4e982aa88a714b41e985711096114a13dc27b12fa00ba13dc16f005e132c636827b0c9e0e0c2ce87f717c620bc41890f3215a439c057951f03462bb41b788c91835132e017816f0fee20bc41890e70ffe132a4fcc13713d9132e05d89130e3a445c4148433183618c43eb94c3099631ca4f6c16d07ff0ffc005493d8c3a220437e893d0df527a62fd86e893bf083c04a9580937f1874aae49af86d653a49a849118b6e244249ac831107253a449a416f935e071c0b7802f18f6277c0e089af82de26bc0178ca1265e2ef24d7c9af038e05bc63d816f005e26fc4efd0cf161926fe0e089af82de00bc65089af137e0e7c12d860d187206fc586956d0eea20bc1e68c97226e02bc4ecc36f034526fe0b78ca1005e167460149af82de3284017897d18f51d0687388310fed05be0b781c70e81266e318940e901f0f8c275474182de00bc3a0880f06d60e3c4a383b30c621f7c87390d3015e23744aac4a7278d203e1b5802f03820e3ca25894727560ecc57f89d70b6e1f743ef8955215a439c6b28721035a06ac8698e910d1e178430f80e501c202dc40747418e821cc40e084a715da0e6c07593830f1222244cd474183822bb41cd892f18d909ce1e9844e82df05bc1d5827282df05bc13989bf005e0e3c4f7836b051a028cb0c8c370fba1f7c43f90e7216a1c843328661213e434c74891db01620b442c587410db905be4d7816e937f26fc01780a3186e09cc60089d18716556c95349bf84e626be01783f5871e0fd2488c911236d0fd61b583f484e700bc139816f135e26fc5dd93230eea42b401781bf2a3e2c2a4dfc9af037e542c58549af805e26fc24e81bf005e15d441790ad265a26ba4dfc02f093a0dec4988574901f04dc271c745104509ee9978b9c82df09cc271802f18f2072424e87f7106205bc9968b9c82df42d487383a70ca62324abe94f318363a448ed827b068a557c0a386a318e652f40b7883d07c20f8c15b84b903ae44ca271cc79005e271c636427384e6138c407497fa1ce4f0a271c02f0e66138c60081bf161625fc5dd9421264525fe1bd8653077a0d3c4b1c28712fe4faa271c02f037e138c4b18b77265a12945f64963937e12944b149bf95ee4fac3c190e726462e9a4b1c575265a20bc90b8ab289c71ccc1bd865312d2) (q (ReplayFast.packedGroup 6 0x312c942851c814f0c54053419980660dec41994df106600cc2b68a550332185c30e837b077a0d3c33e8677095a4a74143873728e6545a0ccc03310660dec1de838703320d4c53786888333295441986f7033200cc419837b037e041c8ff8a550c3a51741de8387069e1384a39865914df197c24e831689c3535c3298ded20121384aec4a55806620cc1bd83bd070e1bec1a986850cbe1a34522c491062d27de2c781fe93a7546414345d3ac1a3f522bbc8f907ee1bda298c6fb0aee1bf2115c5d3045614c249fc0472ca122ee65888bb046208dc7ae491d9eca247411b82291f85247681e822d1f5523ee4e483f6917732d47c8451ba48e146a233c64708cd20ce399803288df14e42a2846e8a2f1e0c85690e7216a20bc28b4199832248442904141833205023d7c1eb276e438a38ec6c3127d19961cc87af062d174e1158e008aef174c47c44e1a74e545c7ce43dfa91253e20fac61d0d0a0d4c37d40d38c3a560a052c42b083e388a019c56d0392029438e80d3014a15b401994732322075c0e4936f074e23242d881f5244a0f1c0bc80dd21fe0d4c9a2911f19f500ce01980a5285a0f7c51e8a6d14e6117e953840386ee22ea069c0d3014a46442bb84b728e61b1c0eb845f014a15dcb1380d300660dfc38e840314e629aca7984e088071274201457781a60294019857714da0dfca168a7329e620c42b9852d14d115de06980a50ada15dc46481c88aef00cc24e80a5285a034c2b68ce9123a15dc41987630cca07221e3c56902f2182a069c0a501a604164e2896c81a700cc05283c707be28f40138a0501a6041245dc88329a222221efc3c7014a00cc2b688bb167623ec1ef84a50aee20bc43f86d119a523ee45d852d13a50f1e052803311f600cc24e8575105e20c487387ff0b3a0f1a48ec52d19dd23ee48e8cab0b6228121e3cbe1078e2f7a45dc59d17b91b362af86cc9053310461f83d31879132e07580ed157907d612d837f24520a0c9ee868512e607d426547378ca6272434286110051196634586890c22076a233c37f21ad0fe624a8a74866b14ec93941b787120e2c51d407783ee0814aec40338ada072401980a5119201da019c0a50ada07242d8897d00ee00cc1fc80d311ee51740bc86530ad22ef40db86c511f210e44e4865f0cb24a1428e853b066a00348628467092258b219ac3350f6a027a32cc19505e24e9a0dbc6fd06665a841968a5c81a705e42b486590a3a152c29d85b10ca61bac570945d0ada034c377936f06fe2ef40db8737284618ac9c5924f08cd1cde0bc80dd00fe0d340c98ba6836f05e4912837f066a0c5404f81b722da0b940ca46598b62194c3758ae128ba1bbc9428f9d17790fe603b856d014a00cc1efc10503910cd6912837f01ba29541a790d6820b460425e81790a42312c32981050dee1bec36286110f2a00a400689c907d619dc848410582f21484625918101a612f43299225066a16341fc83eb14aa0414065940e866b0bf419a80dd069a5072069c37f03ea034c0ad8a86866b194c01484571392003433c8cfe80ef15b40e4873700ed07de52e849f14bd01de2b681c902f20294912856900ee096c1d3860b01ba056c8d795f080ef15b4256856d014a07242d8807711ee51740bc838f285a25f4b078cb906d607dc19a86d107be439c85a96232876517c351833314e90f7e44192ec866b579c37b41f7a1023f1c82b83df14c101de052856d039205e41c7942d28e64dbc4be837f0002583c65c833501ba1ed48b380770dc60d4c375945103ee508c002865903290cd61b5837f069a506a03bd22506fe148403b83150f2a0d8419a82808fc319ec3088c228067157425b81c9032e15a453c84b702be05e48c09131107a00cc30c445f8ca65a244e492290052117c30886868e6f029438ec4b702be05e48c08619250a0652332c3a7244a05e406e82b701be056ca4c8194891310cc24a84888b731a84528458986d25a94b0c43c7817610cc38e85b91051035e35188d8814b15b406b80a514d2293424c85751062439ca7c8a6d2cda051c85a836f0b1229cc4d1870b126e1a8c2ae84eb095a3a647b240a581ae02941eb83c70a3e199444c849916762972332c38d04ce1f743ef90ad21ce424c0d69623212a0184050814d0292125424c80c511761cdc3ae451f8932281a1e3c0d7014a0f5c24885690cca1f7c44c89f70b121c943f587ed078e14ec0bc851d0a3e1f8494286ed11f629724fbc49919c62974454c4b70fc1199687386650b12126467346658ad2065c24a849919c629d425b81790aba29e40b043d78932293a052c56d238e035c05286650b1215d4418883921ce1d4ca7c889907ae282a332c56d0aea20c441c87530392226487394f907ae12dc3f08a6729d20ed21ebca6102f227dc8dd40a586d228042ba882f106221fc8739623212a029495385a7147102962ba8831216a293c52c943b2b2e16dc52280a5096e1f841eb8a4a814b296401a88a9149e099c52984cd0d4a47f42198435014a031467b875d0cca2652522c5690a5a294c0bc919708e259e24dccaeb29f22b2a2c4c4b70abe0e0c35f89b90b1243bc93d44038aea20c43c08402897f14e44e14403a16a439c57889c71386157457440d78ada035c0e44161879a550206bc161096e15a40cb81791126460430c86e3250a115c00b800d0806) (ReplayFast.packedGroup 6 0x544a754d29837a32f45504ce98e4a4c6c30e8ce90a6222042c7863f03a933a6164893c8c07143c4c782c90e4a030cb2f8775215a53140b188110c06538c30e893d040314c49a2858f0401263e28787250a8213644c78c33170e030cb11877b100209cc613498f8e4a15044c78bb729f21dd4219931716762eea4c7c925037a20441978d2d1541249604e861d269120461c78d6c8f43263c1d8450f8a1e2de41c795ce8eaf2de4392854117fa030c948877b100209cc5f7474586520d9416683ad17761f7c21e90e72a6d143e013850e89b31c942a6448b837a2b52223c43302a212c498b87d30eea20444418807251e1c8c245848f088e13dc26c4695837a2ad2333c09d2b01180e98d94e28bd306f4563450f837a25ac55a4295828e05442f48c1c8017143c005429389624a6c9de423f924a33a20f0c3691a5102261b4838f076654ac3ee87df0fc6588c84a90ad10fe1e7c05a80c1298a06b49838d65026e01841e086670cc60a4c14a874500161d5c3d188c70d2a208c3d081e1065e08fc11e86030111174619482dc83db0834ad681ed0ba1352e550832d15c53526049802483db03e407b81ed0049351e0aa815b0049074e0618b9e83a307440e986dc9a8b18ec49444ff89fe123a6a1d31710e134fe1e98e7884e710cc24982729a7718440ed89d29a73185c0eb4d3781ea4a8a67bccf71af134d62ab84e89a1f343c95b42b986fe0ae2699c6170c9a1a320c4c38b031121ae1bb886a9a5f124c26d47af8c62432a14ec1eb21c61ebc14e85bc9a27344c1fd4d2da1e254343ba4d2b8866124c9554d29a9f20cbc8e24d2586f64c22691d50f0526231a2ddc329056a16ea690c8f71105346ea4490f09a33160c81e4d17801e260268ad05520f2108471a4d138d3233fa4afc13512be134479184fb1fe133fe2fa8ee50555328e1b88ca2971f14a42844153826e054a406c163101926d69538bde8fb30e64b1f87d90da61b5c41048cd94be02e45c745eb87e230f22d6c61d0d161a34312864903961bd435885ad2a4915361c086c119a20aec324863f293e072c4da454199fe54ca163c37f032e0e9415d92e1299a0bd4a12941d05ca072c466417392d2169ca1687eb0a820e0c328854d28fe1a34abc81730bd60d3c00882c69a1f1e2444493bc86730ce43c849dda1e228c24c1d0f116f522e61bf825b117227720c2c2bb074a065c4c1825d06fe50940c2498586aa0d1c17b48218f42208248cc725105523364c291b085b70cfc16d4013841a24640098cf1119a1eb2686d0f11455342e8788b769a0f341c6014d098db634420c2c6c1283a53340e581852475341eace8bfa9a0b59c467fcb2f0c9218fc0e5431f8df60c8418f861d0c224f5a0cdc38f022e0dac9fc88c703364dca13cc27906bf0d7c0394add87120e3456e4cfb8e5223d267bc4af0fad33be0f8825299db185c2ee4cebaad21c8a674c87f215a53144528ce782c64e6a671c0c313f9334e07b80f900491b2e1bb86ca999b14b4652427586ea18ec87880c30eea1dec70186dd0f4e09d2665c49f094628b2662c66909320c5a244c805091109fe13f868699733b94b0a4cb78c9a4e22132c32106460d5416082c3042a084c0ed8264996b1cb41be86c119a250b444a834d293d23b605d915083eb12740fa471980a21c62304c39311d9006e2e7801a85d71b4430442e585d60b92259c3a3096528361bf92e8901f057440749038e4a240a3f8c2410fe127c61c18a0c8b4f50b42d349b7806626da486c6e11219174612d8cf0899f0e8c267429786ce0a5a134c37304d1020e2e88082926f0ddc49b45b38b6627c2658c38d2805090e293824299570ddcb524981874e2602039c37f00e529161b488449363125424c8c6089c7476c34790d326e6030405a86330c6e138a4bfc02715d11536392854c91ff0e2c657483386fe23da332c38b28c5121e43f8805073219a439184870da24b9a21ec8ff2ce10996047828683eb12545354199887a099203bc36f22fd00e632b81a2806700cc1bd8039073e20cc1de4039806600e40df84b7033207d4625810706f61ccc1de834d2a460d3c4b48cab0a7e06440c980770ca6535c41e40778ada12b403b8a3b147e12647e340778cca01dc1eb41f580661ccc1bd83bd070e07d432f861d0df60d4c522947e80ef19940fb95d900ee536a0b9c68d0d121844a8a81730cdd23de85a897e8c5719a450a405b8c56174a01cc039285a26c201cc03313620dec41991ff11ee312c1de834d033206fc655853f0322064c02d82f70d4657cc65885210da200e2658c833006626c41bd91ff11ee312c0cc81bf195614fc0c9805b03223304af98cc50a4214b436890c9215526c601988330ada32c432887f306f60ef41a789b12af132c64199015006606640df8ccb198a14b46714039ac7e00e45244cab942a009c4fd453f8a7e3f8a625d50728b908e611c8f70977b011c1f64ba79e0e08c476f497fa58625fa546c6e30bfd118e74c846305052a1e2ae83e109cd044e75481131c1d087e10f92cf0be21a1253cc0eb1d6129be16b84d3181900fe225803e82e7097c9e440e59c16043c73040e181ca03843a24055831a064402a81728b6b0b0c10c85b48b87170ca8248758a72467238cc875231a1c62021c0470086139a036c06d00e24afa52acee5250a0c8a270c53b0a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc2b982a32c7e1d2c41788311072198c36d86390dba439c1f987d90272068240dc5b7133106de0de81b6903303443299617130d0af64c18bf882b3220c41890d92d2e2f520a1c2bd02b2050c41e47eb88ea1c823dfc25d1a61137e068837f255e32dc1aa825f09be197c690872089bf0344254865308d6261cb59920d0c221bbc37884df005116e64798a308b130e2c01b42c78db6436440d8cf4836f0b1c0db85890b7250b451c45b9858e06dc2c4942d041216e22c4c1b7136e0b1c2c4942d19f208245e48bc70a4e4cc4a1b4589936e50b467c82090716513401b8527185506de16383ab0b121efc51c84d90e4a240c0db8a3b1056023436d8a430a4e34423dfc589058e1efc4798a288f7f0da41d584d90e4a240c415808d071620622c4c2c70f7e162484e8b6c8b13515caed897a858f1fac1638bcd0b122db44db8a390e870e3c3a145898fd60b1c84e8a38858f16244f3885f149206dc163485f87ea217a4f3c37f032e0e9415d83cf283a50940e548f586fe23dc441883121b223ac5e8485f86d258bc2528bf08b13217c5138a490b1205bc47a92ed21b21b441e78a3a91eb0e3ca534589944e4d2c52089c50b12290a42fc3f5213a2dea3f5c7eb11ea167452c89b70716217a4c7c6e12a25217e1b58ebf0a56293a3a1c36b0e863afc251852710bd23d63df87eb11ea0e2c163c36b136e3afc9d5930f0a561a8c36d82c714b9217e1b583b32756251c42f87dc91eb26dc1c5836911ea24f685192ec91eb1b4436d83cf14cd226e3639523247e1bdc37e82bf0c221ba242fc87f0b6e4c3c39086d310bd1fae3df87ea90330ecc75f87dd0a4e21fc86c8a608fd70e2caea94608f7f0da465447b78ac223d23abc4a901a2194c6048986835f0e5c0d747118bba0aa22f9c11721964c14b2b45598aba15622f4c4a92b9916b60b895488a1f0e8c93a448b8c624fea236d5530765111e2358e8907c2226a218c7a725050b8e05282e2863b0044006818a814b0c740528d14863b106421284271c4d0bce71a95f9082638aa171d6671c650b7e02883e8852b2eec2948bb6805b00b418e42018be600a20e9c1d30412070c0e9942d04010a4e13992872c4508060e985a7052a2a3c1498be518de319c2198669092606f469b8200852b074c2d38cf9037a2cec100839b05262f9460e8c6f18ea31e407a82948527074c2d381bd04020a4c6178bcb0e8a309a149c1d30b4e33e41498bf707be324a100caef16020a4c56a41d383a6515c10040bf86e6095c33287dd118e0dcc3ee87df215a439ca5f94c52c46068403080bf01660b7a100c1bd03a6136439281c305c60e54481838106a208045808c93192a0bcc640420183a6136439281c305c60e54481838106a208045778c7918ea319c179c16b0db62e3a171cc430402314a0e9c1c30e4a074c5cf82e30c9e12a4b3b84a128fe1efa171c1c303a62e7c1008bb083a7074c17184a11796235c24542e3838630741008c2e83a706f40e98b2f0da259c431896770e4a0d441a383430a8210f40e182e315de31bc63c8c43056a0bcc5f2893d29c617a432f944685e70ad41cd836d04ae143a171c1c304022c0464a831318a5074e0de81d2852b19a422341d386da1c940e181d30ac2193c25484a10e221a8c14a8a8f28fe538c1718c4317ca2d2c15a825703be1eda171c1c3151e0b8c5ec89a717f90b8e2dd8c5903c22d0214ac1d30ac21c9432787110d4650e41a18345094212a41b681c30b5a4d9c1798c7515de2f945a58c79052a0e6c12b81df09620b8c16580af08da10c492e860285c70b8c3dc87ab0c050bce1c782f317fa078459242f38952263cadb87ea83a70db439281c303a60bcc63a8c6f18860ad494881510ef21ef43ab8b4b29c620623abc61d26360774a9382e085e7074c1b681c304022b746298c9306520ad417995c683a7070c3ab8c7518de074c948877b100209cc6334757838608041c78c9316020f7c3ab892503c22d724c7cd7d22f9212607b933685830b040ab92ca9033077c69647578eae2fda250c7250ac2193c254865509421c42408c725074659c41a8863f0c92279c1a381cb2a2226423f5c8d715411efe5c38b79163a2edc1c581e08f4b033c243460387324c4a2f4c39b02d61b6c8b593bc8a1f2e7c0e987a489bb05aca3892b685330a64443448788d611b41f1843b00490b7e0a589ec852708041c186510e4a09ec3f587ed0a7614e4351850f0c060a4c0de8b0685274e4c0a885e9086619a414981bd15c62be416f8493090e1ee2149c43306ca137415a82df05261ee43df8c8b0dba200412a90a704e513762198c4d18ba0f4c26e4603837a2cec5838af9161605441e9843309bb12c498b84dc8a1f143c59d860317fa321c3a2c669086634ba301c9a729f252245ec450f8a1e53e43ba90ad0866218c98b8c008a1f2ff46438d2b19350806287898f0e4a180c1008b93170e240c4158bbb176e2ea425884331031080639282010e8a187424586c10df91d16392848b0d8233444248649069a0d5415f810903ae4f8c15442018e4a43c43ba90ad297e037c408820129c6334442486490d2b0d341aa82bf132108068788775215a53140b1872526361874a9a86951206080234ad0f10efe030c45e8c59279a3172301c98f0c061a545c9838f0e89180e2878603071e33a46944d2da522) (ReplayFast.packedGroup 6 0x2ebc05f8c9090bf2bb445a8c6c9077114c13281b71076166e1c5859b2ad520ee41d88b512062bc44b684c795d6125421992a70baa220c85a87d3098e476a41dc02712062c0c4bf88f3254e2abc41988828ed300cc539934b14551a461bb833b04ee15cc88e81528a2f0ddc28b45a1804e0992229c265004e09940db845315da515c6538b0c88a7271422945718a5a32ac57d454d956214b45564453836e099422994570a9a12a42cd88190cca4a9c55b840315611536019859b2bb9137e30b86f28983431c54e445388a62baa22fd61108d5114ea2b845f15e10ff62ce8a10877f42b41df819487eb21c443d90ad213606ac74b8e90851f0e5c01b4265836e002455c828f07ea2f0c132896929022f02132c00907ea2f0c045828e82ff034425487570c3a02743338a63241a04cc90586e702fe4d9c1a2826487eb00241fa8bcd06d206dc55c838d12c24f3c84981ad07fa1f7c65590e702a50ff600481b7117e2ae21fac009051e1c9467c820909822f245e38bc507ca5a02147c009051e2f0c5b6932f038628e2147c00916da00240db8ab902b30e34348401d9aaa518a004c1b700120de400e8733038650b44b48945006626dc1c3889b051e23dc0ac428f95922f6cb248bff0db62232045c1c3136d00760e1808b003a091c5218933094a2faa123c37919ea548a00ec08b038600743c08a26803b007404581c30e660de41cd8d3708061c7c29686d10dee0ff451f408b83862a944ff932d094a2afa00ec08b038600745bd8a492a124c8a00ec1c30e661684ace891112061534318839b048e00746838beb0a560a3a123c247051e289c5208d59147d0a3eaed87690ae220c487393231a1605ac5b742478a4e354a045cac9154a1684ace89110c622b0c56080c308a62afa00eca492b3a290a004c1b7011600241bf8247071e20ec147885f113a0fd426f82bb2a462fec00e88f711061e0c6b288c589f6424a26fc8f517ad0fd66ae8bd509be338425b83f517a522760db808b0012091c1c7883b06fe23dc44187830fbe424c6a0875890bf0a3c1bf8705113a217c15d95231a41217e42f8a3a913b52044db483b836e022c0048247071e0dac1bf88db10762b0c0af8e1f0d8e548cb1a941503d648fc1aa82bf15762a5486587650a9e4304318861f0b6e1f7432f862f10fe00a497685d70daa269241dc8af0a5a2afa123c37f157a091c5f08ce10d8e48fcb2789c5096e2f7c1facd790d95091e201930706fe23dc3c18831297e11f42ba4009836e002470f82471b1a20ec5fa800680132c9c0458d4f071a0fd444e800916ea2feca408bd50576045c856887f24ea424c6b2834309f64efc89f400986d600244838b76801323140048d538a5a2fb2462c36b120d22766ae88c516ea066c5ea43f581162c9c6a7836b07ea2274483808c87eb0fd4521489d9a9e22741fa8a26913b13c4004852d07ea28fa31cd307215a2272004c38d06d615ccaeb82770e9614bc15188311986018431c90b500121a94a1d428f86d60a3a6a7cb710736353c6a98be11c3e091c6c6809d26964d1c5ef8163138a09dc5f1852b17b9354e1cd87052ba62dc46a98be30a4e5a5c25882a306760f244174d539a9e35745e788c70a5a2f72463c74b0ae620bc41888c721ce09ac8694d4f8f0228f2593c1b701162af4552838f164e1b345618cfb9c3e091c6c6883b17eb199c04e8225268d2c9e55e83f513fd241e293917a8d9b32aca31408b99f6022ca168be706d206dc564838d06fe1b3470f86c7247e07ac5ed8b2719860cb42ba8d5507691b361b4838d17fe1adc6ad95071806592425895d705460af624191fc811733ec0db8bf51c3e091c6c6809d268e058c0458ac917ce424c3c190ad21ce20bc15e89c517e223ac601408b848e387c6c6809d268e058c366808b1a9e593c1c689069a9f2af46a78aa497eb06dc6a98cfb17ea2f9c1c683691ab63574b2480369abb1b9c0bf9507013a1874a33931a9ab70e345ed8cc30aea34a492c4bf58d820e04a3e890309b2593c5fa948102b22dbcafd8bd29ab3030c229c49f08a52fd65fa8b7717ae355e06188bc8d231a444934d559a521f72483c9072125354e56486c107022a94a3e890309b22b0456290f121ce05626a7c38f158a2aec6a6d4a721b134de1ba8573266620c487390b51ac2068c38682b3057609ac51d83930f4534be0a981ac9a5b12642ba4835a1ce20d20a9c06102a60682695c0eb093a210a694d0ad115b21fc4564d21ad56290a685cd0b17e933ee0db80068e731ce44934cf5869a51da674d42d09b1176624e8a3c836f06f42ec81b719d206fc5e14ce9837e28f49978b7113ce26dc5e78a8f0db606a42528bdc9223158467d45d9837a24440db859d037e2932024cf6520fa40ec83c8f010bb20122654d05d21163e3474f906e9857161c9098f9c922b092c48a95ba87af12741eb4bf9893229a24cdd0d326e602bc4cd4911837a24424a5d20b0d0d090e25885270486252c2824911837e06dc5fc46638732344415186d30dae198c4884bf997f202342ce92a71112200c604c8eb14d12fe601989030b3a29cc51592a7110642d43e58a6b138a100c5364add8a4e27b62958c629333157449b8c6493070dfc9df44a389464cb2488c5731062439c99987ef0fb315cc41890b505460ddc3a5870b07e6244209cc39904ae)) (q (ReplayFast.packedGroup 6 0x4f4402286c50d6a15b42b183a7032e086c0ba815502b6063417782e9056e182c8d4854700520d8430882610df617e403f41758d8a1ad40eb93d1074e065caf8819506b205d40da84c303fa16f415889e91a7a088a10dc6b50d8a035402281bf011a0e9c0cb86f105ce05540ad818d05de0ba4178860b2352151c014836104c2351c10d938b036257642ba42e78d8a15b406380d527a201142b183a7032e57c40ca8359036a130c0fe8bae80932a54293804883fb0e9c0cb82ed05ce07f48d4924c808b031c0df83a70ada13c40bc80dd15fe0f1c06f80ff02b657c40238045095a1164234802183ea576424e81f70042181a234d08120ae3d9478285c124d633f420f87952109116604086a30dd61bc429083ef223e11640fa849d2c16181a22cc56d095a24742ba8989105e122450f43f9893a0fe206ac0c7037e0e9c06a8aff08d2510c22c819103260be46c082410df2261415482a70cda481c15b445990be510c57f83a7032e56044ef861d269a1be412989e900061a7422c84a385ca09846a34459811a0e9c0cb81952be220f40da83b9266e128c33c80af08b208cc3e387f98a4e327453b8c63093a59e23e3c1130ae6447451c446981aa2bfc234877783260be4022869a88d3031c9e881bf01aa2bfc04684690f8e14ac293869b193a1ddc63147c788d2031c06a8aff037e15cc41890e70d360be40a3865703411a6e0fe9223017e1be2234c0d502b623dc125c3a7032a57c403c41b19062439c417887f0ff24c8c86c8b1281ab031c0df86a30d8e06c455c808d11b606fc16481b11572023411386c70d6a1b140638893032202540c9809b229e000486280d50b7a092c7a5906f1952140c593424b8de2092c0eb88be81ab089c36386c5074e065c14682c905da1a6c302824106c2175c13080d5004a051429d854b281e11a433f90451e961f1c7e5489383621bfe36380c70dfe4bec1d3819700060bb434d82f1144d1bfe35a86c5074e056c37f41b1818e1b1c35181bf112602340d88527129e1fdc417883110fe42d48ed8b6da1b2316a4a7ca8b2c1629b20d8c1bf018e224c04681b10d8a07f435a86a3074e15cc4a78b6d032616f40eb809f28464c725b6c1fd2d061bc4b1d494f906242d4873882f10fe1fe49918b1528762c7a0d8c1bf1126023436386a3018e06c446dc52b09af149c64e8a7727ce2e920d8c15b001a224c0df808d0ae620bc43f84d701be06c4af88081008a453c46d894f208a41bc7a58f8d046e140c8458b278dda42324a7c08d0dd604d246dc591129e1fe226bc15b074e135c02285bd28dd135e44986c70ae620c440990e7105e21fc0ad800d037e0234351819524de2dec8228e3b20de236c3fc8b6d164e12c420584d691b738ec46d823b044617c48454b7b9126056c0ca81bf0ae602341d386f116f6012c5d7c5bd00f12dee417887f28da58ec3fc4b6d9062439c417887f0ff24c8c58d4893874e05e406e83c702b60654449937b008e14ec2a5940f08d219fc1d094d4878f48941e346ff83e257c42de8908818f1bfc1c08b6d057605dc97992d503ca098410c8d47018d2dde19681f6952b15d441890e7152a27725b6cb6d0d821c9442f4b6fa1b230fa5b6d3d1037e1b0457f808d28ae2dbc5b681f518f60e3c2938d110db607da5b6d3d1011a15b42ba883121ce2db429389dd93ba29fa5b7c49d28ae4f440df86c115fe02345b78527152b15d4417883110fe439c86c8a9496df515c2b68b6d8e4a12b48404b27a6462c5a57fc56902f24894305815b2a020be255cc3a70ad205e406e92250c16056c04d95f0952b3144a1b8c40948334345354a39ac4629a2513c36104c20ee40ca49d79e8a421c27d908080ff064c03f8d46919b02ec46649a583ae0aec26781d901f625fe2ee923c857b15cc41790ad07360a8c68894bf298a140415e48218bc242d48ed868f216a0ddc9b991db07e61b742db861f1041067e998819e80ff086c03f40c984c203dc21d80c90159258688f945b128b17ec290461583ae20ea16ac4cf0d8a1ad416a85dd01f6075c91e4251842218541284933a1023d1427c9066922f104483446058d6a0bb430241138226400a483c53b25b108e680d82391c2923fe70a95a92035026604c8cee910b0d541a3888491ef0d541a394cc91eb27a437d48db9f9608bc71d4885910a4eba302c69b0c0922fe10880fb07f9227624e8a688ff3436450c40c7874e065c8d480c705ed16462b6849d21ee287228fc25b06fe4d8a251c2611a6102fe2c8858d0dd1022ea42815280bb02fc045805d017e09940db851f038659d401784a327d61d543c19261175d128e55984a315fd147e0e1816e80bb02fc02e81b704ca22d40e189030066147c4fe89c7156d147e9a584a3142101761328027017e09940db805c87fb48f4014438b894a147a02ec1c300b90de604b8d4880bb00cc3fc89c5122200cc1bc83fd0716095c1ba8399113a20bc9fa805c913b15cc2ba849d19811fe650487f9155d226e24c85d490bf187437e483b8d121a2c229c61101f50e2e2ce89fc817f09940db84531076217c05f88b507162c3447f888d15650e2e1c086c1285a1c943898917156502fe0db826508a620ec42f8aff13ae02fc64b838b175e22361bf88f728810e2e1b4838b0cca045c3ef8cab215a439c6979092817f275ca1687251056) (q (ReplayFast.packedGroup 6 0xa241d984c90fba1f5c43f87ea82bf0e3c4f04139893a1b3a06ad0d921422262022c527194900860b582c6803b20c441c90e70ea619948f24007800e008406a815f0592007402e81b70012011409c8cfb0a4e083a09cc2c90ae620e43a9866502722bc2022c15f0592007402e81b7008a14ac293891915e9083e2958af4800f0b2400e81b7000e00860e182470592007402e80210a4e14ac0af81b715e90086164801d00ba008406a815f036e002409c93331421035606a815f0592007402e81b70012083c67d8ab0841f1694b4b40d5859200740db856d0392057c164801d036e27f40af82c9003a01740db8009048e2ac429386632c7e2adc36880d482bf0b2400e80270011050e44793be808b0b2400e800901aa1b44b1f40218e521b0437e861d1969007600e93d10d8e00840828045043607cc0af818b028625b20afc15f0d8e261407c820f258e0a9c1a69522843702749a341fd905e20c443f90e721e22dbc63641f790e221ec856909b0356054e85681ad03a2054a0f9c2bb041a56b497995b5004a03dc1308cf083cb2e8451587ef173106d657290d91619007600e83810d82240c26c872501aa1c4c05f863f0dfa187434f949e81ab0e0439286c10e2a14ec38986f5276222da030c3812611008e6618575071a34a200ec02101aa00740118ab7156227f40e18aab071e100c39092ed0bc21534201872106ee15cc3a588310c3e439c85a81a10346476c26686a50fa6110c3ec402380c2007406a82c906ee06d40ba81e512a2022c3688ba50a562ed406394731722330c9fc85750e161c3424f86a30c622eb401186f883cb0b2406a801d00c206d40ba84030a2e32ac29690932c12058c6b286d1061248bc5c641b5836a070c5cd84030a2e359445294c50da2058c9178b8b256e2e747728520836b183451541b18c3649220cfc37721ce42d4a3281a082eb0e341bb85732bae09dc41890e7216a0fcc0d081a302a61c2c386814f014216dc26683c10fa6214421a84330c79018600e80d5146e2ee40e18ba10cae01842968baa80c315cc4178cc32a1a2e5200ec01d02ea144402281c302ea4d2c1b98061003a008457484a90e9615cc318883121ce42d4b2f963323b602bc0a386a308bd05d6030801d01aa008450881c315e200de1c7803680c300742b98831216a439c41790ad05920dccb2f963300c21c3413581750736344415194c5026e20820bac373118d018600e8373008a45ec0e18573105e543462294c11fad007600e802100c22c242968afa80c3007406a8021269601845058afd038612a4575838f022e21fc390865f15ea14ac5829473107605d424c967882eb19ec378802280c314b403081c315ce15c4b0c40618c1a28141c786cc8047187430b8611110a075c1fe401d81aa0dcc3068023003a31dc64e8c89018e316c6618d2c803b035401183730a4e14b4030838d191a031c00e8c4e82cb277c98d81f1004901863068c68804718340ba819f00c20e3408b90ad10fe424c0cd950d1aca229427d8c571dca008a030d34b0c1a0b241b989ad18d612a4631852b18e6031c62080610f06439c85a965f2c66476c9b980af028e1a8c318845e80c3022c368839b298a52fc0b1806102ca14843fa8ee51149022e8c290ab011635920cfca6d071a045c0cd80ff14c105d6293852d0806145c65589270c1a31940adcd65298a22943688cb882ab1834003401d998600742ba40ff8576143a06ac10d0089031e3738a32808b1834022407f817602e45574079a1f25982024d11f128a088a022c56d039200860de8021057605dc0f2804503260124b5d82f88093031c1648021057650f40df804527a205dc0f289db10d202349798219079e065c35186eb0fe21bb404f804711b641147c6908b046e32a2022c021079e0aec0bb943d25e6031c0df83a7032e276c47493d1032a051c0aa815b1a8e182c15b82610a8a151c056804501b2012437e861713490126057808d0dde067c29587f8808b0bbc14540218042031c06a83a7032e15b40228193000201244b681f305f226142b18d8104821be415382a9037219b421f866b08a101260df80c701aa01140c8802101360f1c04a914f011a15b425683a7032e1a8c36286c7177a01242ba8831216a01e4b4f84d7210101e636386b50d8a1a8c000822705921bac37881d70d0e18c49ab87070c0a327447e907920a63a7c8304049893a181c024840318f5011601080d5008a217ca2183c7074e065cac089df0c3a4d3412984a3037e0f1c04680d9074e57c44c28195055a0ee433c80ad1bda58d4b07809126c229dc29387c6808b1bfc010c0d5008a00843bb802101aa01140df808d27a20e9c0cb856d00f21bf437b88852d4212b412582e501fe07d4aec849d16ed01e601080d5008a4f440df83a700f2056c34d93b700fe19d44ba407f8d3615b404686f9017e0fb4256807f01220fe407fca950aea149c6fa81b080f30e9caf88195130a01e203fc3a7229e447c1fd85f501fe0ac2024c49d21b207da010c0d5008a06fc04693d10ada1b1435a807f0322064c49f9267004212b48c4969f00921bb41fc89d68093023437d89e9284e22ecaec8048804301fc0c986c524ce4f4406a893f032206fc06380450d6a1bac37881d7011a15b4256918911fa008454a85750092149c0d8892d046e41e203fc0c701aa) (ReplayFast.packedGroup 6 0x311a22fc82f10fe4bb21fcc00704ca100c45a8c2081e310d422c852f01aa14ac56d408b87da0534262845f017e022c0788361102a20bc41c89af215a1d4c84984371132058c58f87ad17290d865d183f9176503c6470838d01e20d8464140f18e7234b2045c369071a001c2518b83170224e45c4849f01e210cc40a808b0d9607dcaf2962d0a561f5c66190ad23b61c34079869319ba424a251c00709462384261cc311842066c2958c0b167630b2251c369000e15cc41788311986439ca8690f11815117e0f28007017e117c23a8aaf156e122649a881488eb165424c8af326962bea22fcaa7159e4d2c56b4351892a126457940bf8abe2cbc39296710d7e204421e80bf06a20d0c1a38991097249f2147c28f04c90fb60a683ed08be0e3cb3b802708d30994011846908ea2fb459d8bd088eb099423a8b3b07f22f6a23ac26507f2300a234c26508d22dcc5f88b4f2ab6045c97690ad118911a62958b4e88bf07941f68435029a0da41c7967708a2116459d873d09322afc55685bb15b5116656288f31565114621a838f08a22afc4798aac88a30da429588eb108a162441894e9159110d60038aa711e609921f6c14d086a12a406483ed028910fe2ba857309ea11dc3eb4439998615d221ac0c90952079400381450eea439c43f87df106215d421a849915ee2b3459d889915b510d64758acd25da0ed486c832f0da22b6cade8a9c828b4254b118147015e164c0998093012e064401282c1097605141a6835529190ba61b482e887f326bc69642e9996213ec08042e5959a14ac569427f9eca04cc04e9212829b001c0a683c705d20fe45cd827f18d6234c172427f800e09fc0138be088070e5c07a84992bc509fe25489ed18e6318c1cd8b3b093215d418b882f0cbe08fc13f859287f30ba40a683c70a5a0fe21ffc87f0c710fe60038c1529f20fb63ba90e7215a21fc41883d7914615d2174c14d000e15cc41890e705d230645cd89d905ca02bc2548593168e17a40ef8f6685d305342b9883121ce001c1748007095205342b9883121ce400c24c8d00878f07940038aeb1372439c41885730a5a2b9a174c2e505d1057e856887f02b32394a62414d82be05640a682ed078e009c5ba43c785da0da40118b91071a24943d0832f16350a266798862829b16840038b8501e214b45c040f186d2001c2b9882f198654345be40b380460da41c686652a561f7414481a3215a21fc0e8814d029202cc84981ad0e3e13ec07883ff23690d8608b89af215a22b42ba4359871a316c49287a1065e2d92011c3691132008c3ee424786d20ad412342f190fe52ea176c38d112d057e01b815f06ca079410d962f09322bd20afc1e5000e2b440af8aa685d353e45bf42e5a1e258cc6358151182d09fe98d861d04fd0b1ea07913082bb157427484eb09760f8c3054157831a05740ab860a841f15742aa843b0ab107960df820f058e06f4046856902f2465c17282e905da127436885752bd620c4873932d03c90bb6172820f058e06f404682e9000e01dc2b48179232e1b44176860703ea0e3c976888310fe12545178a5129d2551c2f942ed85ca083c16381bd011a0ba42b48179232e1b44af5876914d50ba610782c7037a10f404642e5841e06f4163872b02c305e40cb855d096e15a40b08641087220fa163c2c705ca0ba424e81bd092a28ba174d32f05ca0b1c24a81bd093229d2172c1bf05da0b1c0de820f000e0bc41b782e92c5e0b92174c36f145657ac2ba86d1106220e459782e885e32e0c5148b7f138e57ac59e8b8885db06fc99682c7037a15d441890e70b2a2902163c2c7093a06fc163857510721d4c41890b5105e21fc176820f0aba110426280072cee01dc17893730e1621ac2db86a3095e150c25d880f0fae188431e885710c20d64a7490d90b3a0ed45c58b7102ee182a1accb7f0d5e1a3caf542f1800e2e243678ba085db0b1c24e932d058f0b1c17681bd093228b2176c1bd041e0bb40df8a2a85db001c514836f0aea20c441c967705d31d4c51b94e90a9d0b1e0de81bf05d20bb4163820f02ee0b041d282ed092206fc0de855d06b20bc41b08bf906da0e3caad92ed022e1b4419082b30be61b74a74825710620e064758a3e86c3004c30585910a8621ac3ef8831086e30221acc15d07c654c48e742f1841e59dc0de849914f90b1e17380d5058e3022177ca7301aa299a176c1bd000e0f5a174c1bf037a083c2ba882f106221fc86c859514b605dc16090b521ce1574b3b8a7310d6150c4cd83e3254e182c51e42e789322972172c007173216a45bf42c79d4220ba145cf27200613e47fa426187ee1bf2125c52b1135091e19485f284831d04a7c420f837e083c120897d0495090612081bf037a083c0038a3114a629b41238b3b14c1091e1c78373056a226419487df04d235b42f987bb05ba29fc54586a30ac21c94aa242418482083c12381bf04974cbc5cd42478482083c0de81bf14d9090610781bd075602341208247213a16745ba42478482083c0de85b9148509064be8369041e06f40038a53071e03545308013144210dc19787dd0fca2914860963910fe11d497684f30fa9083e0de820f048253e487388310ae615d429681bf1139090600381bf149a4cbc5bf421b82a20e3c144420f837a0e3c44b838f0f9e001c514803702bf057c2ba838f06d2)))) (q (q (ReplayFast.packedGroup 6 0x4fe0f28781027e0b7403c8a2c83cb04fc0f28079155904fe120801d2b3a0b742ae81e500f20b9c0b78d2d105e20c48568937027d0b9e00e82412b3a0b740f2807911d620bc41890ad05ce04fe09f8ab685cf42d41bb870b02b31a8c3998332827f547c51b4079a65e04fc00e824105ba0b9cace833b000e1ccc0ac861d0df61bf436886a300f235920acca4f143a07e40ef892b11823e3452e88830f062cec0ac816e86774cbc53e42e786761c1416e8241003a1ccc19986a30d86598443d88030aea23ac248816f05ce187431286fb0d1a0f3432e42e7803a0cec38282dd027e0904003873306661a8cb30887b100623ac0b7857512920dcc262856d03f22cec1cd81f721ee24ac173433b827e090400e80070e660ccc19d861d0df6549436885fb07ee18942488575292e20ba19dc949000e0b74120801d2b3a29643998a2503f2077c4958f8d14ce14ac59d816e85970074ace8240827f007409f82dd04820794003959d0e66187437d86fd11020f2c35195250bf600a4312849105960cec9f38a0685974cb4508413f800e079400e824105ba0b2cace873303f204fc19d95cb15390cee00e873306660cec351887b23b504fe09f8f7086770794401838b0ae90b2e56689491401090612082cb05ba28c40f2878115610906165824105ba0cec1ac87812abe28da1acc01d000e28a45c4851727d609941cf9479068e1fdcab6882e86770b2c12082dd06b20b2c12082dd0f020cea1acc01d2cea0df40038a29170651e41e3433b945a0dbc296835884830b2c0f2801d038627f40038241154d0b2e19d82dd003a0794165932f14162a2c39983612cc21a8c1998a7686c321c443d90ad10fe200c1eb42cba65e0074394837d06760b740f280071416294cb3a947901b229fc52180c305950d660a882da8677079419d852d05ba001c1ac8cdf0f0224121acc01d000e079419d87330a5a0df4b3a930906b234ac1b043c78eaa09921b0ccdb15990d6616e80d903ca001c6608a4f26c228fc165ce7504ae0e5c1654341a16a4bbc199433b803a1ccc80a431792365a5a16ec1c300390b6e885857284df55b49014021986a30e40108c1281670db40ef80b2848f0b6c13741fd893e0f4c29681fd106215ba0fec7ff102614d20cfcc7f1676126421c8c50829b30d41ac8bfe827f2b5c0ef8aa281f31194b4b40f7871e2112059c32b05b900e61a1938c803b0794059803908d2007406f839b1362578a01cc1e50ada0724059813f029a117c003801d016604fc0a696770aba12a406f80f701f204541cd94bf2bc61e0c8738039015e473c1f18025097621ac5d083ed183d053609f80b3003a053400380b3003a037c03b8007073652fc19d8783215a439c85a8039033e53e45cd8c772a8e5284386419f9832067c60f414d81be12841cd81ad0f06439c01380f0827f02cc0f2800715962aac09f83c706de12a4b3b8af115ce12642ba883121ce42d4b2f870d134602bc318883681e30994a7c8be0816707942b681c906d2007406f90b1029a07f405981e5087902ce0f2814d03fa02cc4b580f083fb07941238aaf102a20e43a981fc848f07941a88594829b053412381e5154a0a3c556424783ca053421a84a9000e15b412387df0fca439c40190952c4653e42ba8147015e0c5c2ae9677239e11446be931b08b21304a838937216e077c57286a313510c5e4798ac2848f0794332859509322afa0a6c1e5029a07f43f288030aea126455641fd83ca001c55383691132153c554832f124a2a4a0a6c1fd03ca0c5c3f288030fbe439cb1180af212a051c2ba84a9000e15b4250814d239e35f498d95b70981053687394f9212a42d41b48b09048e0e3c0a691da858305c41604317886e22640f284a12c3209fe57289251545091e87394e929f22c220fec1e506d2001ca4a87e5100615d424c8acc803b07942b6801d039106a61c48246829b0b442f9413f95564cbc50240bf856a0d0495b408b97ce100c634401d8116079413f80bf003a0d8401388e117bd00765558abd15d2007440a40bf88e2022c13f839b029a02fc0fe894317322e8440a849508661b2c41895e303520c5c3eb90ad21ce42d407985e1298a04fc27141fd873626c42ba95e3062e20bc41881fd0906439c85a8cf721e214e44e18c7083fb20bca8681fc88e309fc0f2808b08d32aac4708ae886c3009c5b8427f83ca0534045827f06c2117eb3b855d004e2f9c5ee849908be15d45f1893710610d8655e8ae7051f0e64662427f81160534147827f07361574b3b8ba1172e12642ba95e3062e20c4241886b095e1f4a13fc4a90aba001cb3b836107da09fa22fc52b05790fb6b3b8007093231a41f68c3d290226641e243ed86e62494a8685e9168a1dd443881df03421c2c16b8f5e84ff0dcc00385751062439cb2f81a1015e09fc1698fd486c313144bb8c15183e12641cd85750d2220c4295893718350a3e0a6808b03ca2aac0038acb095259dc5788ae7093215d441890e7216a597c4d180af04fd03c64708aa481672b044798aae8117022c1f680f103ca117c05988b5071e11a2059c38f051e0d845a780b308d10a3e003828f09862e0a22fc475087b2abc3508aa481e3022c1f680f102990fe60138be881e307945978725087a1b442a0919b01e20fe422f8575092220543928541165e1a2c23896a10652) (ReplayFast.packedGroup 6 0x1acc30a408b9d32024202ed4eb2cd901260b58b8e8047149c13e400b80160cc2010c3472741007e5c58b3903be301a004c1c3003a00841258021003a096c00f8009136215d4418802329e60d0c0f44023803e26c4010801d0b4e008c12d800918ee31c463481e9068607f2011c01d0042092c00e801f136215d441890e7216a008c004801f136215d441890e7105e25b400e802110fe42b412d85a7183e55b48a288a5298a59b41a193b31dca058c0a3846302410086024805d0041012600e8009034e00840688653095211d474486670b2610ec9ba4023aafa09fc7484021803e00244d88575105e20c485690e70042218c07840218012007c4d88575106242d4873801d0042022c1bb91db0e1a3a4486986a30c62051c05784eb1d320a12010c9b10aea20bc43f883107061afc22689b5095e091200fc01d0156092c055801f001202b400e80490922008406682792322008ca39922503ae334c15586591dca041441987832126058c29083530dde1a1a082c4950932320a011c369004620cc1e24023993a042c6618572804301240568145020a02740108b3b0046557c59d8369047e1b2c0cf40238046042a010c105013a01240a280ad004215cc24c8c9d16c2557c19782e9190904160248145092202b41c688a108b20ca40828b3b02164bac24c8c488217125462a4105809205141c688a1015a00842b98c9d07fe0d42010c07902160082024c0ad003a01e4af2857501be20bc4188839215a439c3a990932c464254b048163026e02bc0a381050266164c049809707ce042c0a6837f04f24644914869505ee1ad40eb81db0556184467f85fb0092327483f905320c2463c83c414d80f2042c417801d0042451411f410b9062439c84a882f215a424c85a838d06d20b6c8ed810b09a6054a010c82f051a0da400e802105da330c0a6410582620412085c38d05b605d2082c5751062439c84a8147077e20ba010d145004102b62d3801c8157002400f846500bb0b2c00e401f803a007c02e89c502fd017602e801f001204140568369028a2cec055809d08e20cbc9a8823f0fb902ae248838d06d20074450827708be0ca423881ef137e18741f4843e80bb007c278801d00ba05fc004801f10da13c402e8369028a11442b980ab013a11c4197935107fe1f72055c86d0922007422f847103de26fc30e83e907f1007e00e80ab049600242b681a70ad602ac00e80d12cd607b4248838d0002121c04e813301be06b43c190e7212a051c0ca95e902161dcc00f95bf041e0e2c25c8646890f1244055801d08eb15740688653257a1d5a0f6c441071a0da403c810d2bca15d44178831215a439c8499623212a028401a80c50eba0fcc1e040ab801211d4056801d092210d41c6836912da02ac0a28329065e11c404e81ed0c3a4c6c13b8e99087f029424a8c46828b125424c8c2081570e341b49351196221743ee87df0fca02ac4018495087e325a056c01d04b657942ba80df105e20c485690e72126588c84a8163015e051c0ca80970262121c0568144890f152c29e871d2c6911d6232800887f302941fc446588ca21b2238c49513e5119624c83f9892a0fe2228c3ff105d10d667c801c86a31dd443892d3212907f6219801d086a43ec0fe40ab803a439c85a957d04fe4252004c01d001206f412580ab15d2125421985a715e22b9c1a88aeb199a10d40fe940b15950d4600e8009049606f40558ae90b4e2bc44b68acb102a20c487390b52afa59b413fd1db1d324dda125c65301a212a420181ed0cce18744a585928157002400e81bd06a215d4418883921ce42d43a99095049602aca7991db06fe24d45678ad1099a0912055c01d037a0d442ba883110721d4c12590e72c4602bc2d38b0315f602ac58492290c6210d2125d0e7212a051c85a801d12da02acabe91db1d324dc2055c01d0b4e06f456b83b511320cbc13f4009803a02ac1bf8009255e0d54a9182ca801300740de942d001225b42cd8ae9098e2bc2055c01d0496194c06884a90eae06f4333859326ea02ac74482ca8497092c2328451151e06f455e859715d111460de847108a20992172c36910720b6c3a9889907620cbc5a1424b88ca0b9459d81bd15ce2af41258aec88d30e3c23442e5967606f41a882e508e30d441c7857508d320bc16d887f254e2b22232c01d19f206f41a8897b15ce2af42f38aea85cb099417285d488bf0e3419788a0886f007c21b42db86de20c43f3883884ef0b6c74b827688b321c443d90ad213606b448589d888a31a84567444d8abe13a438c84e4887b052424180f301de1f5c3a385010d2612d221cd11f1f3910de6a38a0c83fb127c296871707a607f441894a3099a1f4221ac49f0e2e0f4c22644038ca6261c12080d124510fb619593c087af0cbc3d043cd821a2332113c22718550f1e2ae8486871715743d2436186de571a1acc3a326290d061c68cbc8677127463d4333842e16d209fc617027d0b9eb3b865a85bb0d942e842cb89522062120c7570bd10336066851e83cb09945e5407984ce01e202ec2c900b9032e06587be80130b240044159870655e209fc6750fc1007603c801d027e0b7412082cb05ce07942ba883121ce42d43f791db02b228b2173c007146e16a45c4424180f204fc1658bb3003a0b740f28ba30aea1ccc1a0883083cb332c51784a51745)) (q (ReplayFast.packedGroup 6 0x1e240d7866901ea13fa026c64f104a21d402693c683df001c5c38bbf25d62eda0dac007173e4e8c63e40a585c602940da8d15083a41620dac4292c51065e0038b9f2b6630720aac0072b3104163ee83da81fb001cab240f9800e291cb5a8a0e81ef4b0401440db800e30ec62f89c101e1034e0038be5004e2bba065c61d10be549444088f4815b20a462085eb187a14a482640a38dc2264a03cd573041a034c0eb40759d561c2a02ec0070bb5011600380a2804702541099580803b1d3423f850a8013095c4ce400780460074003837f04b6002402e8197074e4e448c888c903ae43fc156807527ba03f43188651008a01e405792392c460414995407984b60dfc45c875b0501011600e805d0046001c464825b00120e9c0cb837f272246440eb82ad27ba19444f380450c1a07d42ba882f10fe43645b78c45138e296a02ec01d00120554011403786be0ae2019c0fb0052185c343401d8012008c00e805d008a01e40198037015a1d0c00e8023008a032c1d3837700661fdc417883110fe205c87390b52afa53cc86c81a123b60d1460381470d46004c0bb94ed064213ac36882431831032e022807900661d0c0198781159502b60228033015a20bc4758a4e815b00cc526838f008a008c00e825b10fe4364976872114961b4432f83a32a1a0d6415695c101f2280201bc033006e02b44be8c1e806f007401980230b4e2962019c0090046007402e8033015a00dc06d8023003a096c07b865301960e3c612955b05b61c7c32f85750da227242488689181e483430e86110c2e1bc44e9951500520d0c14282c50b89032e00e8023006602b407b80450a56096c0da855d0f022b9c1d387f71062439c85a886b133612ec25c80ca836b2b7402241398d46057207bc0450a5625f463440db808a14ac293801d00460174022801d14fa29a41c780d5184a556c16d865f25da15d44e486d10922194c90686890c22185c378802914ee47e452e4037803a008c02e80f7006602b406d8037006603dc2d480450a56318207bc01d0046017401980ad01b601142958a75091229a206dc01d0046017406d85a918e2041436740db808a14ac53e40cb87c60f8415b890880bb0deca3c4037871e08fa019c00901ee06d401b8023003a00cc12d8573105e21fc065839f00ba55b409c40cb808a15cc417887f21b220c4873966d028e42d400e80230ada07bca7491db01b61a8c52d84eb03fa0f8c0e4883d0a8612ec06541ef808a15cc417887f21b220c487389d9015e007401182ef03de31141c7852f05ca1c84368861d14c6197c37c8cd911f5032e065815c80bb008c1bd89310ae500de01b8023074606d400e825b06f606fc2b9883121ce53cc4ec80af222609bc50885a90ca62c0a01bc03701ee06d400e85731062017413285a921ce59b40a389d9015e008c12d83a318e2194c879826f050a0b1c1a28af1287a53b2132c5731062007402e803714e503e607e892280bb008c873966d216a15b4a7491db2afa1a8c168805d0026072207bc023036a03dc2b9882f106220e443f90e70ea60dbc02289d929f243640578b6d003a1d2ca748631076a444c62040f7836a15cc41890e729f20dbc011801d04ca03e41c780f705460b6c197865f2ae62d92132c023003a096c2b9883107460dec13794f3037e2c2207cc01d036a15cc41890e713b202bc02284f129f20dbc01183a305fe31dc3a594e90c620af407c817721e6004cabe834529da335419088692d423404b5d85c8836f1a8c05941b5804600742b9883121ce276405789f0827306fc0da40ad815a008e0118045803a00244db4023804606fc022800904ee0e3c1328023027206da132c01d04ca008c0db8cf914920b6c1c04277808a008c0048265036e28f43fb882f106221fc87390d92cda2f745e781470a560fc40bb843517ce53a40ca8a5520650116011800904ca06dc13b801d04fe08240228317071e08fc5ff427f84ca008c0db827f051e16a45f9428f871e008c0db8365116109fe2d48bde808b17645f3804517c109de1328023036e002418b8a4284cb09942ce828f004606dc4e88023036e0ba4004801d136e09dc13f88eb2cee29f213bc9b7041209da174c009003a26dc13f83170aea0cec67c89d102090a3e004828f14d10a460bb832284ff0d941cc873a84ef0c5c5454265837e008e004802304fe09dc132801d136e0a44417887f21b211a455d896915790a4613f80230fee27fa13bc01d04fe008c4ff8265041209da011c59d04fe008c1cc801d136e0a445028969140e280c2958d08852300741cc89b7115e14ac50340f981f2260c56c4023803a09fc2ce89b7142250b467c87251402282c01187ec81f32b2c07c8aea84ff1e0400e89b70ada009ca408a3b12d2072213ed675039109de2d48ac0848b439c1b7966d07e6265a065c2b701960ee211fc2db0fed089650880ed15910516075814483fb244c61f41ef922631520f6d2b702d61e0c28490e713b907a630e86fd0df6220436183a103a906b63da91732d5105ce2568172833f1bf437d952528d645bc112919303290486148812082eb072c37d414d8c82081c69e890e828b03d452441259462077c510405d86de0b240ee94ed24da0172090c2b507261372011c6a30045042e37992810b0d041624e860681e30d94a5c40d1824a183a055ca87107a) (q (ReplayFast.packedGroup 6 0xbccafc842b082a418a2cdd631103d165e7d8822d04b10d6e1ad88c2876b1b24137414382860eca0c0c38f076a539c3ef86a3216a060437e426986520ad41b082691131110eaad871f0bc20ddcb0583b3128e1aac3ef861f132a439c435885121a612bc31e84430fa5148e29196911c1d148e2918421082a3f922cad5950b2a3fdc2158ff88b2b105420b900a88e711cc283459186762c7c97b8b108b1701142c4c3bf03a60f220a1c2bb0fba050c3ef4575895628aa2b9ce4b1c9208ec6f242478ef61de43d387bd048d15c6253868c887710ecaa644b38c22185c321867b0396243a03cc0790dc212ca2b7c45926960e5a2b6c5c70b9a1a3202bc2b700ae09da2b1c8351d21157e02383ea807f09b401f4295883e44443f44007800e0a520e9c00703a515660038d4a85f7001c17d405f800e017a2aac00729c5153e00394348a67001c299454d800e31722a3c007133d150600389568a6b001c532452f800e291a296c00716f114ae0038ac68a4f001c602451f800e25c228bc007193114560038a708a23001c541450f800e2792285c00717b114260038c1089ff001c62944f3800e3132271c007188513760038c5e89b3001c64344d7800e2a22264c0071925131e0038b068987001c62c44c1800e31d225dc00717f912d60038c9e894b001c5dd44a3800e322a250c0071615127e0038c94893b001c63c4499800e328224ac007120112260038af8890f001c5804475800e2b8a238c00715a911a60038aee88cb001c5074463800e26ca22fc00718f911660038c6e88a3001c633444d800e263221fc007170d10d60038c2e87f3001c52b43f5800e30ca1f9c00718390f8e0038c3a8793001c51a43c5800e2e4a1dfc007177d0ee60038ab48743001c5d84397800e2e7a1c5c007176d0e060038b6686bf001c59a4351800e2c9219dc00716390ce60038aa08663001c5a04317800e2d2a177c00716d50bb60038b6285d3001c5ae42e5800e288a171c00716a90b6e0038a90858b001c5fb42bd800e2f9215cc007161d0ade0038c8e8547001c4e5428f800e320213fc00714f509de0038c2684df001c5f74245800e2ea2121c39b0a2a220c3c18d6503561b4440642418482090c122822d1e6613e481a4265846e08c47ad42599f9a3e3c1149046848b3ea427c8f1a848741041168fac84833ddc9008f74847f0e3cb2b421b86724e0a109c1d7041f1774156420d800e071463e41f58ab61c9c2c2419f8e021c0c0144181ad42540ca1d415f943e284c68d8a14824357443f740f3817202ec58c40d1a7aa434a05fc00714e229941948a56816b072c14840a78706169cabf80a6811f0d0c90c408b800606f406940898db60e5c05f81211a1d014e30e819e8007001c0e281d30006014c61d821b193d014e0de81c500a6000c044808b2abe001c64d8b0719261d5c0fe8bb68117027498d86670c3a21a4927808a8113001c56a80270112084c11f405380060714029800703a630ec00381d31942327c25888d119c9014e0e2800300a606f4003838f01a202d4aad955f26961c849768c9b0cd21b6c047818118b102d60038b0b016a2c1a068c00706d6263461b8ad5186610cc25893170fa61dd443888830f06201c74890d328be4bb49ae85e5029603cc2714053837a014a05ac4331a864baa029c09d0c3a110498d92510cce21a4029808b8122015e003955f190d014e106823e8007001c0e281d300a606f402b8ca119322c3c0af808b0ad6000a045c00703a630ec5b58757048256dc5df405780a6071402b800706d606f41c78089011612a43ab8241016a2d9cadb8bba816b001c0de80d5016a2e4c0fe8ae2816b001c0de80b503ea2a8205ac007071e02d40fe818116f102d61b58d692a5602d44d180d08117001c64a8b5d16020354013832f18a61e845fb4089800e30dc6178ad50eae022202bc1c5037a15ac04e931b0cce1874434808b000602740de81c50485000e254931b00060b04adf80230716015c07d84b9041d022e003808b1901084e49281e483eb56dc55a408983fa2e1a029c007038a074c1c78053011230ea0afc007187603f41668c5e8113001c0e981bd161e3284220810d02be2dac19782cd18be001c4fa836901121e84602415f800e074c04e931b0cce1874434808b191d02d61b483f52a5658648ed8e910fba0b5c0af8fd680a7001c0de838f0426014ca718369269608fcaad965712820ec486090cb29ce4bb405a82d10fba178433486370c661a9c36e81d104b1014e00381bd071e0da4029955b0e4219a40fa808f180107d600381bd071e556c390865f26960e8c0c08ab5154244cc1978af90252124c7ea418186d206043d0408f800e556c97687210bc20da45638b2512e20cbc33096570762539c65880b50fbe162c0b4824480a7001c9a582c1098a30dc56a8b8703ee07d49b991db03ca18c435183a32a1a50ac3ba82171d22023c0a3828500a613aa109c09d0426090e1c7823f2ab64bb436882430d46501a121c00723b623641fa8ae2847f001c61b8ad529023042109c007013a0e3c220820d2ab64bb4368931b0cce187443486f90d463a648ed809107ea2be2106c007186e2b5449281f503c9060600394e9065e1e0c58e818101be4d720fec38f022e42b443f94c5297e35949838501079107d621992a71106221c44487d30e9e) (ReplayFast.packedGroup 6 0x16d407e82f5040a087c7c94095808a59dcb3a83f309c60ad42aa84c106c208240cb405380ba01840298095030505560aa836f07e50256086861d0e4a05cc41286a32cea0824a2a83430f6e0254006809b034a093c0c49138834b00343da80dd229e07746be80910bb5025630e872502e62094358820928aa0d1c32a87b70c9e0abc0d2923d0052025412781898bf61bea07ec50b03ca14b413484ba812b515432787250f6e18740b9810d01fa062432a83eb092259d42f28343010202540c886fb0da206b4057811f0ebe1d8443f90e7283e17620d6d11508de10ea0d2d5251e2e094a0c4c72528aa0d0c32a82090c9e158434486fb233603740d688f883070184086805d04fa014a0b9c64f0e4a187432a88250d620752059c0eb01da14aa029c06100ba02cc022810d03921cb431a80530e5a05ca0abc10d0c2902ce03080b300b903f630e9534816706fc392861d2a6a02cc22c84c1017617043bd880104e61142059c0b3037e0114392861d2a6a03f427f85c5099217441c489a721ce1a8c3ef87ed1aa20e8207ec0b30e4a1874a9a891321ce1f7c07e8899098503f605d80b31226439c3ef8293113213ca059c10d037e0114392861d2a6a10d41f983f501760a4c17d405d80c2017405940db91061f0c3a4405d81b606fc06d805d07c6137422f80fd06ca055c29388990fba1f7c43f87c121ce50dca7c8517096a058424c82cf0db626849de415780ba117c07e84dd0712036c1f18157077e35b41348517096a058406a849882af13744df825b06ca4c4406a81a50da212640c1898081b7043415c81c90c3a1ccc06d85270df61b44b5a40db8e6613741c9805d139e032c399805d139e0efc1f1861d10be1bec44086d101b656bc9918139a85e1dd432f80e990fe1c8a06dc73303d2212c28b40b389ba0184177805d07c60cac07480b30e660e7c89494f5077d02ce26e80b3057201741f1832b01b6117a059c05d07c60cac15a83a7072a06fc22f836507ba1f743ef81e110fe1f0436e90e70f7612d412a94370a2e058424c86db277a550caf0865f02c6080c87f82b1077e06e40598157027103a603082ef0a4e153c0c480e9037e0ae2074c2ef0a4e153c26e805d07c60cac07493ec831313741c8805d07c60cac15a845f06ca07841ee8189096a1f743e0830f02c607c406d82b883e31b44aa086db09310176086805c80c3018413d845f05b613742cf931b04e21adc0f883bf037a0ae42cc948113be126491280250192355c28b427180c20b6c2cf931b03ba187413d845f09ba03f41f1845f04e20404b0486d10fbe1be43dd86a305b9167e030827b05b6117c26e82ef065a167c29384dd08be0e241b481bd075e0ae43ee8d232181167e22f84dd05de0cb40de82b906d218240808cb111c612643688ce68b33149c35b88d7077d162e2cf85990aed0f7e12d8129025e237c04782a686db34cc0eb865884f701840e182da80c3074c13d8061037e1dac692846509ae14bca1683df07f101860e983c906da01840df846503a614bcb3a8d1b0a210db60e983c90a6a0fe41b681d32cea14441be872d29be14bc12b877d21e109ee0e985350e4a09ec05f942d10561edc1e484d72c1e144406c86051a7e09fa13dc1d30a2a1c940e9858b07f2187c3f6827b0d46269c26b461f856a187c39281d32cee209488684d68c3f074c1e487250712144465e82e504d21874a9a84d68b171c940e9942d0b1620ac3db84d70a220364302960f04fe0f4c739461b81da0af230ac0bb0c0a0e8214fc355053d1706022891307e5113e2198497089d169622f83770a7214540e4859d0aba116405d87910eea1dec3bf887f100221f438586a30866125c22783d109d6055c95382bc8b3b01142e0442999fe4742179c2f30b3a10a42d28e2c8c1f451c22b460ba93652fa303cfdb1ed608dc80b457385de0cec9a582e888b70a848eb443187c610fc9a5843484e306f415c4247821a0724086804507c6117c0bb801305de0e3c19781e1096a22a40468f211fae344cac441a58cbe430205ec367017a211c1f940bd86ce211c05e95ef0f5102f61338197017a0d9c0d2815109820c5c138949d0c6259c422f41a586da091c0d24367817a1104133810d008a155406c836706da56ac0cb857308620694722877b0f4e527422f8d050982116c22883d31ca510c605e82d702a2395426086bf08be10c4a4e4573862e363493b9281242649c4275857302a213021b3c04507e60d9c87890e70fbe52541f946058172030c28845f384ce02e49b0405180a2227a2f5c8ed17e501464e680512cf9179e2f38ef31dfa107c77d45e78bce3c1c2038ef68bcf104c2f345e99d0639dc2048e7c8b03402c2c08ff68bcf102477a45e5871e0e6415e45dd8c22185c0cf45db84ee11444d484f2836707ac1418ccf03660c522ecc1e529f212ea14ac4d10529175628a838f09ae0b940f083f88ba30da4a1b81a1086a054426445c988b20b149dd84fe8b8b116421a832909fd17061f984c12abe117a2ddc047234116e622d83e7008e065209fd3250df204fc37b45b5862e0cc41af82ed29f203c687480f08b530bec0f084d885eb14240f084c283130d940c487c5129907d62b281f4857f0dfc15f86b505e916962ce840f1c7116867b296432b4e37fa2cec2f3085210942068e2e885310a4213891685e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1434126810b02e602ec0af89fa82e72c8c58c88d7153d001e09c86bd027a19cc39295330cee001c25384ab258a5ae41f28155012a340c8d241558be64d6204ac0950a261602003d5a1027204f433987252a6619dc32f81d30242082401186fb0da21b9c956808d02aa001c07683f1097614a47fb4007804602341f8848d1fee3a94403880b000e14a408387b309760a5c260415584de09140768008827319cc09c413d8d7a0f0a09cc725104a2d24090c1d3095903e630886e50cda08642ff40db99062beca248a7c81af035c06d40f18866136a06dc0db187a071c27940db94ba036c8678ada81b7070427940d7838a13ca065c3e92d6e0f9a053c81d04621e7204ac3ef0b02101c2098fea811310cc96e8da680971ccc0254083808a008a030d2a70a55012e05f8083011201141bd91ff00a606fca3c91290a560d341a78387012a018436883cb00960434382865306a60b14090816e81130dec8ff94790a15020e1bd91ff00a606fc041847527d627548948783014e13fa041c04506f647fc02981bf2252020c23893eb01121e0c053c86714c5020e1bd91ff021a06fc041809586f647fc02981bf0386008c02280cb012a11c4a3c9129014e0792065c1bf06f647fc0e1802300a6131ca3c91290976029e1a780a712c502561bd91ff00a60ddc0df94f9012a054435687750ef218c485687bd28f24a740ee82e1056a11d49f5850a814f0dec8ff8053037e18c432980a7017f070c01140a7808a022404a84c713aa1322044c47113aa10d2041c34f069a0dec029837707320a34382804500c20f2c041816f0112029c19c930d07d9029e029861d10be22043519427285e1cdc31894e1090d020e368835300974a7404780af0096434c09c81fe80c31beca88861d1a75008e04181bf0196008c28a83690a6a018406b80bf065a0b9430e89bf27fa07ac15f92b5086e0c54663863103b61c3410880a710e1035e04180cb00461454030853501b60fe415a887709ae035c4a080d511e2051c04681610e69036e065802300c214d41bf851507120da411f83b1219602bc3ee863121e6029e43f80f88047020c0bb80f1019606141c180db074a19443928cf9224614e40dd85d5137e008c05340f185b6036c06580830a2a0e3c4f383f902ee0e94aaf955b09ae4bb439082c10da2197c190829101e203e6953852e81e30d5468b833281b706fc04140cb8106032c0df8515071e036c00982e501e200bc0bb80f9079e33a4368930f05b503e61e482e5071e0fe419781e103be32f426b85112cee569416d8f770ea23c32078c5b111520fe40f084d681b7020c06581bf0a2a14d41c783c901b602fc19682e51572353401740db810606fc28a80610a6a0e3c1e4837301b608fc08b90cb01e209ac9fa40f186e606a4a5c941107f1036e04181bf0a2a01843828535071e0f241b98347070a4c44a7386d10db61a8c046947302f204fa065c3c906e6020c0658511037e14bc1cc83c904ae14540788535254e220c44587a30ea60ebc181830101b503c61cc825701e20acc1a286dd28aa1f74b0c82da81e305dc1d2825719aa0c8410186d101b719a41cc82990e45032e04184410a5e06fc07840838106144406584650e8a09fa065c1c908ca0e6c04185110a5e0e7c09e82db0e6651e430689cf07f20f2413a80c321e218ec19f8e030eea439c35180cb0dee217c29a86d105ca0cac06d40f18a2a14444b583c8812b53e487e8966810702541fc80830a5e072423296750e660b6c07c88630cd21b443c190e721a653e405784d70dee1bec35986c30c2203ec3cb8447079219dc39b409583921194041852f12220b6c3998377112a02541e48653011e218c05795fe812b119404188d70a5d020e0e4860d03920254ad082db08ca54bc1fc839f28f21ccc4b4834506920d2c1e4936725e6032c3ba88711d22434ca7c8147015e135c2ae82c12b4a05349d282c7078e0b5c2b584552b1a020c59940cb868e0d141cf839b215a21fc0d594bf02c6037c1909205253102560e4839f08ca0e6c29a967528f20d1c04a90ad10fe06aca5f92b702c6037c0b79299054e197c7728cea812b51e41bd83c9012a1ccc29a83f90eea1ee474894f9028e135c078802f01960b3419582e481e3157439981e9216e06dc17240bd8ade117a02ec36b06ea0e5a029c05d00c2014c04a8045017a03c43968159069e44a2078c061008a03c407ec36f06d20fca078c06100a6025402280fd0aaa0d7c19882e9062e03c43c840fd80a6018402e8095008a155408680bd0ca203f414289f11cba53b492b8fdb1fa2112c2e440fd8aaa19441c1897301fa1aa4141821d04ba552c4d540fd8706012c3929230817b011408680bd01fa15540aa80dd01b2055c0b988cf242649c40fd8e6682e70e5c1e29399074103f602280fd074210fc1e281bf109a0ee207ec04502ae043406c872d06fa568c05e88cf0a1210d41b981bf28f611c205ec04506760ba405e833106be06fc426833881bb10d405e843e812b018402e8053012a59d485e40958c9e59d40228555012a59dc392820928aa19544128343068e0e3c35186b101fa075c32280290c221a0c24880dd06be0bb44d3833081bb04340aa83ad0fc61e7c3b187dd0f820bd42d48087023a047c06f80dd0562023410185fb0db608f480e831104da0ad421f40fd8aaa) (ReplayFast.packedGroup 6 0x1bc057956f247218c40d9401f80f2025406b80ad071e015400f8b2d065a247c8f18acd1842159c46e401f86d60e3c1d9836b00f21f7c87390b521a650dc9b980af0c62037400f896524522fa206ec05500ae0eac04a80d70fba21fc86c8cad0119025604a80ad00f20e3c02a891f03822b3205ad5ab184102561bf8094815b01541c780ad06ca1cc42368180815b001c056807b15f502b6003807906ca0e3c4b28bf104b602b406b83a32aea55b40828b56815b001c02b805507560ca4453889916a202343ee893b191101fe2538653137501e603f8057000e29f41b5838f00aa0eacaaf8a770382281c0138243147e023406a80d700f20f5c50e407f80ae015403f80ad01ae015402b8a4f000e29f41b593f926e6476c39886310d460604570832d143902b602b8a4f06fe001c53e809586d60e3c15d941a80ff0704503407b8382015202bc1c500ab015c02a909d04fd015e02b8007056d015e1c7807b01ae015c59d84a280af015417d870504fe011402b955b0e3e1b4caf3805505f6556c390865f0e3e1b44122807b01ae0a8c37b91f90df219ec308861700524b0429e844280f701541d5807b011a015406a82fa80f7015417d8cd709b20ca413f84b71282478c46c814711960a3a02ac1d3056e000402a81bd091201ec06b807f094602541228073076902560fe848880ff01ec59d80d680f706f4244805503a60adc1b593f92876565c0cd86a30c620914570883305c61f7c196960880ab06f413b83ab09120154171832f00060e340e982b706d60ec43ee87df21ce42d497584d9096e12fc6bc405584ee1874333931b0406077402a80d7137a4e044d4405589122494013826e809b547c53e4049aa3e09fa010c0d701fe1ae200fd43715e650dc0e0828e802b14ecb454007816a1c1400f80530e4a07140e092c525ee001c0e380490c2e184430e927101b20134085867d00420f945a4821f012a1a8c35886ed0052066400a80ad00aa4c9200ac10700fe00547f68fef1f2a3d84751826d109d005600a844b11da03d47564015802a17ac5e98bdf134e2f1a026c0b5009a1c1400f8053038a4b1406c80490c3a184430b81c70ab61c940e092f7000e07d42c282e7011a0fec2a283e5012a042435888e70e2a1b441a183472742041c03d819301ba01fc090852909a903767318e650832397a04ac55b012902d6382801f07aa014a04acb4922461ac41a38c22809b1c1400f8053038e012404a81c5258a03640aa80ad011a1c9406b861d0c22156c0e0800711ce1bb438a834306c60d1c0d193a10eea1ff402640ad8c221c1400f805307f60714046867d16921bb47328e6109ee39ba04ac705003e014c39292f7009218749629271038a07042b281f511ba19f4416802102aa087c4a980b480931c1400f8053038e1c940e281c1258a4bdc003953511021bf437d86bd027a129c1f28049015206440488095011a23e431f8684812b13c44f4831d055e0492024c7250e0a007c02986fb0dfa1af4a9a813d094e0f942bd92c5105a12443688881038e07140e092f702be023495689e9027206540408049122a089c04a80dc80931c14029855b258a448c1b181730bce060c05685e9024205641e68393009105661cd81ed02a2292a090c12111de29841898a6c815b14a40ac816b015a30345308c51071e212a0c1c07f0306047c3b0876321ce1f8c4dc85e90a522b7c44c8ad0830728245028293141505ce06b815503461dd43bd90ad0ec64adc08f8a068273064c8c98091049e04e20afc705003e014c2ad872525ee001c47c86e30c7e448c1a3862f0a9614748e8871a82b3056479b84071e79056629984131e6901fe03f8ce3141104f639280070d1504e606b80dd04820cac1968c14824b093c9c580dc824302ec05c8bac80431c1400f80530ab6001c392867d0c22187489183430041042e392896e81bb035c5a28b2d114e2a7205ac04d162e235c590401f803e18fc324872502ea02d42ad801f0e4a19f430881092d16243205ad5a103a60724674801f0ca2074c327863f0c920e940bb80b511d2042410a930101b9007e3928ce9000e568434486850c3a007c938810b0242074c06e41218c22185c0038725104a50e4358834707f9042e00387250d0a184430b86890ab62d2489186b10dda0d141a1834700520c8418f82ad033246ca06ec0d90046055c72880dd032e3974197833b06ce0ba200fc725258a1fcc09040078e4a1c14003801f03a6014c674810b0c22187433895332b4204e409285a702b218b4337413982161c1400f80530e4a2094a1c813d0dda0d141a1831e824b008c938808501b2055c06e8e5f1cc639a47288445032e397419782e882171c1400f80530e4a042c324863f02e9007e092801f0e4a04e438786fc8273007c392855b03ce1bea092c01f0217001c392868c809b281c55f8af30aa22ab200fc0070e4a156c2c2856703ea4b1497b861d0ce249c417391a516921cbc891804d027a1bb41a2834306c6021418f92cf038a0234083807b0326064400f407b81b2148c6f68a0714ea28b45278a1d068229a200fc3bb12be23f400f8c51181a049456f838f2891001e3398705000e014c25384ab258a5ae40aa87250ab6448c1a483432a6604e435e83e5027a334433b8095234a3b942fa9155239647342b2866f001a01ec99e81bb055e)) (q (ReplayFast.packedGroup 6 0x2ac457e87dd0fbe18c4253887f21ce434c05792a708d62b0c39092290cbe55f43cc94ec828b071426340c3878a0cb419d407fa54e12ea03ed2a70a1500be04791328017008c2b38a050aca00bc398800b14da01f40b58a5b00fe129c0a681ff0d1101fe00381450046159c5028565005e01f40b58a5b001629b44c78731018602bc06c90d30eea42b403f8cc88187008c535843300fa001c0a28567140a0e6c2b2802f0186434c3ba90ad10fe1f5ca5f850109ea1c8c23e8578818729ac0118567140a1594017807d02d6296c398800b14da14e42a180c31456053c99f84b30c8605d20a7c023001629b44c78567140a059c0a7828d0cd203d40838ec90af607fa0a7ca2b00461cc40a741679456008c5358433001629b44c787310aca00bc2b38a0508924aac0a7ca3d00ff15ec1b6407d800e05141bb8023001629b42b38a050736150ca62967b0f06051c87387ff216a479c69a90d30d4602bc384863112aa29ac520843308924a5a005c0230aca00bc2588567140a0844005807d298a1e0c3c287d30e9a11ca03ec211000e0514011857b0afa159401784c50962159c502854502c601f43c187850f16439c3e9874d19ca3a4486982090a0a29ac0a380af0da20654887813d0df501f60118567140a1594017816b14b6058c005857b0afa12c4a5f8cc908ee0e8c29b88e90efe0db4a7c8a4100fe2932005c211000e0514011857b0aca00bc26284b10ace2814459820500fa05a40b3816b0fa614dc3c1877f297e3a44a7c903b01de053c0054211804615940d9802e80fb008c2bd8a6d0aca00bc2b38a05040a058c0b58a5b0412418403e92ad064508261cd848108fe140c3054205896253143c2874d012a141a0ffc0230aca00bc32f8567140a343c52d857d131e07fc36896b5147a0f2c0eb41ff80461594017865f0ace28146878a5b0afa001c4c78145040228f40ff96b4840319ac33681d707ee137a0ffc0230ace28142b2802f0a8a155c32f8a3d199203d43c187870f16439c3a781ff273e29aa0ffc43319ca13f424741fb8d2e080208cc0bb01d6125c08c875f0ec242b4873821a83eb39ec73f84f91c9d07c67f58ff9030a402a0f6cfe903523f920f5cf9b03d33e5c0c28f94803b10bc00e41e7885a00720f0c4210039077e211801c83bb107c00e4087810e00720eac49b00390726249801c8377107400e41b9883600720dbc427003906ce294801c8363105c00e41ad882a00720d4c41300390696208801c8347103c00e4199881a00720c4c40b0039061e204801c830b101c00e4183880a00720b9c42b0039057e212801c815b451c056415985765992053c5df014d05561ae835a82a315d41cb40038756000a0a2c20d14e504f62e3855e816b4bdc05a4005833e001209cc5c705bd04d6046959d02dd049600e8523010a1652090c1450449046e20c801c8217465c25b851a8213046c046930b02dd041636f8a8081ff04d427c84f71e55039e792813509f63ffa044c4b101110376246801c80fb17f403e847a81b701548aa868a81af2d1c0a88b2a814b029400e40b583a6020a012c025013306f41dc4025813a0eac086858900ba035c05a81b104a218744ef948127f20264252959728e6489431881d70052066401240d7878a07cc05ac0270a5902b6434886f054d02561f8801c81230e9c8a3860f1a260bf40c3407f85aa1cc400a94170146269203dc01d0b563a6411c40798d8a1ad4109406b85e60072033c06b273a0156119801c809b024400e404987a6007200fc55d06ee439c85a886b03464dcc2a5848a803b012400f807900ce1a8c00e8049003e0134534845100f623742a18567107a01540a392a480f7019c351801f0092114400e8557009a29a463088410fde10cc3bd877f0a6e200425792e3089d019e00f804900ce01e60038c6880cf012400f804d14d2476c43890ad00ce015200ec049003e114400e81c115cd019e00f80490382114200ec049003e0074632804d14d2069c228806718d24bdc6808775215a0152033c01f009211441cd804d14d224bc6568c60803b012400f804d14d2069c00e878300a90076024801f18c6007406b804d14d2439c9918b97003e01248738d0106fe0aec22892f71ac231a202bc653094e3e1a00ec4b10db64adc0b58d0f0f061e1400e87d2809b007c02481c508a101260e381c304fe013405c837300921e0c87390d30f220adcb3a828e8093071c0df84890386012202ac01f2a3e2b9a026c04b0489008631d90f101864a2200fc02100ae007c516838f00ce0134010c07b0042007c1c7909f28122ab2026c07b0da2008400f8057071e01541d58a2d140e235c51f811703fa066c856887f011a035ca5f94c50e42159406f848302c6197c84c87d71dca1492010c00700f62bec00f8bab0042235c5f84021809a1e1c3b1800700f62bec0108b570c3a0154398805714fa007c5d580eb26fe320c25385710f32192c44081d6809b001c03d8afb00ae0132010c00700aa5a7402b800714fa007c5d590e1071e503446b90ad17e21f741ed83dd004230a200fc007003e01e403f8afb06d225945f880ad1852015c1c78055075609e406b9481011a159446e80da80ff001c00f807f190656ac03c407f815a001c00f8c2911920da40738bf0803f02b403c805700aa007c03f80b50c3a0dfc9fe919f053a) (q (ReplayFast.packedGroup 6 0x3b42548491025e04c40de8029005e0954027805b0a7d013e1bf8ee5009e0aec07f804d057659ac33e85f10bba023c9eb88e916b5013e65b821d251a00341f4804c805f04bc0b28131025212a4017402982ca04c4094812f095200a4017c3df1dca00ba014c029037a12ac02580ed0952124404580f91896179427780530496557caad807e8053059425581bd026204bc02580ed095204d41ef808b04aa124402580f90bca13bc02985550052013c7ce8795001a5452027c7af050900a60148e99050a19f433f864d0c862a342bb4029809a19f434085c3050a013c2c58028826b05940988129025e12ac02580ed09523b940178c4b011500be01782130cfa04d20b2c1bd026204bc25580ed0ce619e433b816506fe32dc91482872332097c12a82d911fd0596254812f0ce60a1474c80ed04ee3b948e585f507be00344fb866e82af009c28540ed826203b4254861d263604d674c804c824719a415e40f9857a1164091846881db04c4772958081bb012425a863b07150346176804905d102b616280490975004e0df80128087187441d868d0c96154c48a40298c2219dc01492c10a9614f42734013800e05944c788a9074a05dc0de8023026a055c068801304b602b407c80e703b61b4406e85a5062e03b40218095010e382a076c023047212b414540dd800e008c987824681a3055c0b281bd010622a407e8023026a05dc00385e501a202ec0cb845f0a4e19a407688ab01b9065e0418135032e08cc2f282670aba329c0f2851f2c16556c39086a70885065e01182bd0c3619a40ea80dd100e202c87387671d220a0408e40d18bca05940de8083115203f40118135032e434c3ba880501a20af430d866901b9065e2f281bd010603f40118177000e117c1d987df0fc6439c3b1819d028e065404081d5023d055e0ab81bd004607e40cb80b9072e329c29641f982ae06f40118007077e149c12b92610535065e869877521ce1eac3ef9619057a524c1cb415782ca06f40118177000e004c12380230106055c351960b062e0e5c99180b90ef61d8c0ea8087023d055e0fc815721ce1f7cb0c815d832e017a0abd0d31d22055c0a3897902b90a060a38081032909fe1c7893c800b50740024165841204340df8204804b0e3c13f8025013205940de847482cb014c1c7811710fe436414081bd244a051403080c902ca15643b28fd709a62502140c1bd09410096029836b05020f149fc948128760094252428180a6066c08b90ad10fe009c28581fd02b6153213fc0530502030c9a5813f833613fa061c05306d60f149fc827f28760096a3986a3027e0094061428181324d2c066427f86d64fe4a409597094a18ec24f424b840a014c1b581bd08e214249fc95970c62009c0f2819b087e092c45e80af050a023c928910928561f7477287590aaa027430e804c840b008c10280530e0a16740118083040a09041c7827e8483014c22683f30a120e3c120961884ff081402980232abe586428784c30483512c12242058482020c003827f040a0f8c1f98ca703c909fe25a84c1194e12ea102c2410bca020c07e94f921ce1f7c1d9820484830814041802301fa001c1c782472c165864a2587dd0fbe21fc0e890e7216a4bb4390868f04810816102802284fb0514a7c847084f707247f342778cee04c402642758b2e3de207fce992cc9039e07f80e681130d7c17482ed05de0cec1c086ad011106c670b9023036240a2139ceeb014d09c67f99001030a4052137cfd11fa606147eb426b8fbe580a134c36b10e50976a009494828310041c281408377097482e9081037638ea12ec25d20ae06dc714425d8236078471b41fb83f63fa480181bb1c1d095619c802706a109469ae8060849f13040248458849b074c01142498cce3b94035413f871232c4988875902c61b4418587dd29ca04fa104c1bd0045036630280d9045d07c64b6800283133fcc80081891c2906b60358583041207c40d681b1211509161c787dd0fbe21fc87390b525da1c8436a82418bc208fe330823da3b64dcc991881a83e338c483b817320dd07b60f881ed030e07747fb4239892e1162119cca7058908be3998e70844b202422c40f783b603da10fd2430cee0aaa10dc6fd216e04e44e640db907634e406d868b0ada075a10ace3d03ba38a2109c9ef068644ca108c21104263b0c0cc8ebc8427057c0d48eb884233b0475d81a31d89082671d8e3d035238c20bec17d2d1d0816003859c80874f6404f85bb0082503c02141ff8db6138a0fdc1fb036e046c70441fb9c1a07847f3417582ea38340d68ff482eb06640db8e0a821f38540db900880bf029c6f8805f02ea3da202fcf67014e37c40fd8f0b23de3dbc02f8f631ebe0c240db81e11eca3d8492592431ca23a4c0878ee51e9e0924191822f066212ac50c41fb83f63da40538df11ece06b49238f6283f7029c6f8817582e63d9a053cf67014e3d8c0d48f69033205d47b240a7a3a207ec7b28f670bde17f47b48f4f03ba06447b08f0b26be3dac2d780a71ebd07ee7b3815f24223da20d7c01500b105d63408f70819b06f4243401b85760dfcb35825b019a48a41d1801b050105a60e3802282cf095c0d787b10c05053e6f482371bd5053637e86fb03f61a2a0a2c007029a0514575414d838e131a0a2cb0906d60e3c26381451416427ca2583b3128e) (ReplayFast.packedGroup 6 0x6cc7fb4027802609340298021057209e40138526805f0084017404583921162021c26f045207aa01cd28d22564e1403540218412004e01087330026012c0228039009e03ac021861d03aa1894345868d1d4e19b41528914808700e40758021009e01f4025810d03aa3a9cadc90ed22e63834117808701720cea01cc03900fa004c0258021021a01d41dc847523920d1c0ea805b108603b406f808719e20ce201cc0210e6601f4009839f0096043417f808f01724c8c1de87750ef60d1c43f876301b208bc01c964d0cbe19ac8b0948d0c3a010c0ea93bd023e1284040853104a5010e30e80210e66012c022804f1102010a047c2ff00a601f402583b90726012c03e83b927061e1c3b1878321ce03ac022843f06e20084027873300265124a7c8e9107420e2c0a381d50156047475384b90102036a03ec1bf004101d602982ff00ea03c2009c00700fa012c04882ff0026023c0784091804201f40258053037e023e1dc80b303aa436a03ec0210e66069c086810714f101d6ad080208097012c010c08f012206440868205004201f4234801300ea01142aa8007242218640b780951fa5023e010807d08d204341028091002601d40228555011e12b40b08fd91fae46240d48fd2811f0244047810d040a008403e8469002601d40228555000e117c0ea80ed207640f405d81a908b240c40b091888123023c010807d08d2001c22f810d040a024424880ed017611640b0816f012a02c40108007021a05bc04a8075062e382c6898ee50d32186c2a440b1ace6382a048c08f008a01d4010807d08d2004c04880b1272e447c0ba811281630c5c0fd94ed13c50246022802100ea0c5c03580a51dca53b40ea85a0811f008403a8087062d01f608691c6804304348e3808f00ea01f4029836b071e01142aa83ad0fbe42d48738007021a00840b780d5261e430436b86d30a8e50dc11f402180ea01f4029836b071e01142aa83ad021a08143ef90e70fba0dac1c79437126e07442ae82450041023e03a807d00a60dac1c780450aaa0eb43ef90e70fba21fc003810d040a142486c816f286611c40b09437086901f600990bc80eb01d485e8013071e014c84f804501fa18741d9944b128e4eac3ee87df0b6e1a8c43f87c103a2439c37c90d30da202dc058809100fa023c8738e910292328c4de88270c46019431e88550e7d0246009805321ce434c0588e910b6e0a3412082d110b21e8a03ac045217a001c08685a5040a01d42b484b702c205e40da822502aa186404882bc80eb001c22f810d040a004c271839507e60dc423185a50c3a05bc86c807511061a8c35390e7216a328c37c93730c4621ac3c884b9047a175c37440f18572004c26e40ed876e434a06ec4b701f6076c99f9601033e189c42940cda02a3fcc0f08e14818709d41328258818305cc0f0905e817b085471d4099821e405203dd035027a408a014c02902d229aa014c09914a200a403d8a0906d202f452f93f923b61a8c01187310302217c1968a1e817b0da403d8a09071a02640a18a50813302640038a84813301ec5048023073605a453587312ab6359436881810df60cbc30e8a1e8093287c0248a2081071cc430e84a700ff18940a6407b8382008a03cca1f142a18ac078405b8172008a027c39b0922007401184ad2cea020c027804b01d6349c040808721b60cec97d861d2b0235f477281ec809f012c1df80eb01722572014c0b515090086243801309fd007600e81c30956074c2548029009e008422c82c50d920332027c3bf08be149c029866500261f749e282b880434d2c014810d0386054400e84ab0a5a013c0e984a9037a0ee4144896d086100760e1804f098a12ac0e984a9005212440de801d00a6017403c80bd00b600849a588bd0a8203044b68431065222640808941218232c4a87843d0fb901e61d08459027e121a010c2b900420ee202dc05300420f12027c1c30956074c2548029021a013c009801d0bca01e402d807f195e01ea047d2a703c901fe02e839708d2048c6a2404f895612a4014849100a6013c03f8396809f124401484a90956014c04780ed009e01741c7832d01860264068c3af0fbe42d43e580cc811f023c1e240c38956014c0cd84ab095200a402981d301a2030c0f740d180ba4fe203fc07f08b1023e261808f09fd01ee2968027077101e61df85270412235c15c405b858a0e8446b8486809f0cec068807b05d1007601484ab03a612a44928573092212ac25481d30052016c59d8d13003a03fc03c80dd009e19fc0f680311d32494c303805f046a09b40a7404f9fe600c402740dd8d0203e203cc0ff095612a40e980290386016c59d8d1307460f44127832f022a19f4340901f0312037403c8434822b2cec68983d103d903fe24884ab0952074c014805b1676344c00e80ff1fa23f8c7e98681030e3f6207fc33d1d32494c9d2401d87420e2c2528049086606cc04a93170ff621c400e81e703de0204300823b2c1e06c207cc0851fe5023e024807a80ff093c03dc63b08661f6a03cc6110cee00a40938d81055a01e49db405b8262016c03d86790cda19ac130407b80b604a41d1884905560ab410b821904c604540ca83f706361be202dc129074619dc15582ad0432263c676400586fe59ac143868506aa1844002404f80f63b9447f402f87360e3c23440298956)))) (q (q (ReplayFast.packedGroup 6 0x488c006934e805b08849334003805e000402980130046007402f802d046e08d40199237000638440348ff92d0e17dc23c9018800700040298033246e004c011805f005a00bc11a801d0006016c706403380be00b40178229046a161c0018dfa805f000402980210065000e02980250002000c01a82bb0c22216cb43802f006e1bb418f82710686056201bc2f9031e168a017c6ef0de2166a016c02d005e381c01b885b027a09ba01bc01300460074027403380ea0ce2017c013004600747ea81b71fad00b6001805327a100260098023004a0004045400380a600940008013004600d4a83808a8003004c01181c30006004c011801d0012014c201802f0cd60e8c12680010bba185c33a803303961bdc16186b511d2570422d838502f65722000c0370026008c00e802d001200bc0018d130192014c20183a3049a01ac0498379000205c44c582a10282476409589068007004c0118009004e00bc32f80370042344c01c80030086025402281c9090e07f41d040458026008c00e8ff480870dac01084a1093e3514252400384f2000a01cc01300460074022402f806e004c011801d005a00241d186890d0e00bc377967306b2085c2d680390086011624e8045012a3fd2021c013004600b400e80090d0e00bc34486ef06b2085c1d185ad007221241bc81f1024900e600e8033019e241c051403796760022017c0130046007434486f10d0d00b60098023005a070c004402d967600b40098023038612740108469073600bc10b82190746007489780951fea072422c80fb131e23a42608163096206cc28c402d8026008c0178219042e00b41d1801d040e03ec06485ad05860de49b3912f000601ac16a867b0ded00b601782190746004c011802d04f2076c00182c326cd00b600980230386009c318937310e200dc010950d005900de010950d090d00be01786e50cda0d62017c3a30072010c01b802f0dce0d62021c6170ce21c42017c3a3007200dc01740398dc255da01bc65f0026008c0e180270c62014c01081db03ae01742e7858712520ce2017c0130046344c1d18053003a093434582a921fe0aac1ac8355068e18a414f86e1040e1bac0ec949f00d61734113818f09d60222016d34b0771009600980be803f004c01181c3004211a401b80d28037002459d801300360024013802300060084009838f0046000400f8133015e434c3ba877f10fe21f4030872128760e8c689807303e6197c3518067276e0ab200fc021094202540009189003e14ac03983b9022e3a941788ff4803f0084479888d0771006e013801300120dac1c78023004a434c0d080af028e04cc04e80970126064459d800305920aec00d802d06860d3c44882f7050e4abc35186310e1221c443c81f7215a20042628863015a0b141ff92d68037002400980231676000c013836b0342051c86980af074648bc00d86d111220d1c156865f005e1f7400f402f871e03a2012d0e70fbe007e1c786bb004d0026012801f006a004c011801d004e00241b5802f07660dac00980230fba1f7c85690e7216a53a49ae81ab21a63a448ed815301be02bc26687d3026611dc24084291fe9009600f8035004e002401780250026008c00e836b07621f7485688e321820ffc9ae8869090a40c2012c009003e00bc013836b07621f74856887f02b600d200fc0210012014c2ac801308ea125401a8023004e00bc00f8403090e10cc1b583b126224304a7390cb12821f7436c86d50db619842db87d71046133409d401f8042004c011801d06d60ee406883af0fbe439c00f802504f900d60138009006a008429580530042156413440358026008c00e802700120dac01780210072099c2b1825d2c06055c3ee87df215a0744873935d2c46037c07780af006a0f042c9875d04aa031419684ed1fa900e60098023003a00e404e938500ea010c2c3804ba4ce58142c6858f22e1010e0098023003a00240138d812422017c1b5804b008604f400f826a8073004c011801d00a600e403a81fb1b1a174c11581b713c501d619d88d706a1016e0ba8e0f034a3fda029c01300ea008a004c4e3004211a4004849d02d600bc0d58009093a07fc01794a88013004c01180750026008c0138053003a002402d807d2c1e004c011801d03f501f622c8031049e09ea02dc4c100b6138a004c02700a61304271800900b70fcc2aa832680130c5c0098023003a4894a3982cb001203241bc8033087201aa019c6170c22114c0eb897f006500261cb802108d2138c15e803902ce03d4175800880a7014c009802300b601d604e808680b72714009802302fe0074ae6815c80a7004c0118459003a25b40298193010e01f2029c013004625b422c84b700b61b0c029853909ce01d404b83e880eb004c01180870aaa004c011801d00e9021e00e808e80a7004c011801d010e014c047c61d0491014e0098023003a021c18b80530392174a043c0130046027403ec55500eb07247ea405b8026008c00e8459216e13ac29c8e9903924c6c18b8053123a477c46a4053896e2d4c5b4404f9faa3f5c0af8fd88097017c2c391df0096013c08d8fd704523e6a027c45d1fa9012e7e882291f29009e009824d0046083402980271676000a013c013049a014c01082b9004e162446b85270026093401181f305764bcc26780c727a244bc24c84b5012a) (q (ReplayFast.packedGroup 6 0x3c7c7e48e9b1eae04dc0e6803b05a63ff411b8793142e038454b40239dbe06a4770401f803a005c0c8803500ba008403a813d167625847d68fa903523eba00ec191006a017400b802100ea04f400e801f004606640d480552091008e00f801d002e064401a805d004201d409e80470326009c2788b3b0352508c92790c505f2008c7688f151e9a0b4c11496ac80470be41018305004608a40618a6f1da9008e182936d14322a640758e8e803f007400b8191006a01740108075027a011c0c9802709e2007c59d9423249e431417c802300563bf47c19073045216fa015c30504621dbc50c8a9901d63a2a011cecf1e7a3c4479f82312d5d007e00e8191006a017400b802100ea011c1e881931dde3cbc03d924f218a3dd481b822d0b7d007601a805d002e00840c88193003a007c8194021808e483a00fc0470072027c0368071027a431479d8efb20d2454c836401d802e011c0c883ef00ea04f400e8f4707de01d486281a31e86007c37e401d802e06441f78075027a080c023805d0326009c01a84f11fae0c1459d9423249e00749b6802304523e2200ecba70c263a3200bc191004200fc00b801f007a012400e81871e960c141ce9040803b06440108041007a0124015801700a60c1468f8d1d003a3cea029c1910042010401e80490056005c6c28d83003a40ca024c017003e01040108fca803b0074024403d802e007c02080211f96005c00f8021032200f47a5404980fe214a01ec1cf002e007c020803f0042064c02e8027006a13c40328b3b1e1204dc01e816d0ee21e6c02490ed00a6038c0778a0280a73ad440e8ec480930204012867721da0aac8078a3b157604645e9403d807a27e200bc191002e0124908892100e5012602580330d0500ae7988305060e3d2200bc0170096010401f802103260644013803500a642cc015804880a7484433a80728057012c0108191006a00e4029954b066a00ac28e405388d60d5c014900302223992024ce9b1d6a3a347608ec71d8a00f422285df046216ca00bc03500ba005a020c05d03222cec4b0403f80423fa2015c04100e200d402e809e804708c49b6402180ba06440c98027006a13c40108b3b223e00fc0118eed1e5a3e9c015830d250a40b2015c0652be63dcc0e6813700e2027c0208e73005646d43b6877107b21e6c0508eb32906455414680532055008e01f8035004201c402e809f008200ac59d911f2be6064c0c88027005a13c402480231ea63c3c72981cf00ca04dc182816d0eda1dc41ec879b01423a54a419155051a3df4029c5e30415008e01a802d004e064c0c8805d1676008401f80672be6447c0248039020a008c11b822924223ed2011c2d300e2027c020802b2be6014c0118b3114422d1c17c80b50d460162011c071013e00ac02982d3039a020426980231436035c54d8337016a052c3e487cd169a1e3c0708dfd03c5008e88f8071013e57cc0118087144a27ec1bb89ea810f447c011804100b1008e0118fb880b3582c59b85bd223e582c02c8305061239647db80bb017217e45af84670b2101661b48aa3071e0972029c2d316522ce493280b52c162d0a024cecd1da63b6c114830516722a6450c83692a12068201fc021006a064c0c8805d2be62cec88f8071013e01040298049007e007c94286fa807f077408d8b3b00ce012c2358f65007e3c0a024d211004100fe08d84d105a6012472d803f1f890126114804916b22cfc05d83051c9d014e010921103ba046c0c984f100aa41247788295205d00860c88059097a152c29d852103260174013802d006a00e459d896100a617b449080210cfa19dc00386170dda23e407b862f1b0216f4053826f04e607a4114808680a7014c00f80898116057c044408b8116066408d904e8117022c82a40538322016429d80390042014c04881dd20ed005e0078017013d023e02980911dfe41dc299906e80bb018c04d819300ba023c00f861d0df64a140f64093828a03ac529407f8a9601fa048c187030a422a029d05100a606a482f408f807200cc010819109c1022e0c29062811301f40d481dd209501fe01c928508c1012e025819100fe19ec9088072810f285c54b8b3728122caa03fc0330dfa172c03f4067896e019a025c087007200cc027804b2bed021e052867b0375020e041808720fa06a4832408782be068c8354083a11241c40cc908280fb01f4829904d0346416203ec07d20c2061c83c407d830606e483440018106000203ad68f000101ce0d7800080af015c000406b82fa000202cc059000101a610d800080cf479c0004063995a0002030d10f0001017e69a8000802b0054000405d81960002028c0510001016e121800080ab3464000405392b20002027c8dd0001012e0968000808b1e34000404380c6000201cc565000100de2ab8000806b071400040338e620002017c567000100b60e38000804f07040004025894e0002011c727000100862c28000803f160c000401d8afe000200dc55b0001004e0098fe903be383a009c17303ba3822004c1ad0001000e02f89ab045208d46fd4001805a00240128001006a0aec013800306fe004c011801d0042007c6b0801b11061e0c06f82508007000c016c05300020094a838034800700bc00080530026008c00e8003005a00cc0258f9c806736346c081fa805b363491b802d00aa) (ReplayFast.packedGroup 4 0x4e37d80a90011002e019861d0df602a40268e9904a5001600b81950066001442f861d231a004a002c06300160054002400b832a00e40198063006e465c034918d0dda00aa002c02d004e065401c810500c62cec01a85b90026185c0fd81250cee18440198795223e0bf44b98019043e002c1d480048017256c0019179001638fa00ac04b2bee19f4009400b81e64ce2000c02d0066011c000813d218a1bf2000c035007a00a4031808d009e011c0c883e119c20004a11809f29da01bc0738001032600cc00a805f0d66013c670803500c6023401786d10dda08440058033000e00d4987812106da01dc13f400b805e00cc01a800b09960db40eb801d010600fc23e81f4807f044405c891d162900f602380311f160fa436180330df900ee01d803d1b9607846cc403d82e6077c6ca403b997e32ec0ee8cb2803705bc00d8108805702f4060908b03be4172009c0131fd6402c0f08e108053005c8c4402383aa07240144021811201f200fc033009e187402b854500c20076095937a802f008c00f801d002e064401a805d004201d409e804703262cec92790c512c23d547df8f1d1f763ef476e82370b7d008e00f801d002e064401a805d004201d409e80470326009c02080232846493c86282f9005606a474e8f591f9a0b4c26980928057))) (q (ReplayFast.packedGroup 3 0x64c0474001800a00cc00580010026008419286fa802700cc00580350002001442d801f032200b404680231265002e0198098800f185c308861d00664f5c18c8201041d001601c8033000e004c01b84b7002e002c00284e5009a00ec35986c30df623e4371933d01ba1a12005c0630072185c08586ed00a1001601980630026002c74c800508ae1b8c37d400b801a0f2c1f440058026005c0138005000e018c59d803500ea010c035800b04464e2c4fd805b1449004e031801300620214004806310ca004e00b80330199000e001807913f500160198005002e06340099247002a00dc25b80450dda13a200ac0630249) (q (ReplayFast.packedGroup 2 0x340818e990022477c09c80050cee124430e81950316263c001913b000d000e155800280270004004802500163e2c0078035004e0034081924b23be0014b39809501ca3a92005c009000a0004b39868104e10026002803300161bec9568008801700cc00080250dfa002c02392d08017000400291890066) (ReplayFast.packedGroup 0 0x401a8005001219f400d801300020024012800b1f16003c01a8085004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34589 : (runProg 6 (evenMask 217) (s34589,get4 s34589 0) p34589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h63 h64 h76 h80 h88 h92 h100 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u127 := (R u63 Z3211 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z934,Z4771,Z934,Z934⟩,⟨(R Z1815 u100 100),Z5572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2628,(R Z6811 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z141,Z3881,(R (R Z7802 u64 64) u108 108),Z141⟩,⟨(R Z1142 u88 88),Z4870,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1990 39),(R Z5756 u100 100),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2883 120),(R Z7015 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z347,Z4233,Z347,Z347⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7265 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R Z4432 u100 100),Z550,Z550⟩,⟨(R u93 Z1533 93),(R Z5433 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2477 80),(R Z6502 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3460,(R Z7532 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z985,Z4792,Z985,Z985⟩,⟨Z1833,(R Z5608 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2687 49),Z6839,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z5203,Z1187,Z1187⟩,⟨Z2043,Z5855,Z2043,Z2043⟩,⟨Z2942,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z380,(R Z4276 u100 100),Z380,Z380⟩,⟨(R Z1409 u92 92),(R Z5330 u100 100),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2239 u108 108),Z6272,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4494,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,(R (R Z7575 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R (R Z7712 u92 92) u108 108),(R u65 Z62 65)⟩,⟨Z1018,Z4817,Z1018,Z1018⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u120 Z2763 120),(R Z6890 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4014,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1292 93),Z5226,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2985 124),(R Z7145 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5358,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2317 109),(R Z6406 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,(R Z7369 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4556 u100 100),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z7604 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R Z7769 u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4842,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R Z5708 u100 100),Z1966,Z1966⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z6973 u24 24) u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z302,Z4203,Z302,Z302⟩,⟨Z1332,Z5252,Z1332,Z1332⟩,⟨Z2179,(R (R Z6122 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u124 Z3029 124),Z7221,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4369,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1499 93),Z5397,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R (R Z7502 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z898,Z4650,Z898,Z898⟩,⟨Z1755,Z5535,Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3616,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u1 Z15 1)⟩,⟨Z960,Z4775,Z960,Z960⟩,⟨Z1821,(R Z5588 u100 100),Z1821,Z1821⟩,⟨(R Z2651 u56 56),(R (R Z6819 u24 24) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z163 u12 12),Z3885,(R Z7819 u108 108),(R Z163 u12 12)⟩,⟨Z1146,Z4884,Z1146,Z1146⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5772 u100 100),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7040,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4247,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1370,Z5296,Z1370,Z1370⟩,⟨(R Z2212 u47 47),Z6228,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7277 u64 64) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4444,Z557,Z557⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z6524 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,(R Z7546 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7691 u92 92),(R u65 Z34 65)⟩,⟨Z991,Z4800,Z991,Z991⟩,⟨Z1837,(R Z5615 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3997,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z5210,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2072 120),Z5976,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2963,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u80 Z388 80),Z4289,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1414,Z5340,Z1414,Z1414⟩,⟨Z2244,(R (R Z6354 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u124 Z3303 124),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4518,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),(R Z5468 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2520 113),Z6572,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3533,(R Z7579 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R (R Z7722 u64 64) u92 92),(R u65 Z66 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4824,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1940,(R Z5665 u100 100),Z1940,Z1940⟩,⟨(R u120 Z2771 120),(R Z6906 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z277,Z4024,Z277,Z277⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨Z2140,Z6024,Z2140,Z2140⟩,⟨Z2989,Z7163,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z465 14),(R Z4330 u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1487 93),Z5367,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7381 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4568 u100 100),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5514,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3582,(R Z7612 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R Z7776 u108 108),(R u1 Z104 1)⟩,⟨Z1101,(R Z4849 u100 100),Z1101,Z1101⟩,⟨Z1972,(R Z5715 u100 100),Z1972,Z1972⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z6977 u24 24) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z308,Z4212,Z308,Z308⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨(R Z2185 u108 108),(R Z6166 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3051 u127 127),(R (R Z7232 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z530,(R Z4382 u100 100),Z530,Z530⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5406,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R (R Z7506 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z908,Z4656,Z908,Z908⟩,⟨(R Z1761 u100 100),(R Z5542 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2591 49),(R Z6720 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z969,Z4782,Z969,Z969⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6823 u24 24) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z167 u12 12),Z3922,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1161,Z4896,Z1161,Z1161⟩,⟨Z2030,Z5796,Z2030,Z2030⟩,⟨(R u49 Z2902 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z357,Z4261,Z357,Z357⟩,⟨Z1382,Z5314,Z1382,Z1382⟩,⟨Z2231,(R (R Z6246 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3205,Z7311,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4452,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z7556 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7697 u92 92),(R u1 Z38 1)⟩,⟨Z998,Z4806,Z998,Z998⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2734,(R Z6855 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z249 14),Z4002,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1200,Z5215,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z5988 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2973 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z397 80),Z4296,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5345,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6368,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7346 u92 92) u108 108),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4528,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5476,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7585 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R Z7740 u64 64),(R u65 Z70 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4829,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1948 u46 46),Z5673,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2775 120),(R (R Z6947 u24 24) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨Z2151,(R (R Z6054 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2999,Z7182,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z478 14),Z4341,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),(R Z5375 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7490 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4583 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5522 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6640 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7783,(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z4854,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u120 Z2867 120),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z317,Z4218,Z317,Z317⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2189,(R (R Z6186 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R Z7247 u64 64) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4401,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),Z5420,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6486 u24 24) u88 88),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3428,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3428,Z3428⟩⟩,⟨⟨Z923,Z4676,Z923,Z923⟩,⟨(R u39 Z1770 39),(R Z5549 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,(R (R Z7650 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R (R Z7674 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z980,Z4787,Z980,Z980⟩,⟨Z1829,Z5601,Z1829,Z1829⟩,⟨(R u120 Z2667 120),(R Z6830 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z179,Z3982,Z179,Z179⟩,⟨(R Z1170 u24 24),Z5196,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2035 39),Z5809,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),Z7098,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4269,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1403,Z5318,Z1403,Z1403⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨Z3209,(R (R Z7320 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4474 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5455,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R (R Z7570 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R (R Z7704 u64 64) u92 92),(R u1 Z42 1)⟩,⟨Z1005,Z4813,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R Z6863 u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z261 14),Z4008,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1278,Z5222,Z1278,Z1278⟩,⟨(R u109 Z2115 109),Z6000,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z7137,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),Z4317,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7361 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z759 80),Z4536,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1642 80),Z5492,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),(R Z6598 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,(R Z7596 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R Z7748 u108 108),(R u1 Z89 1)⟩,⟨Z1065,Z4836,Z1065,Z1065⟩,⟨Z1957,Z5688,Z1957,Z1957⟩,⟨Z2779,Z6961,Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),Z4194,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,Z5247,Z1327,Z1327⟩,⟨(R Z2158 u46 46),(R Z6076 u108 108),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u63 Z3017 63),(R Z7216 u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z495,Z4350,Z495,Z495⟩,⟨(R u93 Z1495 93),Z5383,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5527,Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R Z7797 u108 108),(R u65 Z128 65)⟩,⟨Z1128,(R Z4862 u100 100),Z1128,Z1128⟩,⟨(R u39 Z1983 39),Z5738,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2874 120),(R Z7000 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z332,Z4227,Z332,Z332⟩,⟨(R Z1357 u92 92),(R Z5272 u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2198,Z6196,Z2198,Z2198⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7256 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4426,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,(R Z6494 u92 92),Z2469,Z2469⟩,⟨Z3454,(R Z7519 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨Z1811,Z5557,Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z6805 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,(R (R Z7654 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z9 1)⟩,⟨Z936,Z4772,Z936,Z936⟩,⟨(R Z1817 u103 103),Z5575,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2644,Z6812,Z2644,Z2644⟩⟩,⟨⟨Z147,Z3882,Z7804,Z147⟩,⟨(R Z1143 u88 88),Z4871,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1993 39),(R Z5759 u100 100),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2887 120),(R Z7016 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4235,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1364,Z5283,Z1364,Z1364⟩,⟨Z2209,Z6216,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7266,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,Z4434,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),(R (R Z6506 u92 92) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3462,Z7533,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7688 u92 92),(R u65 Z30 65)⟩,⟨Z986,Z4794,Z986,Z986⟩,⟨Z1834,(R Z5610 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2688 49),Z6840,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,Z5206,Z1191,Z1191⟩,⟨Z2045,Z5956,Z2045,Z2045⟩,⟨Z2946,(R (R Z7108 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z381 80),Z4278,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1410 u92 92),Z5331,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2240 u108 108),Z6284,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7333 u24 24) u88 88),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4506,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1590 93),(R Z5464 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6566 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R (R Z7576 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R (R Z7716 u92 92) u108 108),(R u65 Z63 65)⟩,⟨Z1019,Z4819,Z1019,Z1019⟩,⟨Z1934,Z5658,Z1934,Z1934⟩,⟨(R u120 Z2764 120),(R Z6900 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4015,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1293 93),Z5228,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6012,Z2133,Z2133⟩,⟨(R u124 Z2986 124),Z7146,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4325,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5361,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3324,(R Z7370 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4562 u100 100),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3574,Z7606,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3850,Z7770,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4843,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R Z5710 u100 100),Z1968,Z1968⟩,⟨(R u63 Z2802 63),(R (R Z6974 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u39 Z304 39),Z4206,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨Z2182,(R (R Z6124 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u124 Z3033 124),(R (R Z7229 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z512,Z4371,Z512,Z512⟩,⟨Z1500,Z5398,Z1500,Z1500⟩,⟨(R Z2381 u78 78),(R (R Z6472 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3395,(R (R Z7503 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z904,Z4652,Z904,Z904⟩,⟨Z1756,Z5536,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6708 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z962,Z4777,Z962,Z962⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨(R Z2652 u60 60),(R (R Z6820 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z164,Z3886,(R (R Z7822 u64 64) u108 108),Z164⟩,⟨(R Z1147 u88 88),Z4887,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5774 u100 100),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7044,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4248,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R Z2215 u47 47),(R Z6232 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7308 u24 24) u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6528 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,(R Z7550 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7693 u92 92),Z35⟩,⟨Z992,Z4802,Z992,Z992⟩,⟨Z1838,Z5618,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6848,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5211,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2076 120),Z5980,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2964,(R (R Z7112 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z390 80),Z4290,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1415,Z5341,Z1415,Z1415⟩,⟨Z2247,(R (R Z6356 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u120 Z3304 120),(R (R Z7341 u24 24) u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4520,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1606,(R Z5471 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6574 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,(R Z7580 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,Z7733,(R u65 Z67 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4826,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1943,(R Z5666 u100 100),Z1943,Z1943⟩,⟨(R u120 Z2772 120),Z6911,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z283,Z4025,Z283,Z283⟩,⟨Z1309,Z5236,Z1309,Z1309⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨Z2990,(R (R Z7176 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z466 14),(R Z4332 u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6444,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R (R Z7382 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z830,(R Z4569 u100 100),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6630 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,(R (R Z7617 u64 64) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7778 u108 108),(R u65 Z115 65)⟩,⟨Z1105,Z4850,Z1105,Z1105⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨(R u120 Z2817 120),(R (R Z6978 u24 24) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4214 u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1350,Z5261,Z1350,Z1350⟩,⟨(R Z2186 u108 108),(R Z6168 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z7235 u24 24) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z531,(R Z4384 u100 100),Z531,Z531⟩,⟨(R u29 Z1504 29),Z5410,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6480 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3417,(R (R Z7507 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z920,Z4666,Z920,Z920⟩,⟨(R Z1762 u100 100),(R Z5544 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2602 113),Z6725,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,(R (R Z7646 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z22 65)⟩,⟨Z970,Z4784,Z970,Z970⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨(R u120 Z2661 120),(R (R Z6826 u24 24) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z172 76),Z3923,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1164,Z5193,Z1164,Z1164⟩,⟨(R u39 Z2031 39),Z5797,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2907 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z360,Z4262,Z360,Z360⟩,⟨Z1383,Z5315,Z1383,Z1383⟩,⟨Z2232,(R (R Z6248 u24 24) u88 88),Z2232,Z2232⟩,⟨Z3206,(R Z7313 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4462,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7698 u92 92) u108 108),(R u1 Z39 1)⟩,⟨Z999,Z4807,Z999,Z999⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5633,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,(R Z6856 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z255 14),Z4005,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5990,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2975 124),(R Z7118 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4306,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5346,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6376 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7347 u92 92),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4533,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5479,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R (R Z7587 u64 64) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R Z7741 u108 108),(R u65 Z71 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4831,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1950 u46 46),Z5675,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2776 120),Z6949,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z292,Z4043,Z292,Z292⟩,⟨Z1321,Z5241,Z1321,Z1321⟩,⟨Z2152,(R (R Z6056 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u63 Z3011 63),Z7205,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4342,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5376 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5523,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6644 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3593,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7784,(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4857,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1978 39),Z5732,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2869 120),(R Z6982 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4219,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1354 u92 92),(R Z5268 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2192,(R (R Z6188 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7248,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4416,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5421 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6488 u24 24) u88 88),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3430,(R Z7512 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z924,Z4686,Z924,Z924⟩,⟨(R u39 Z1772 39),Z5552,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2612 113),Z6796,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z26 65)⟩,⟨Z981,Z4788,Z981,Z981⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R u124 Z2669 124),(R (R Z6832 u92 92) u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u76 Z181 76),Z3983,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1172 u24 24),Z5197,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2037 39),Z5838,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),(R Z7100 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4270,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1406,Z5320,Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z6260,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7321 u92 92),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4476 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5457,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R (R Z7705 u92 92) u108 108),(R u1 Z43 1)⟩,⟨Z1009,Z4814,Z1009,Z1009⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6868 u64 64) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z262 14),(R Z4009 u100 100),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1281 93),Z5223,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z6002 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7138 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1470 29),(R Z5353 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R Z7363 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z776,Z4546,Z776,Z776⟩,⟨(R u80 Z1648 80),Z5494,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R Z6600 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,(R Z7598 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7749 u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4838,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,Z5691,Z1961,Z1961⟩,⟨Z2780,Z6963,Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),Z4197,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1328,(R Z5248 u100 100),Z1328,Z1328⟩,⟨(R Z2159 u46 46),Z6080,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3018 63),Z7217,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4352,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),Z5384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7798 u108 108),(R u65 Z129 65)⟩,⟨Z1138,(R Z4863 u100 100),Z1138,Z1138⟩,⟨(R u39 Z1984 39),Z5741,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2877 120),Z7001,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨Z1358,(R Z5275 u100 100),Z1358,Z1358⟩,⟨Z2199,Z6200,Z2199,Z2199⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7258 u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4429 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),Z5429,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),(R Z6496 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3455,(R (R Z7521 u64 64) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z931,Z4768,Z931,Z931⟩,⟨(R (R Z1812 u100 100) u103 103),Z5566,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,(R (R Z7655 u24 24) u88 88),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3680,(R (R Z7661 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z941,Z4773,Z941,Z941⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6817 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z148,Z3883,(R Z7807 u64 64),Z148⟩,⟨(R Z1144 u88 88),Z4874,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),(R Z5768 u100 100),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7017 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4236,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨(R Z2210 u47 47),Z6220,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R Z7271 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z555,Z4435,Z555,Z555⟩,⟨(R Z1552 u78 78),Z5436,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2482 u108 108),(R (R Z6508 u92 92) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3463,Z7537,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7689 u92 92),(R u65 Z31 65)⟩,⟨Z988,Z4797,Z988,Z988⟩,⟨Z1835,(R Z5611 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R Z6841 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3994,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z2048,Z5964,Z2048,Z2048⟩,⟨Z2952,(R (R Z7109 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z384 80),Z4286,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1411 u92 92),Z5335,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7334 u24 24) u88 88),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4514 u100 100),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1591 93),(R Z5466 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6568 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u65 Z64 65)⟩,⟨Z1025,Z4820,Z1025,Z1025⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2768,Z6903,Z2768,Z2768⟩⟩,⟨⟨Z270,Z4022,Z270,Z270⟩,⟨(R u93 Z1299 93),Z5229,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨(R u124 Z2987 124),(R Z7152 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨(R u93 Z1485 93),(R Z5363 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z7376 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4563 u100 100),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5511 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3575,Z7607,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,Z7772,(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4844,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1969,(R Z5711 u100 100),Z1969,Z1969⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z305,Z4210,Z305,Z305⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z6126 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3034 124),(R (R Z7230 u24 24) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z524,Z4372,Z524,Z524⟩,⟨(R u29 Z1501 29),Z5401,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,(R (R Z7504 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z906,Z4653,Z906,Z906⟩,⟨(R Z1759 u100 100),Z5537,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2589 49),Z6714,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,(R (R Z7643 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨Z967,Z4778,Z967,Z967⟩,⟨Z1823,Z5591,Z1823,Z1823⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6821 u24 24) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3914,(R (R Z7832 u64 64) u108 108),(R Z165 u12 12)⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5777 u100 100),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7046 u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z353,Z4254,Z353,Z353⟩,⟨Z1380,Z5301,Z1380,Z1380⟩,⟨Z2229,Z6240,Z2229,Z2229⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7309 u92 92),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4449,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5444 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R (R Z7551 u64 64) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7695 u92 92),(R u1 Z36 1)⟩,⟨Z993,(R Z4803 u100 100),Z993,Z993⟩,⟨Z1839,Z5619,Z1839,Z1839⟩,⟨(R u113 Z2720 113),(R Z6849 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3999,Z244,Z244⟩,⟨(R Z1198 u88 88),(R Z5212 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5982 u24 24) u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2965,(R (R Z7113 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z392,Z4292,Z392,Z392⟩,⟨Z1418,(R Z5342 u100 100),Z1418,Z1418⟩,⟨Z2253,(R Z6360 u92 92),Z2253,Z2253⟩,⟨(R u120 Z3305 120),(R Z7343 u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4525,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5474,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,(R Z6576 u108 108),Z2522,Z2522⟩,⟨Z3538,(R (R Z7581 u92 92) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7734 u108 108),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),Z4827,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1945 u46 46),(R Z5667 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2773 120),(R (R Z6920 u24 24) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z285,Z4031,Z285,Z285⟩,⟨Z1310,(R Z5237 u100 100),Z1310,Z1310⟩,⟨Z2146,Z6036,Z2146,Z2146⟩,⟨Z2991,Z7178,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z476 14),Z4334,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1489 93),Z5371,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7385,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5519,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6632 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3586,Z7620,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7779 u108 108),(R u65 Z116 65)⟩,⟨Z1114,Z4852,Z1114,Z1114⟩,⟨Z1974,Z5719,Z1974,Z1974⟩,⟨(R u120 Z2820 120),(R (R Z6979 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4215 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1351,Z5262,Z1351,Z1351⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z7238 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4388,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z6482 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3424,(R (R Z7509 u24 24) u88 88),Z3424,Z3424⟩⟩,⟨⟨Z921,Z4667,Z921,Z921⟩,⟨Z1763,(R Z5545 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,(R (R Z7647 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z971,Z4785,Z971,Z971⟩,⟨Z1827,(R Z5598 u100 100),Z1827,Z1827⟩,⟨(R u124 Z2663 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u76 Z175 76),Z3946,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5194,Z1167,Z1167⟩,⟨(R u39 Z2032 39),Z5802,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2908 49),Z7085,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z366,Z4263,Z366,Z366⟩,⟨Z1386,Z5316,Z1386,Z1386⟩,⟨Z2233,(R Z6250 u92 92),Z2233,Z2233⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4463,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5452,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6542 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R (R Z7568 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7699 u92 92),(R u1 Z40 1)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5636,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2743,Z6857,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z256 14),Z4006,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z5992,Z2107,Z2107⟩,⟨(R u124 Z2976 124),(R (R Z7121 u92 92) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨(R (R Z1438 u12 12) u60 60),Z5347,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2306 45),Z6384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3310 120),Z7353,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 Z757 80),Z4534,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5488,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6592,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,Z7591,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z87,Z3813,Z7742,Z87⟩,⟨Z1042,Z4832,Z1042,Z1042⟩,⟨Z1951,Z5678,Z1951,Z1951⟩,⟨Z2777,Z6956,Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),Z4044,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨Z2156,(R Z6058 u92 92),Z2156,Z2156⟩,⟨(R u63 Z3012 63),Z7209,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4344,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),(R Z5377 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5525,Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z6648 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3594,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7785,(R u65 Z126 65)⟩,⟨Z1120,(R Z4859 u100 100),Z1120,Z1120⟩,⟨(R u39 Z1980 39),Z5733,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2871 120),(R (R Z6991 u64 64) u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4220,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1355 u92 92),(R Z5270 u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2193,(R Z6190 u92 92),Z2193,Z2193⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7250 u108 108),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4422,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),Z5424,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3451,(R Z7513 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z926,Z4701,Z926,Z926⟩,⟨Z1774,Z5553,Z1774,Z1774⟩,⟨(R u113 Z2613 113),Z6797,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,(R (R Z7652 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R (R Z7680 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z983,(R Z4789 u100 100),Z983,Z983⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6833 u92 92),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u76 Z184 76),Z3984,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1173 u24 24),(R Z5198 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2039 39),Z5841,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),Z7101,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4271,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1407 u92 92),Z5322,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2237 u108 108),(R Z6266 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4486,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5458,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R (R Z7572 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7706 u92 92),(R u1 Z44 1)⟩,⟨(R Z1010 u24 24),Z4815,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5653 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),(R Z6873 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z263,(R Z4011 u100 100),Z263,Z263⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z6004 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2983 124),Z7139,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4319,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1474 29),Z5354,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4548,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5497,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),(R Z6602 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,Z7599,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7753 u64 64) u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z4839 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨Z2785,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z299 u78 78),Z4198,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1329,Z5249,Z1329,Z1329⟩,⟨(R Z2161 u46 46),Z6092,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3023 u60 60),Z7218,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4362,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5385,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,(R Z7500 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z883,Z4614,Z883,Z883⟩,⟨Z1736,(R Z5532 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7799 u108 108),(R u65 Z130 65)⟩,⟨Z1139,(R Z4866 u100 100),Z1139,Z1139⟩,⟨(R u39 Z1987 39),Z5745,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2878 120),(R Z7002 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z340,Z4230,Z340,Z340⟩,⟨(R Z1359 u92 92),Z5278,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,Z6204,Z2203,Z2203⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7259,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4430 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),Z5431,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2471 80),(R Z6498 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3456,Z7527,Z3456,Z3456⟩⟩,⟨⟨Z932,Z4769,Z932,Z932⟩,⟨(R (R Z1813 u100 100) u103 103),Z5567,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R Z6807 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,(R (R Z7656 u24 24) u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R (R Z7662 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z959,(R Z4774 u100 100),Z959,Z959⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z6818 u24 24) u88 88) u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z160,Z3884,(R Z7817 u64 64),Z160⟩,⟨(R Z1145 u88 88),Z4883,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5769 u100 100),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7021 u64 64) u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4246,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨(R Z2211 u47 47),Z6224,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7272 u108 108),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z556,Z4442,Z556,Z556⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6512 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z7538 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R (R Z7690 u92 92) u108 108),(R u65 Z32 65)⟩,⟨Z989,Z4799,Z989,Z989⟩,⟨Z1836,(R Z5612 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6842,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3996,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5209,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2070 120),Z5968,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2953,(R (R Z7110 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z386,Z4288,Z386,Z386⟩,⟨Z1412,Z5338,Z1412,Z1412⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨(R u124 Z3302 124),(R (R Z7335 u24 24) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z724,(R Z4516 u100 100),Z724,Z724⟩,⟨(R u93 Z1593 93),(R Z5467 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6570,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,(R Z7578 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7720 u92 92),(R u65 Z65 65)⟩,⟨Z1031,Z4821,Z1031,Z1031⟩,⟨Z1937,(R Z5663 u100 100),Z1937,Z1937⟩,⟨Z2770,(R (R Z6905 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z276,Z4023,Z276,Z276⟩,⟨Z1304,Z5230,Z1304,Z1304⟩,⟨Z2139,Z6020,Z2139,Z2139⟩,⟨(R u124 Z2988 124),(R Z7153 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u93 Z1486 93),Z5366,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R Z6424 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7377 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4564 u100 100),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3581,(R Z7611 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7775 u64 64),(R u1 Z103 1)⟩,⟨Z1095,Z4847,Z1095,Z1095⟩,⟨Z1971,(R Z5712 u100 100),Z1971,Z1971⟩,⟨(R u63 Z2805 63),(R (R Z6976 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u39 Z307 39),Z4211,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1342,(R Z5258 u100 100),Z1342,Z1342⟩,⟨(R Z2184 u108 108),Z6148,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3035 124),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z525,Z4378,Z525,Z525⟩,⟨(R u29 Z1502 29),Z5403,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3399,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z907,Z4654,Z907,Z907⟩,⟨(R Z1760 u100 100),Z5540,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2590 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,(R (R Z7644 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z20 65)⟩,⟨Z968,Z4779,Z968,Z968⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z6822 u24 24) u88 88) u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z166 u12 12),Z3915,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1160,Z4892,Z1160,Z1160⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5781 u100 100),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7047,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3202,Z7310,Z3202,Z3202⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5445,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z7696 u64 64) u92 92),(R u1 Z37 1)⟩,⟨Z997,Z4804,Z997,Z997⟩,⟨Z1840,Z5620,Z1840,Z1840⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,⟨(R Z1199 u88 88),Z5213,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R (R Z5984 u24 24) u88 88),Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R (R Z7116 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z394 80),Z4294,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1424,Z5343,Z1424,Z1424⟩,⟨(R (R Z2266 u12 12) u60 60),Z6366,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3306,(R Z7344 u92 92),Z3306,Z3306⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4526,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5475,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7582 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,Z7735,(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),(R Z4828 u100 100),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1946 u46 46),(R Z5670 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2774 120),Z6924,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨Z2150,Z6046,Z2150,Z2150⟩,⟨Z2997,Z7179,Z2997,Z2997⟩⟩,⟨⟨(R u14 Z477 14),Z4336,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1490 93),(R Z5373 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R (R Z7489 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4582 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6636 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,(R Z7622 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7781 u64 64) u108 108),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4853,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6980 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4216 u100 100),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1352,Z5263,Z1352,Z1352⟩,⟨(R Z2188 u108 108),Z6184,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7239 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4394,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5419,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6484 u24 24) u88 88),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3427,(R (R Z7510 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z922,Z4673,Z922,Z922⟩,⟨Z1765,(R Z5546 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R (R Z7648 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7673 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z979,Z4786,Z979,Z979⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6829 u92 92),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u76 Z178 76),Z3947,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1169 u24 24),Z5195,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2034 39),Z5805,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4266,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1400,(R Z5317 u100 100),Z1400,Z1400⟩,⟨Z2234,(R Z6252 u92 92),Z2234,Z2234⟩,⟨Z3208,Z7318,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4470,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5454 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6544 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R (R Z7569 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7702 u92 92),(R u1 Z41 1)⟩,⟨Z1004,Z4811,Z1004,Z1004⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5638,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2751,(R Z6862 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u14 Z258 14),Z4007,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1267 29),Z5220,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z5996,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R (R Z7127 u64 64) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5350,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6388,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3317,Z7356,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z758 80),Z4535,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5489,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),Z6596,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3561,Z7595,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3814,(R Z7747 u64 64),Z88⟩,⟨(R u29 Z1044 29),Z4833,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,Z5687,Z1953,Z1953⟩,⟨Z2778,(R (R Z6959 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),Z4190,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨(R Z2157 u46 46),(R Z6074 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3016 63),(R (R Z7215 u24 24) u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4349,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),(R Z5380 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z7494 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4597,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5526,Z1733,Z1733⟩,⟨Z2575,(R (R Z6650 u64 64) u108 108),Z2575,Z2575⟩,⟨Z3595,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R Z7786 u64 64),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),(R Z4861 u100 100),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1981 39),Z5736,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2872 120),(R Z6994 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z329,Z4226,Z329,Z329⟩,⟨(R Z1356 u92 92),(R Z5271 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2197,(R Z6192 u92 92),Z2197,Z2197⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7251,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4425,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5425,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R (R Z7515 u92 92) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z927,Z4702,Z927,Z927⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6799 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3647,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z984,Z4790,Z984,Z984⟩,⟨Z1832,Z5606,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3986,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1186,Z5199,Z1186,Z1186⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7103,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4274 u100 100),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5325,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6268 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7325 u108 108),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4493,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R (R Z7574 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R (R Z7711 u64 64) u92 92),(R u1 Z45 1)⟩,⟨(R Z1011 u24 24),(R Z4816 u100 100),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1920 u103 103),Z5654,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2762 120),(R (R Z6889 u24 24) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4012 u100 100),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1287 93),(R Z5225 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),Z7141,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4322,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1477 29),Z5356,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4555 u100 100),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R Z6604 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3568,Z7602,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R Z7758 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4840,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨Z2787,(R (R Z6972 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨Z1330,Z5251,Z1330,Z1330⟩,⟨Z2170,Z6118,Z2170,Z2170⟩,⟨(R u124 Z3028 124),(R Z7220 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z501 76),Z4364,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),Z5388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z894,Z4615,Z894,Z894⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7801 u108 108),Z139⟩,⟨Z1140,Z4869,Z1140,Z1140⟩,⟨(R u39 Z1989 39),(R Z5754 u100 100),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2880 120),(R Z7009 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z343,Z4231,Z343,Z343⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2204,(R Z6208 u108 108),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7264 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4431 u100 100),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),(R Z6500 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3458,(R Z7530 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z933,Z4770,Z933,Z933⟩,⟨(R (R Z1814 u100 100) u103 103),Z5570,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2626,Z6810,Z2626,Z2626⟩,⟨Z3672,(R (R Z7658 u24 24) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34589 ok34589)
