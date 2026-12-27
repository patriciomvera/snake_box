import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32768 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3178821) (lf 936857586492817464) (lf 548871)) (node (lf 1351843) (lf 138546787287107) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1134993975838146590) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 138004548747372) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205138888510980100) (lf 3441009) (lf 1108013066178445416) (lf 9740205138888510980100)) (node (lf 11611234469) (lf 98961281417232) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 918829987132964910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 91268860657676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149534722342920) (lf 783715955829489692) (lf 149534722342920) (lf 149534722342920)) (node (lf 6936804533563976614036) (lf 105563317338136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 918839882737614912) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 101165002326036) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026205551489900690) (lf 864790095440904244) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 963856087936253980) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 138553498501216) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 135252279214136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3440973) (lf 9003074058645175894072) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1597552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 7084360466799689891884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 108860778528776) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 12885426192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124496039062568972) (lf 11677859886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344877742) (lf 1153051256375050252) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801122323) (lf 1134996726765027356) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 6420178592157042720796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507029) (lf 13087719478) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 10403102742) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 17181491270) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 1153051260133146692) (lf 10000375941)) (node (lf 1908903) (lf 864776894657298448) (lf 1908903) (lf 1908903)) (node (lf 1035937878814244998) (lf 918828887218683948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 936849886690082824) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 138549404860432) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 138546787516432) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1135006070466002996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733705035423890) (lf 107212987826206) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737953558553) (lf 6715398554930970476572) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687688) (lf 112157702864972) (lf 123159866687688) (lf 123159866687688)) (node (lf 9335178535360133824700) (lf 1062963871335940118) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 109956800512067) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 6715425577628246376478) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490649) (lf 2056400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309867) (lf 135255500439656) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1153055658313941062) (lf 9597689991)) (node (lf 11745468587) (lf 810742494416699408) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 138550008840236) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 1044953869933412360) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 918817891968114712) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 783709903683698712) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097864) (lf 109963377180726) (lf 15034097864) (lf 15034097864)) (node (lf 138554908754148) (lf 1062963870799069198) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 100066027552796) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 1135030259721961550) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 101166210285606) (lf 3416479) (lf 3416479))) (node (node (lf 8117414155484147122316) (lf 13690830915) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 105563719991326) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 114362363895876) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 936849888703348774) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1062963873617641528) (lf 1138821)) (node (lf 1351717) (lf 688195) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 140754334679156) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004103) (lf 3506547) (lf 1108016364713328750) (lf 13490004103)) (node (lf 11611185293) (lf 12080021520) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 95663149400110) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 14496661516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 112160387203096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 112163071557696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1112522164304265398) (lf 129752305074196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1253401) (lf 107214463991860) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1008892084881096732) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 114359612276744) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 14497120324) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1153030369411907652) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 702645106632753168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 810742498443296812) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 129751499767816) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582155) (lf 3383707) (lf 24740152582155) (lf 24740152582155)) (node (lf 12819226791) (lf 112157702848528) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 100067638165556) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 936831195394785294) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 711654508266242076) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 123158187999296) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347548) (lf 14496743446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 963875884313002048) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 774706004842872862) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 11141341222) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 15973613678) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1062963874557165638) (lf 13221666949)) (node (lf 12416491657) (lf 10469212176) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 972885280778911752) (lf 7584161893) (lf 7584161893))) (node (node (lf 774704907278172292) (lf 1597456) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7717937171) (lf 6420169582758764707864) (lf 7717937171) (lf 7717937171)) (node (lf 8707854109071898083468) (lf 1135006070466052148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679253) (lf 9076545759876487626766) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1135019264605585484) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 1071975468637208598) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8264952079822667284510) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 15570526312) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 134154915807348) (lf 11208351879)) (node (lf 15772016811) (lf 94563637493776) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 819750794927980590) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 140751984984072) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 83568521404440) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 95667712540696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 100063074959414) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 140751448162318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834823) (lf 11543273516) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 7896071240443822080028) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 16912449614) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))) (node (node (lf 10551960965571011592206) (lf 117653516173379) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 918821191039942686) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 114362498113606) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 118761215803430) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 140751448506424) (lf 1138823)) (node (lf 12148121765) (lf 14362001475) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 138549069316126) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490135177) (lf 3424633) (lf 140753998905462) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 1008906378532012048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1135002771931119662) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 85767142006812) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 10201186328) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 105560633098304) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 1044949472692207636) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 963856089681149980) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 16845471756) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 1098992671441977412) (lf 4630618117)) (node (lf 15503515783) (lf 810731499300257808) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 8264961094718503436332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 17180983304) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 112161125400592) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452239) (lf 138546787237904) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 105565196386356) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723697256) (lf 90169483231246) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 99516071190675) (lf 810737553727979550) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 9297870667660967264284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 109958679609416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 134150485868566) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 828746454143238280) (lf 105564055928896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 7084333437505344225310) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 16845832248) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 15571026024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 140751448621126) (lf 1543577607)) (node (lf 15637880969) (lf 864777994168942608) (lf 15637880969) (lf 15637880969)) (node (lf 1477237857281687620) (lf 11543363628) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638241481) (lf 972886380290555912) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 711652308504789016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 85772107743256) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339946054) (lf 123157382692916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566549) (lf 9076626824669780443150) (lf 8389566549) (lf 8389566549))) (node (node (lf 47830836387863) (lf 819749701120606252) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 7084360458003596869660) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 9298167931624653324364) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 101166076067876) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038606860) (lf 112163272900684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 819741998834958366) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 15973179502) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457327) (lf 17181818990) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 140753059315816) (lf 13356032135)) (node (lf 59926403964965) (lf 11543085072) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 9297978763947629002798) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722662957) (lf 1153051256106614792) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 95667109314694) (lf 1134996726496591896) (lf 95667109314694) (lf 95667109314694)) (node (lf 99517816152213) (lf 98966247473176) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 12214501430) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 1098997065864609806) (lf 7986896951) (lf 7986896951))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 105563585773596) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 138546787516500) (lf 2056403) (lf 2056403)) (node (lf 3260681) (lf 107764488110136) (lf 3260681) (lf 3260681))) (node (node (lf 855771350710796430) (lf 639011) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 86867056377886) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 127557308735592) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1107999868683468838) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1098997068683182136) (lf 1204363)) (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 783720898799976492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1153003977105915912) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3219847) (lf 1153056760107286632) (lf 11476770955)) (node (lf 61026049777679) (lf 105558753935376) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 11677630510) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856897071) (lf 118761215590412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029715) (lf 107212853379100) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424633258007) (lf 123155503644696) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 1008911876090396736) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715971502136) (lf 1071975468502990868) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1261038683667218440) (lf 100066497560630) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150015983770) (lf 10469900316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 114359612325902) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 127556637229126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 1062968272469459012) (lf 9463472261)) (node (lf 1368229) (lf 10200743952) (lf 1368229) (lf 1368229)) (node (lf 118210990497927) (lf 7896071249239915102252) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 936839991085285384) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 5637693456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581231) (lf 688144) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 9298077846437966217268) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662547) (lf 14496677902) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 918823944785068062) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 9298167929425630068808) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131228) (lf 9076626829067826954262) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 972878684850667656) (lf 12885450816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818524) (lf 13288824902) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211559) (lf 16510550134) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 140751985492038) (lf 2617368583)) (node (lf 3020251147) (lf 1008893184392282128) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 1008900882047959084) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 1071971069651173384) (lf 16040960235) (lf 16040960235))) (node (node (lf 25839664226315) (lf 819744752580083736) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339638579237) (lf 6420241640352802766872) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879339913230) (lf 864791189248278582) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329300565) (lf 936857583674245134) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 47832446984199) (lf 94568939372588) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416639129) (lf 8264952078723155656732) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 7516880974) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 129753378816036) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 112163273179212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 7527136360068471586846) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 16509788278) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 1153029267752779812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 140753998839926) (lf 13745036271621)) (node (lf 11068532865973856059428) (lf 1135002771930857488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 8265006131814288850990) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 81373255860236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 10201096216) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 100065759117336) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 123157516910646) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 9003083042754686468110) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 11678277678) (lf 118209782210711) (lf 118209782210711)) (node (lf 352283) (lf 7896125283639350624284) (lf 352283) (lf 352283)) (node (lf 1810525) (lf 14362214486) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 127555697705016) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140077751713934) (lf 123158389325908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1134993975838097438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 17181573275) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473729) (lf 140751985229862) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548883) (lf 3195205) (lf 1153030368606601272) (lf 548883)) (node (lf 1368227) (lf 138551552344148) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 10603888670) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 138005085618292) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143286557491204) (lf 3457393) (lf 140753059381352) (lf 9740205143286557491204)) (node (lf 11611234445) (lf 98961684070416) (lf 11611234445) (lf 11611234445)) (node (lf 8560262138234951729288) (lf 8265060175009817395246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 101164465455116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 149534722326536) (lf 810737553593761820) (lf 149534722326536) (lf 149534722326536)) (node (lf 9002857885867424759972) (lf 109961363914776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 7896125303430559924288) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928128694) (lf 13959856148) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7896026202252887867526) (lf 918833290969448500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 85769423798300) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 16912449648) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 17181376568) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 1153055657374416952) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 16912769148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026930679425286276) (lf 7527082324569524437036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 13959757832) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 1008916274136809488) (lf 11745452199) (lf 11745452199)) (node (lf 12249124504285601153036) (lf 138550143057966) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 82472901722126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 1134992876326379548) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 6641539521041959993372) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 117660629778496) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 101165136543766) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 900825489529700416) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389140541) (lf 7527046288075924013086) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 1107967979960582166) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 1769680) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 1153055658179723332) (lf 11074117765)) (node (lf 1515685) (lf 85767141687312) (lf 1515685) (lf 1515685)) (node (lf 8486466154191170060422) (lf 918828887621337132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 972878683709046792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 286736) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 917520) (lf 3557187603) (lf 3557187603)) (node (lf 8707800064226900869260) (lf 12080234548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 1134993975837745182) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 7084333436405832597532) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 13690847308) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224555201) (lf 1071971070590697494) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302683) (lf 109962102440008) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 7084360459103108497438) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490641) (lf 1769627) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 17181769832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 127557846040680) (lf 10134560903)) (node (lf 11611234443) (lf 819749693805658128) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 8264952088618760306734) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1062968268442927112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863553039) (lf 83568118751256) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 8264925054926368129048) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 1071971070053826574) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 1135001672419401772) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 15033172046) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 900806792530427934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 118760410406980) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 936856485773213734) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1071971072872398904) (lf 1204357)) (node (lf 55528894341157) (lf 1597524) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 123155906297886) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 76974940848136) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3162487) (lf 140753462034542) (lf 10268778629)) (node (lf 12684992653) (lf 864791188308672528) (lf 12684992653) (lf 12684992653)) (node (lf 5302231115) (lf 963865983540903982) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 127552744914956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 918823944650850332) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 83568521494552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 105558754050112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913385) (lf 134150351650836) (lf 7986913385) (lf 7986913385))) (node (node (lf 13745439023113) (lf 1008913530995081268) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 85769423847452) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1130533257969762312) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 127556503011396) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 118761216049220) (lf 4630585349)) (node (lf 12282355879) (lf 711652306021711888) (lf 12282355879) (lf 12282355879)) (node (lf 56630687948871) (lf 9297969755648862617644) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 130851011411976) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 13086916643) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745419407) (lf 1135019264605519888) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 864790090139303988) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 9002686725987477143566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 711654508668895260) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 12885819456) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 127553416003606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280490633) (lf 1008911876090232867) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 9297933719155262193694) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 11141079078) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 16376266868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 1071971073811923014) (lf 13221798021)) (node (lf 1515657) (lf 774706000279355408) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 94563637772332) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 8707745983091911983112) (lf 7584161865) (lf 7584161865))) (node (node (lf 918820095354028164) (lf 734172511369134104) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 12282405043) (lf 12282405043)) (node (lf 61029271330887) (lf 12080283700) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852679221) (lf 1153012773601722382) (lf 7852679221) (lf 7852679221))) (node (node (lf 17044108140563) (lf 10603749406) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639449) (lf 783712104586002460) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 13690896460) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 140751985098774) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478020865789331144716) (lf 13422362691) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 810734801861902366) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 16846225512) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506477) (lf 17181802604) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 135254427435126) (lf 13355835527)) (node (lf 15771984011) (lf 1008900880973791248) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013061) (lf 819750795330633774) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722712109) (lf 8707908112678497615880) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 96217938911367) (lf 1008913529116033048) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 6715425574329711493144) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 1135007169977630774) (lf 16309215443) (lf 16309215443)) (node (lf 138554908639412) (lf 1044953870336065550) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118207768879239) (lf 13087637548) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 8265006121918684200988) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 14362001492) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 134151559610406) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777399830) (lf 117660831105102) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 918821192918990878) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 118760544624710) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1062963872409681958) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1044953873154637880) (lf 1204359)) (node (lf 11611185285) (lf 14362894422) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128261) (lf 6715398563727063498796) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 936831194992132104) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 3449251) (lf 1153051262549065832) (lf 900803497552822404)) (node (lf 1433647) (lf 1135007169977434128) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 11677581358) (lf 15772246155) (lf 15772246155)) (node (lf 62129856929871) (lf 135249326424076) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 107212853329948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 1008889885857841176) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 1135012667535769664) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105818216) (lf 1062963871201722388) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10330428896601853558792) (lf 12080144436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056371) (lf 117658213859356) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 114359612309516) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 17181474884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 1107999870696734788) (lf 2483200005)) (node (lf 100617059360903) (lf 819738698689216528) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 100067101294636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 972867688592605192) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 5235040272) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 638992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 109963242962996) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 101164599672846) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 819744752982736926) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 86871887822876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 13422411848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 135249997512726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972861642219094152) (lf 105560633008192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 783713201815928862) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 13154607172) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309861) (lf 15839461484) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 1044953874094161990) (lf 2617319431)) (node (lf 1044936279761125512) (lf 918821190502694928) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1477220814650114056) (lf 1135001672419541036) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108541542600) (lf 1153030365385375752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828892453707908) (lf 774708756306296856) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 6641539518842936737816) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423038629232654) (lf 1135006070466281524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 864785697394393132) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 7527082315773431414812) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 123158993305676) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 112161125466188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 8264961087021922041886) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 16846274670) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506479) (lf 135256305746036) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 1099008065410072684) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 819750793317302288) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1153052355618258952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988618) (lf 1134990677303123992) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573461) (lf 7084369463003828371480) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 117659958689846) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 1108004265119367182) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 918829992434565166) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 109961632350236) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 917588) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 108863999754296) (lf 3293449) (lf 3293449))) (node (node (lf 999886538786652302) (lf 1335374) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559225) (lf 963857187447881758) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 130855843250203) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 140751448358950) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3490121) (lf 1108004267937939512) (lf 1335435)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 783720900679024684) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3375485) (lf 1153052362329145452) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1008911876090232848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 117659421818926) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 1062968268711362572) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46730922074131) (lf 1008895937198424092) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307581975) (lf 10201464856) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 105560633147456) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 1098997066267262996) (lf 1024123) (lf 1024123))) (node (node (lf 1261038683667202056) (lf 1135007172595253302) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1071934784895041550) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 129755660517446) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 1071975471724216388) (lf 10000343173)) (node (lf 11208532105) (lf 711654505045000208) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044231) (lf 8265006130714777223212) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 972868788104249352) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 13086916624) (lf 95118293049483) (lf 95118293049483)) (node (lf 1581229) (lf 14362001424) (lf 1581229) (lf 1581229)) (node (lf 121509793800333) (lf 112162266251316) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 127552879132686) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 89620801503262) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 774704905331245084) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 123158724870216) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345131196) (lf 936856484699471894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878684850651272) (lf 13087801408) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 783713204097630238) (lf 12685058205) (lf 12685058205)) (node (lf 23623114846) (lf 13288562758) (lf 23623114846) (lf 23623114846)) (node (lf 3260711) (lf 2097368) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1153049061244076102) (lf 2617434119)) (node (lf 7181017131) (lf 1134993975837704208) (lf 7181017131) (lf 7181017131)) (node (lf 119310502125765) (lf 9298167914032467279916) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 1098992667415445512) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 864780748853870616) (lf 17043571204103) (lf 17043571204103)) (node (lf 29140480991253) (lf 774702704026288152) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 864791189650931766) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 8781541969884674048014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546404981246148614) (lf 94568939421740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 1007699) (lf 688206) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 134151425392676) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 1135019264605519939) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 864777995511398430) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 2097179) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1153030367264423972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 1062977069904658536) (lf 40133315338245)) (node (lf 11068532857727317475340) (lf 11677319184) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 9298023799943902789678) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016824868412175078228012) (lf 82472767504396) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1224988445433233416) (lf 13087473688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 864774696573861912) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 12214730806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805995245751) (lf 1153052356020912142) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145159) (lf 11677491246) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007659) (lf 9298077833243826683932) (lf 1007659) (lf 1007659)) (node (lf 6510321749) (lf 138552827412566) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 129754720993336) (lf 3408145) (lf 3408145))) (node (node (lf 303139) (lf 7516880963) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 10603839518) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 17181925584) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 8707908129171172032550) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 118761215950904) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 688163) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 17181638811) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778631) (lf 3482023) (lf 1071986468182671468) (lf 10268778631)) (node (lf 15906218155) (lf 1008905279020367888) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 9298077843139431333934) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127393965) (lf 108861046964236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 918817892505059352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 8265060184905422045248) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 14496727060) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900678) (lf 98966985932852) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 1134992876326469660) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 10402988040) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3490125) (lf 1153056756886061112) (lf 872488965)) (node (lf 10847144907794593103878) (lf 16912449603) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878448541828) (lf 810742496161595436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 14496628744) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 13422362640) (lf 11745452175) (lf 11745452175)) (node (lf 12249124504285601103884) (lf 7084369478396991160372) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040935598) (lf 6124994650483552600078) (lf 16040935598) (lf 16040935598))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 7084261378811794538524) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1008911877164236864) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 108861718052886) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507017) (lf 918839888039215168) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 774706002561171486) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 11007123492) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 15570960488) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 1153056757691367492) (lf 13221601413)) (node (lf 1351817) (lf 85767544340496) (lf 1351817) (lf 1351817)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1153022668803866632) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 1335312) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 16912449552) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132620) (lf 1008905279020630068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 810733704834072708) (lf 1134993975838007326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 783712102706954268) (lf 3825655833) (lf 3825655833)) (node (lf 119311374549144) (lf 963882476215369804) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249042656) (lf 140751448227862) (lf 17249042656) (lf 17249042656))) (node (node (lf 1269907) (lf 1135017068199903304) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 810734799580200990) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1769595) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 130857722298476) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 129756869296236) (lf 13355786375)) (node (lf 15772000427) (lf 864785690750451728) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 98967723868206) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1071975467697684488) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 107212584894488) (lf 43433863667727) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 783709905562746904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 112162400469046) (lf 5839167571) (lf 5839167571)) (node (lf 138554908754100) (lf 1098992667818098702) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 100615985504407) (lf 11543085091) (lf 100615985504407) (lf 100615985504407)) (node (lf 516157) (lf 864776895597117468) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 138546787516494) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 13960003622) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 5637783619) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047702584) (lf 900806794409476126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 138003206406212) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 972885282792177702) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1098992670636671032) (lf 1335429)) (node (lf 10773348923200854310916) (lf 14362001443) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 1134993975838375966) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3252619) (lf 1108019663248212084) (lf 110511187370117)) (node (lf 15906349229) (lf 100060793061392) (lf 15906349229) (lf 15906349229)) (node (lf 7181295691) (lf 1008901980485697582) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413930401964) (lf 129751768203276) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 963853888912998424) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 963875879145553984) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 17181081620) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301653) (lf 1135006073083625524) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 1134992876326518812) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 698136016963354636) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 129755526299716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1062963874422947908) (lf 1409392645)) (node (lf 12282290311) (lf 774702701744422928) (lf 12282290311) (lf 12282290311)) (node (lf 47834057990151) (lf 98967589650476) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 134149546344456) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 107212584452112) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819226767) (lf 13690830864) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 8265006135112823734324) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713644) (lf 9076473702282449567758) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 83418980840614172431630340) (lf 774708756708950046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8264852999531353325596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 138551351017536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 129752439291926) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007061) (lf 1008911876090257472) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107757) (lf 94568603549726) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 12348489755) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 16510484598) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1098992671576195142) (lf 1105927)) (node (lf 1908921) (lf 783713199668314128) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 94565516820524) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1153029265873731592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 702645109250031640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 702645109988229144) (lf 12148170899) (lf 12148170899)) (node (lf 52232104501263) (lf 117659824472116) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329415253) (lf 936849887092736014) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47830433718291) (lf 13087522846) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543129) (lf 9297942725255005323292) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 117661435084876) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 8707908120375079010326) (lf 17248813248) (lf 17248813248))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309039) (lf 9297969747952281223198) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 15838961772) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522861) (lf 134156391448686) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208417415) (lf 3424615) (lf 17181638864) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 94565516541968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 8264961095818015064110) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930661) (lf 1153049057083326472) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206178758790) (lf 89620399128600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 7084360455804573614104) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 12214452278) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1062968268845580302) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 810743601377476654) (lf 118209782161559) (lf 118209782161559)) (node (lf 1007677) (lf 864776897878818844) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 1135030259721961556) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 13087146062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223011896) (lf 9298077834343338311710) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 138003206422598) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1071971071664439334) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1062968271664152632) (lf 1335431)) (node (lf 12148056197) (lf 15033172003) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 972859992011096072) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3539321) (lf 1153052362060709992) (lf 1006739467)) (node (lf 25841409253391) (lf 12214255632) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 1008901980485746734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856929839) (lf 17181016076) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 89620667334684) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 10201235480) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653084887) (lf 12885540928) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716105818168) (lf 140751448211476) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1261021641035644936) (lf 13087703092) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1400987) (lf 123155772080156) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 10403037198) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 13960265798) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 140751448604740) (lf 4630683653)) (node (lf 127005875364007) (lf 83568118398992) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 864785691690139692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 13086867472) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433773) (lf 123151745450000) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 8265060178308352278580) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395719213236274) (lf 108861181181966) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86321931657349) (lf 864780749256523806) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 6420241642551826022428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 13422461000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 17181098006) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972878684850667668) (lf 1135012670153392192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 783713202218582046) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818524) (lf 13154345028) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326245) (lf 15973679214) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1062968272603676742) (lf 4764803079)) (node (lf 1400875) (lf 86866653331472) (lf 1400875) (lf 1400875)) (node (lf 1477237857281687560) (lf 11543412780) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1925227) (lf 118761215557640) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 711652309242986520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920480632667160590) (lf 12080513076) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852564533) (lf 972885281181564942) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650327047) (lf 900814488306475052) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526455) (lf 810733700068573212) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 13691125836) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 13959987236) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 112155823800387) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 9297978755151535980574) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564909264) (lf 16375832692) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522863) (lf 17181868148) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1108016364176457838) (lf 1122313)) (node (lf 59926403915789) (lf 95663149137936) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 7527136368864564609070) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930605) (lf 1153055654153191432) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988614) (lf 10200834072) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 819738700300075032) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 1008906379606097974) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 140751985033230) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 107214061289518) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007679) (lf 918820091125661724) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 16912449620) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 13960151096) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459926) (lf 639043) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559293) (lf 1008893184392675358) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 130855843356782) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 1044953871946678310) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 140751985377336) (lf 1597579)) (node (lf 30239724199943) (lf 1335408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878649893058) (lf 9297942734051098345516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 101164197019656) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3391869) (lf 1153056760509939822) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 105560632983568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124504285601153092) (lf 123156980039726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503516619794991923246) (lf 140751985016844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004465171) (lf 89620667564060) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 138548666662936) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1135012667535818816) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007731) (lf 140751985082388) (lf 1007731) (lf 1007731))) (node (node (lf 84122774184073) (lf 12215148598) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 6420241643651337650206) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 10403086356) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 140751985475652) (lf 11074084997)) (node (lf 1515687) (lf 774704900767711248) (lf 1515687) (lf 1515687)) (node (lf 1035945575462789314) (lf 105564659515436) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 123158389325840) (lf 112710479093899) (lf 112710479093899)) (node (lf 12886327468) (lf 1135030259721961488) (lf 12886327468) (lf 12886327468)) (node (lf 130305886822541) (lf 98961684283444) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 107212987547678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 9297933718055750565916) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 13422690376) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513900345000124) (lf 8560172038198548529174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 237595) (lf 918844280247222339) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 23623114844) (lf 16845946950) (lf 23623114844) (lf 23623114844)) (node (lf 3309863) (lf 129757942218856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 1153051260267364422) (lf 4764917767)) (node (lf 7181033515) (lf 10603446288) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 123156845821996) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1107999866670202888) (lf 15906726059) (lf 15906726059))) (node (node (lf 25839664226311) (lf 900803493190197272) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339638464533) (lf 94568200896536) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027423944) (lf 8265006136212335362102) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576181) (lf 1153030365788028942) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301523) (lf 94563637682220) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 98966515908636) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 117655261069390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326211) (lf 135250937036836) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 13690830883) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 140751985213476) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1071984269159415912) (lf 40133852274697)) (node (lf 11068532865973856059404) (lf 864790088797028368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 105564793733166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639757) (lf 8707538819708075819020) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1224988445433233416) (lf 734173611149213724) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 864774696976515096) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 138550679928886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805189939383) (lf 1153055654555844622) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715326495144419672198) (lf 13087653934) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1135030259722092640) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 130854232637496) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 13087146068) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1008893184392724510) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 127557845606504) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 936856486981173304) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1044949475108126776) (lf 1106053)) (node (lf 1466531) (lf 1335380) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1008893185466564638) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3391859) (lf 1099008065946943596) (lf 110511187370119)) (node (lf 12684992677) (lf 1135006070465789968) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 112161863598126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135037413930598604) (lf 13959790604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8265060162915189489688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 9298077853035035983936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805122822326) (lf 127553281785876) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026205551422750854) (lf 98961684193332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 10469621788) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 9127813128) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 13960249412) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 972886384317087812) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 16913031292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 810742496564248620) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 127552476479496) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452267) (lf 112155823800336) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 8264961099116549947444) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 6789077437138304417806) (lf 16040902830) (lf 16040902830))) (node (node (lf 46732801155093) (lf 10940022812) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 9298167925027583557696) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 13959872534) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007063) (lf 105564055650368) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 774706002963824670) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 16845668388) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 15839395948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 118761216065606) (lf 11074183301)) (node (lf 1908901) (lf 1134992876326060048) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 936856483759947784) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552966797) (lf 548880) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 5829873772398985314328) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 98963563380788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566579) (lf 6789149494732342476814) (lf 8389566579) (lf 8389566579))) (node (node (lf 810733705035423876) (lf 10603487262) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953542169) (lf 7895990175650529263644) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866572952) (lf 1008918473160163404) (lf 123159866572952) (lf 123159866572952)) (node (lf 17249042624) (lf 1062968269382451222) (lf 17249042624) (lf 17249042624))) (node (node (lf 1269899) (lf 1135017065582231619) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 810734799982854174) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 2056408) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440941) (lf 134156257230956) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 130856380924014) (lf 10134610055)) (node (lf 11745452171) (lf 918828887084204048) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7527091332868290822190) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 1098997065461956616) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81605370723237347941498886) (lf 89620398899224) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 9297942723055982067736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 1008906378532208694) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615604) (lf 1107999867072856078) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171548823) (lf 11544059948) (lf 118208171548823) (lf 118208171548823)) (node (lf 499763) (lf 864776895999770652) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 917582) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 14496874534) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850382935736334) (lf 13086916686) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 109961766567966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 936857585284857894) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1107999869891428408) (lf 1597573)) (node (lf 10773348927598900822020) (lf 14362632278) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 10604118046) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 972855593964519432) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 3342711) (lf 140753864687732) (lf 13490004101)) (node (lf 15906218125) (lf 100061195714576) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 95665028448302) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 130851279847436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 89620667285532) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1134990677303214104) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415315) (lf 1008911876090347584) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815033) (lf 9002839851673342902292) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 1135014320561684532) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 10469670940) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 10403020812) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 134153572876356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 1071971073677705284) (lf 2483134469)) (node (lf 15503646887) (lf 783709901133381648) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 819749695819005996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 135249057988616) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 24740152582149) (lf 107213926793232) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040583343) (lf 5637783568) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 9298023803242437673012) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713640) (lf 1153003977508569102) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 86321931657363) (lf 783715955963707422) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 711654510547943452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 112163608428616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 130851950936086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119309428007049) (lf 1008913531800387648) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 6715398556030482104350) (lf 8389107741) (lf 8389107741)) (node (lf 123160269340830) (lf 12349038648) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195173) (lf 2097360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1107999870830952518) (lf 1006706695)) (node (lf 1908873) (lf 810734797835190288) (lf 1908873) (lf 1908873)) (node (lf 57729259970569) (lf 1135001672419491884) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 936857583271591944) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707914) (lf 878287699444989976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 8264843990133075312664) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 9298167918430513791028) (lf 61028197523471) (lf 61028197523471)) (node (lf 64329148440629) (lf 972878684111699982) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 30238650343447) (lf 810742501865848876) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 95667980976156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 1008918474234003532) (lf 1007709) (lf 1007709)) (node (lf 141304157438144) (lf 1153052356557783062) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478164998020038606868) (lf 112155421147203) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 16846258284) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 135255903092846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1062977069367787624) (lf 13355901063)) (node (lf 1417261) (lf 1135001672419213328) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 819750797209681966) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722662989) (lf 9003074032256896827400) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86871016292486) (lf 83570400452632) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025331) (lf 8264952076524132401176) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089988771729391762) (lf 1135007169977679926) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 1071975468100337678) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 9298023790048298139676) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 15033172052) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 17181229094) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 138546787237955) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 112160789856286) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 14497218715) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 1098992669428711462) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1071975470918910008) (lf 1597575)) (node (lf 99517413499013) (lf 15033720928) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 783720898397323308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8707538817509052563464) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3187075) (lf 1153055660595642472) (lf 9597722763)) (node (lf 61026049810471) (lf 105558351282192) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1135002771931168814) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 8707691942095406694412) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 15944596496403) (lf 85767544659996) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 117657945423896) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 963875879145603136) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105719864) (lf 1062968269248233492) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1261038683667218452) (lf 100066497511478) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056363) (lf 1134992876326748188) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 16845488142) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 14497136710) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 1044953873959944260) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 83568521052176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 864785692092792876) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888517) (lf 10939432976) (lf 24740957888517) (lf 24740957888517)) (node (lf 12953444525) (lf 138546787287056) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323533) (lf 918833287546896436) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 13959806990) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 900806791725080606) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 774704903452196892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 117661166649416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 936849887629606934) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7969822186296669536392) (lf 12886237248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980123837) (lf 7895990176750040891422) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818524) (lf 16845930564) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162407) (lf 16376332404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1071975471858434118) (lf 1543626759)) (node (lf 3154485291) (lf 86867055984656) (lf 3154485291) (lf 3154485291)) (node (lf 1477237857281671176) (lf 117659287601196) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976939) (lf 1062963870396416008) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204107) (lf 810737553325326360) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 12322920488879339945998) (lf 138550545711156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852433461) (lf 1153029266276384782) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 810733700471226396) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 138552156323916) (lf 1007711) (lf 1007711)) (node (lf 3219847) (lf 14496858148) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 112163272949836) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214430691536) (lf 16846323828) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 17181884534) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13745036271623) (lf 3162479) (lf 140753864622196) (lf 13745036271623)) (node (lf 11068316684945203691532) (lf 1008901980485435408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 864786791604420654) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722466349) (lf 78074720927756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 10939990040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 8264961083723387158552) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 9298167919530025418806) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 65427854778423) (lf 1153051256509267982) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118208171532423) (lf 11677319203) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 918820091528314908) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 123159664394326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 14497022008) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459918) (lf 1597518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559289) (lf 86868935426078) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 138005085552756) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 1062968270456193062) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1153049060304551992) (lf 1335443)) (node (lf 56628540203047) (lf 917571) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 95669054717996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3416479) (lf 1153056760912593012) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1135012667535654928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249052438445024641036) (lf 1135002771931398190) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040935654) (lf 8707908114877520871436) (lf 16040935654) (lf 16040935654))) (node (node (lf 46731190509587) (lf 85769423708188) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 6346391615862070296604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 12885590080) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007723) (lf 8707908119275567382548) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462613) (lf 12214362166) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 7084324430306089467934) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 140747891441684) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 135253218738246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 1153049061109858372) (lf 13221568645)) (node (lf 1368201) (lf 810733698323546128) (lf 1368201) (lf 1368201)) (node (lf 963880284776317062) (lf 109962706092076) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 13087146000) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 15033171984) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1008905279020580916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 702645114753925252) (lf 89620801552414) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655861) (lf 94568469331996) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 138551887888456) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513899808129212) (lf 936857584211116054) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253979) (lf 109956397858883) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 1704091) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 134155988795496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1153052359779008582) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 783720896249823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013063) (lf 11543642156) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943819) (lf 140751448113160) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 918823944382414872) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 783709903281045528) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097868) (lf 105565330604086) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461493) (lf 118761215606798) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615582834835) (lf 107213927350316) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 8264961085922410414108) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 14362001486) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 17181212708) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 13691543628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 9298023791147809767454) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 2097403) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 1099005866923688040) (lf 9739988966106397196292)) (node (lf 11068532865973856010252) (lf 918833285130780688) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7969930299079227113608) (lf 109962840309806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127639725) (lf 90169349013516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 149534722342924) (lf 774708756574732316) (lf 149534722342924) (lf 149534722342924)) (node (lf 134702322458773) (lf 8265006119719660945432) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 109964048269376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259798) (lf 1153056754067488782) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7895918115861830975622) (lf 819754099167117364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 85767544750108) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 15033303136) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 134152767569976) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 138549404860500) (lf 352291) (lf 352291)) (node (lf 581699) (lf 86868935475230) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 138004280311912) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p32768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a8d9c09701dd46c61028263004546be1898226a35b0a4c35151ab802a17e2218c3ff086142368468711203546a61ff805f0865469e1658398a0271c3480951a5809204fa8d1c7b70ed94686088851109dd467e1c28576a33b467454386d11505467636986d7156d466e04087af8f5e466644c876ea32f225c3b6519580260064077519389ea46464508837912620da861c71b2185463e2028471007e108a8c6c46f0ca5462e1e483e49123228438a87638ec622428c4c57f0e5110561fe84149017225c405518783f60832395c71b0e55461603180928e531c6c39451838c62194a8c0c7230d7215da8bfc109027d45f60fa83dd0d4945ee245857d093d034e0b385ad03f1033e067800901a543661ed90d8a2f306fc1e7814f03d545de0df83d101ca07b28b5c3c922d545d61d686790e5d456e2dc83e9094b217c43087fa83eb070c0fa44a189421534252512d8b1219cc8614f658b4a06fc0a881e91ec7142c792d1310f491cfe2ca873e828f1c8439e873f0d6e18542fc41418282002c0a34f218092107a3abc76f0eab00143ab87548cbf197c24a4ea3813612ac066444580de11123c8c8930f211116203852b0c7a111221fc611083903d6028805300aa013c02680f51d6a3c947b182ab04823e6421f863f1f3e1c3c11e8f72887f09047cc8203047a08dc7b9832b0e1e3e7a07ac05100a6013c0268407087e36847518f210556190407a8445225a16b41ed81f4887f014c027804d087e3adc7b282ab048244b411e8fa506563dd43878fac887f014c027804d087e19048ad917722ea3ae28bbc64122b60aac75c515b880e456a8bad12d0c82101c07a8179088945ce28c8442a2e30b4c1cc516f85960cba8b6c049028545ae1d183e8a2d34014831870f20d5459e0848182887f01347b38407087d459620282010096008a8b1c4b309b9458630f804b0841201e42a8806a2bf22643d7443f8a36117c21f515d8c6a455a8adc51b08be110a3dac10b07311d7e3af87b48147071c05142a985520a8c1cc5159880e10fa8abc4070881453e203914ea28b1aec37447698f5616e43b488628f4345143d0515589a6454e3b287a6a2a3196434f514f8c8211028a6c203046d452e087817ca29304240be514789b6173a859c593216545164548856a287101c2225141a26616e289fc4070c821112897c1c1225d44b61018641046d20a62c784db098120160e0912c8f0b22a4414412d825a201443d878490e722344394b7b8b22164c5bd513d8d6e1b823eec7690fb944ee2c883bd22731c8439f51379132200a89ac857107b22a441e482d8f2e21623b2c76510591f1644f87c4a26742fc42c484590c22112898c76310811f9642288610fc9448e0e09122a25f165c896c3b503bd44ae2ca84c6a16b165c85a51298fb6224c3cc512782ce06e2891c599224544960e181c701dd1a9e26d85cb0d4e1a9469e8c7f1a661a6c7da51238786077a890c6d307521cb288fc6330ca544762ee8700a2373ec43888f76a23332cc3698d3e8dcb178437251178bd217bc34f51118bba177c34f510f8f3a2292353c2b90d4d220e3b28882a1d70eac8755103a17e43961d391028d4f1d1c35384db0b96170c2c7911119fe43940e08b72a1cb1c8487b8b73216a0f0c0ef81dd222a444c05284ab017a15dc0868023154a439406a806700c203fc3bf87650ff20fac19c834d03722c0a872c1f71a66443c61f90e517cd0cde19b838f0565445606181dea22708141038398a223136c67f85c309b61a9c15a8c3f1a660e84552910f215a161c69a510f81aa03848638be6a21b1c347bb510b892215da884c72107821a143a050db8e36436a883c70b1f61441603380eea2071c6c2c686d30e5944063b2877f01fd43fe3fa8797913e1e5a87ec76b07c91e063fd80ff0ecf1d9c3c050fb81d607da87cc7f50fb3227c3ec50f78812102c2bb50f585820ba2879c4e509f143c6272850aa1df031410b8290a183430435850e5873e4392876c67504f943ae2c686750e5d43a6165889ca1cf0384872c5a72179227613083b9073121f60de858d039d1dae85f87f48ec31c6c1d686750d5a21f443f876b0ec220a444e872f0a9242da871c3bb026e0772870c1df03b60eec0a150df85820c8286ec3590371436e2c6872ca1b3070c0b281f4a1af183c32950d58c36108a869c7ad0f6f225c3db46a789b61a9c55250cd81ca4352353c38906fe434c1f086a707b60f743a38d3d0d4a34cc1f08c7f19c2038c34d834307d63df415e87f904861a143b282910efe029407f46a78b1e2f9c69980e10b4e42f41cf83a121991a9635285e70d4d435634d8ebea1a70fc467f48659d7e03ce079801101e91ff63b487fc8fab1da43ea47538ea621942ed50d187ba0af2867c16903711f4644287d0a19b2dcc85a8c3ea1970a7c43e87cf91521f3a864c1090045431e0e181f6a18b085412950c38d5a1cbc860c87f217f227c44e50bd837e0f2c1f481ed21771fcc85cc8a90f411ea643087a8a16f153426b50b58382031c859c3bf03bd42c61e490af874206f41f480b10ff607443cec7670f3942b60de80b103a242ae07f90a98f2e227c3bd43ed8b3e16e20eec1c103b90fae1f6836507d5429e0de85810742073a852c1bf0b420f2c0f550a38d361aba2dec48f097d16ee2de85490b7542861a083c707d5) (ReplayFast.packedGroup 6 0x31a2929c633240d492e3088422a4672a041a48a96a43f0b4408947778b2e076a002c777000948062b485cea3c716ac0f9518d80ca4562856c065215945d624880a2866f0f6419b512d8eb61ef2890c7f307cd446e04d84af0cbd445685c81eaa1f7203c90244218c2e1082876d111230543ae2d590c6a1c3164c0ed44438c82110a856c6350885404e87b923291531c6c896489f8382438244bc3ab21591aa631c86a89127189c9004889875a478a443c3ad21d9221688d8fb690db1014925486b80be487a434c70b2025218638d917490bf18448c641cf837a073a0f3c1bf03cd07b60df81ec90ab165c88a47318e361cc2107c1fb041d07460de81d083a706f40e941cb837a072a0e6c1bd039910661fe841883df06fc0f741eb837e07aa0f4c1bf03d108a60fe8228844307f4110443387fe10ca112c1fd0449088e0fe822290a70f7487d484f8e3643aa3ffc71b22411cb638d872c885f0ffc217443587fe10d2397c71b0e5d1f9e3ff87e68f571ffc3d5479f8ffe1e7a3c1c7ff0f0520be430885e904b2184417481b90c220923f8c86110351e4e43087928ebb1fc43ae47758fe21dd23adc8550eb5208e44288229033221440c477f910a1dfa317c8930c5d205e44988168fb7224c3ed484d913e21323e0c89f0f811d6644f8758903f227c40f47eb91521faa3efc8a90fbd1d4644b87508d6b222435a484d910e1ad2317c86d0c5d176e43585da909721a42ed455d90a61572424c84d0ab91fb6427855c8fd721242ae47c1909615721bec7ed06f91d663f5837c84bf1f0412f40058eb200123a8c75100091d6e3ad80048ebb1d7400251fb8e6618548fd52518bde1a22927c63b087949362c991b8a40b017c9024335880e0cd2185c40706150836302820ca343102c8d040d38386034a32fc4090cbd1cfe390873ea2ef169c8bb4f21880a3c8221fc405087d42ce0e090b296f7163c5bd4113838a044a361c7230d8509b6102826c892b102424a41d9838207620edc1c103b507860e081e08433080410c441f880a107a212c4050849198e39286628e7b1c8439e473b8e421cea39cc7210e71110e203844285ab081c16a44ef881613ba0f9c1c303e507e60e181f883e3070c0f847418e421d0286dc3af21b510862028420883b101420e48998c7a2262142c205050945862029160a2131654884524b896a1082924c38f07120cba923c15d00454906179839890a315741be924110a14916032863b22ad490e23384070a320cd2874c3d921d1490643087eca47f0b5c0a147bf8fe21efa91ec491098948ee2fb85ed0dfd48e631c86fe911f027c078478b911e1e2a347c5970d1d47b631e91eca46f216441ac89f106948d687f83e2a46746042bb811109dd48c615591c4a27f01c489f522f821a15da354c6a90dfd48b60fe82990449105e1fe8416844f07f411342858cba0a12910c3bd073148060fe922105324802195c0f9010108de0368203065608da907c615241d21062ae884111262132915c06b228548a60338182a44f18fc37f51978a4a465a44cc40700de14ac2214441880e01942204871913221c243dc0550316041c43d5225803203da43dc31d0a0a21ec90252038c22480a3f4c8a90fd20df222ec63508b9488e1dc8308a443189c2678430a43f0c44902521d8356486e01d8092a4331adc3804423880a108a90bc2a507310bd617a82ed073146be0fe91aea3fb041c0ad480fa3fa203a25dc4bb095e15da22ec61108b9465e28f8576a2e7101c319846522e521de8cb8876850b0a94142809d04d90ca60b681b8864f0c9c1948398911f1fc444748679132219c2ed488b912e222a90ac1fd00a646be31591aea4271964345445d88ba194a908c3fd0056105a8b3c19f22cd480e20292028a6b14d4343520f8d6e1ccc370520d8a4e15da905c7970f454666134839890074664401520983fa18ac18e8226a40f1adc37f52038092480a902c1fd0c5a089a901c46f0845480640791fd04494356003801721a90a2e0fe80e304490a0e1458283073147fe89b880ca3fb21543de46a98bde1aa228bc5170a2215da8fdc6890a6b17bc37045338a66159c29a514f80e2453a8fcc61b231d47de20290d4a3eb020c3b9c8550ee50cd631e806508850cce19983870669223601c91c28eef22343bb51f38016001c0be51f1800e05fa21ec407087921ee0ad87bb0f1321ec3c4430b80d61102183c30b07020c1a8f7c5a90b9d47b628c843ca3d711b43088652830b3ddc0c88f04830306140098180a3d30f2c2d0915a8dd73c147bb818d1e511b9637286ea8d1f006405e90e08d1b1a3c2ef868ca3cf174423b85d2a3cb136c2c784c8a3c71c6c2c480b522ea19e413e91e191461f2644287c8a3bf1b4c36b8d1ca3bb1d1c2ea47cd8ffe1f328edc257053d476604b80c8a3af1adc37141f7870a0dfc2d581f6a3ab16443a351d387b20cb28e8c10902fd473e2ee85df0d414736071869b1dc5472e83390630d5641928e4d1c920c508360fd802f04ea08328e4d0690e2240128e3c1090285471604b80f0a387025c06647078e421d22381c7030bd21c1a8e0c5ad030508de31f82368baf10142c784248bab175c2af85d48fdf0df43ff87ee8fc7224c3f151bf8dea2be28dec4050c3610928ddc3250a5d077e0e081dea37316ac2e751b7812e032a8dac1c70382)) (q (ReplayFast.packedGroup 6 0x4f5e30b93d6a7f7001c8ab53f9a1aa455a9fbc24306094a266e6804118d1224e02f8892a35b18b402f87b7235947d601b860b230d46ae00b91aa9bd34a240c891f50f6537866f0844b1bd14fd625b84dca513182c94453f3a7e628c40928a3ea7e704ac0938a28a7e3049c10753ef8bfe10529f6d1410e5d034602284bd01a131a60e081c718d14f4602493d0a7d705b40da4c69851e03225d9c299099e31a45d94a7f94c202e453f53db8c364f6a9f4d0d3230d10c62258430a7cf00e4065519ba336461a9f2c2b101e54f8e29f853b087919362fe864ca7c3018489253df8b1a0ebc3974dfda1760f9a6ccc7c90ff1364e2c693229b1336646c980f91b11378e6f18dfd089237aa6c6c0b301c236329eec63122a14f6e235841ca717011c9c553d99b12113c6f053d788d612cc20e53d58c7245428d6d1ad04494f4e02a8432a7a307140e0813ea79f07141c58391038605fc0c381a7065d4f363d7807ea79701440c5807ea7930d7c18051eb8c6247aa9e3c5a104fd47f6028818b23f94f161e583e6a78705440f453c1817207429dfc57d0172074496d93b6a77b160497653bba24601049be417782e205dc011538b85fe4e2a9dcc405081212fa9dbc57d26791b7e36e86df0bf14ed61ed85ad02f207d29d9c59d1a454ec62f485dd0dcd4ebe243847f0c6a450a9d6c581272d4eae1ed816503e14ea62d6816703e5210e269876510854e9e2d6816703e94e961ed817503e14e8e2cf93a18b024e5c9cfc82d0b714e7607081ed0f431e842dd539b8b7603fc3c1c78310c54e6630d929b0846030c0f0427f8ed207b213dc27f06d209ea9cbc3ab016207429cac5a117c14e4e1eb874ca72308b4199488b9002222c37c538f87861cf29a2c59926894df62cc937c8fb70d243ed538d873e4d1a9c5c61d04314dfe2cc937ea6cb0eec9b248618afa4504430538989ca1faa9c3c22b06654e160b581b8a6070d249815383a17e4b929c0c59321c54dfe09b937d878607729bdc3c3224612dc39f53798e8e17429bbc5a90a76173a9b0c59126c14dd62bf87fea6e7095c4445371857231fa9b7c3b70e864b1a9b6c3b106ba0fe29b5c2570cee02e413e536984ae039414f5337a66e22829b3c209014a09da9b2c13703b14b7614f92dd09ad4c0608a9300a6c71d0c39e9139256b185495a868aa6c31d0c89c535f8b121cba9aec6771a5d4d6e08693598d7a13ba9abc3b107f14d3e052934ea6ab02942bc81dea6a70a7c3d4c7a90fa54d4625185550b654d3e08a81d8a69b1f2c3ce81d2a6971f3c14f53498af616ca30cc61d0c321d029a3c25704f94d161e19138a687162443047db8dae0e7c99c87f507ca0dc41b7827d05d21f6c3e353398f8a1f6499c534187ca0dbc174533f822a13da99ec48b09454cee2d485d2a67309f41bb82e8a42718549095337906e13e299ac23323a54cce3ad884aa663229c972532f84220c02996c2cb06094cae30b8422a65343f439647dd8fba20ea993c22d06594c9636d930ea6470f94990c76b0e5d4c7e2c8873ca63b4b5c24e531b8b2642cc0ee8041017604bc011530f87524c3a3f1c7e30f494c6629d85d4a62f164c0ee5315a1fa4be2989c79f10754c463fe8894a61f0ba43ed88a10e594c361b0808503714c2e8918599051e44e2984c13706094c1e1088302a60b220c35753038dae1c52980c6c506094bfe2d4853b0ba14bf624584d6a403480426252fb89ba175297cc5850ffd4bde17c86e4a5eb454c26b52f38b564362978c63d08794bbe2d38157085245540f752ed8246073a975d0bf0ffd4ba62c286d10e594b9e2aa84a2a5cb1b4486d52e3906e13d2970c59324b14b7e96d849ea5bb1f5441852db90461e6a96cc63d08814b5e40d88a4a5ab22843b18718a5a712542bb52d19146208c25152cf8eca134a966c59310094b2e2c981dea59301bc8ac52c787a60d5c1fc52c58efe1e9a961c19d23a128ae51a8a2f01ca28aa856c46921594b0608481a10082050a95fc5612025075e02081450382075c2bb50c980ce432295ec62d0449488637386e10596488227ec7eb106613f295dc10b05a94ae610c80c7028148960339225030d4ade3b287eca56b17bc37352a18fd21f0c13e461f8c3e4a823f2c7e50a1548fe305923ea56716b486352b18d760b52957c5cb09bd4ab641f8506a557011420f52a988b6108a293c5272285012e30f804b08494a9e3fa83e6a54b00ac04152a38bde177c373432b804a013c19552a18096108a94fc5130a1a15da94ec4a70aed21b6308846d10d94a6e02491f690db011443652998946208c3f6529385be4a4a94bc06f22b94a563058414a51b18d494652938c12083a948c48f0cc54a3e1658330a51b1184185528b834a4612944c03505ba083a943c05b0622089a942c5cb09c14a0e41b8848a5030b2c1ec8330a4ff157c298527d8bba455a93dc161022549e6404875f041d4836290920ca4ef457c1075275892e1372939c137077649c62cb81dca4df0ac4078523f806e48fc10747e18c4a0892264c7e10641130e2618563099149b632e9262a4d716dc3e08858a4d30b2c180526784d217e2932c5e70d0d498e04c826ca4c3165c92c525f8b221ce292ec797214d0c8e1918182a4b7163c25f40e782a610ca002c00501cd49661da81dca4af0f5c0f8525587b607c2634cc8b02ae) (ReplayFast.packedGroup 6 0x55261eb83f8aa8f4ff46c25545870e0fe2aa1c0b3039955062b480bb014554fe1d794069d8f0ebc43e4193822a064a752cec7062a3a92a9ecf6f06263e0aa9dc4491c9d54e6165832ca9b30ebc2c694d8aa6f07d403390c6aa6b47140f855338dc20c0aa98c06302f954be01c8092aa5b0aeca27552b8c661c02998c3af10fa1e7c9985529801203b2a93c06123893abe06f81511d5d54962778576aa474c4c87955219f663ed43558fb0aa3f1a6c6b1551d8e221abaa8dc74507f10bc61788398aa3300ec183532782ea4c9a44ec3dd1139545e03e819aaa2b0f1c1a083e6aa270b340848300aa230e8c39647078e0e377aa7bc7c90f4d53163f983ea96bf2d7c1d094c498db31b45af8ce30742501ca7b90ff2315543e1a993eaa9ff44946ca54f18cca09f2618c3eb07d20d0c1cf8c30a88b518c0709100a81b160ca06473f8e7e04dca22937d1b014e366cc938c8aaf42e406f8317862e155c0f654619b5e36b43ac473fa88a53c4a7f82cb2a1e0f646c083bd0e9a51845ca8c5d1afe35bc1d080b1283e37743cd83990f92095413e86650cee1cfc6a9550f857a513c3a683bd28122e5464e8d532a1b0e841e4950ba972501aa84d20b280d53fe1af94ff2a0f1d347c15505842a0c02a81c215060d54061048302a9ff0d0c67c54fda46a501aa7dc4df1ee953e605990aaa9ef0d0ca5c94c484bb097434a829ea9eb038473b54f387120a42a78c7211b0153be0a481b0a9db04e418054eb8742501aa74c58703a1539e6ef9112a9cb069c0fa54e38796518aa70c64b0d61537e0b584390a6553762b0856f098d536e103949ca9b31cbc88792bca92f15e48714317837e42e43e783170fd1524640d84a0a48f5244080416382c6491aa45c3a329160fa2063c0c7292d440688087a68ecf1d9c3e554d7a17607aa76dc4291db553561e881eca9a70714166889ca9a316341d794cb039d528e07594a2a99f4d0c96b945ea99b037c1e89458a997443c86d54c98f921e6aa3cc0f328f23acaa63d4c326c953165af940719c5530e863809728e953063708304a97f04cc09d8022a97b42ec0f34af7869a0d0c57b54bb8d8a1c52a5cd0ff07d152de85d83e8a96b0f2c1a68dfd282d52ce85d81eca8bf162433c945ea96305dc0fa4ae3869a2b8aa57c49128e952b60a98196a9573f447e186ab1f9552a61c78383072a499aa53c08904a552961c783830605528e0748022a9430b3c36147938f261fea623c675188d527e263846b098952761668022a9370ee444e9113059e17e29a9d17707a24d4a18bc29b062e079aa4cc823267a343aa4bc59703c15256362830890a7165c1dd885503ba214c34794938266008aa48c7670ff5523e247849104d9521e0ee948703bd499e8899267073152361e583c717a552061e49480a9171fd485f9410a91301ac241548780820332a42c1df03ba01048e15483a1fe0faaa40c3c718d951fe16783989a8f2e24a038d468e0b17842ee8704a8fb50ec184547b8732444c13285f8a8f351e464680e1177151e606f80e317e951de6fe9178a8eb07d4863947380ce03c2a38c045084951be00c8182a8db165c7d784b703bd51ae869820ea8d31af42fc546789be3ebaa32c09d04d9518e07085a703d951866ee90e8a8bf02d499e54398cf250e2a2ec0b501fd516e10790d3044d51662d281eca8af038485e545581be053c0f3488987464d0c44488a706e2514e3fe83e8a8a30f6c1cc544fa88a3602a23c33907d5511669483a3288e51141d183eb22d60fa41a1834d193a0f2c67c8b190456302ca26c2cb2825512e0ab85a503d551263fe941aa88f34a41d1833907d651163fa90bf25d235ba9afc67326bd510e2c69396a883213c2c6910f272d50fe33a8fcaa87b0b2c983543b871e0a42a1cc0b504f950de3e787f2a86b04dc1dd81e0a8670eec0ee543181c6358a977c3cf25dd4ae602092b8a57f15bc95f519f8b2a467a326c6250c994e762cf939ca77f0eac9df540f8af613e2347c0090d1d4e6630d9398a7971674878443180aa10c29e1c5a52785009e01393caa6130eec984530b87824c2a976c3a725d94c1e1dc93068647043c19146b58e3a1ad2426c71d1099097e0ff825ea80b0eac9e052bd875e503a918c06924614a5601b92948c77017c95e45278c76149a961c06325854aa602492a8a3db101c8f6508d87ae43aa80cd08d0e161c3c80c485583822152429c1c310a54ac617992b0a71f186ca025361876e4d82221c599271d01c60388442a85f1c840e083c30e821a0433e857709d617e28cfc7210966129c8cf9138a85b0f5c9d3542b8afa16e29e0c58b278150a62c583e721fe4f02a13c1df27760332980c3af0b1a1e5c85f81cf2602436aa12c585024a0ebc0e754238456474aa10c39f07c54e6620e85972731507e2c39396a80f162ca03531b877e4c6aa0ec59d0b0216daa0dc34d07d53d8e7b181eaa83307b49628100a82f16940a881eaa82b122c2c1855ca82705941ed832ca8230e8c974540f8b1a0742a06c0ff0ef21dec85c881f25ce07b2a05c59703bd5026342873ea80f02cc0e84dfb8e0e37ea25cc4ad097215da421c5a309ca210c28452b182164ac23f0c0530fc150160248424a80700dc3058416a803018c084819d030514d630a8534a7ff172c3a253fd9b1e03e46ca40d19b9a07040e3828f01a1))) (q (q (ReplayFast.packedGroup 6 0x1f8e0ab85a506421f8c0f547e1a2520ba2334c8a50f3a4bb2317c0d919a11046231852e8633006c00680ca81b3513c208866901b20ce41a78d0e81b30364a2783bd0cd20c6420883d905961c840e0839904ce4664889942304560ae4197874d26fa04cc9dd937f0b320ef4221938b0fc226bc3178f828fc3051c011863300c6094a334c41106a20c6415c874d289e0ef418c84110596036439083d90fc23a5406c86688fc349b49c64411a89e10449bf946b2b151cfe1de841307f1104618c946b08222bdc682829301b20b5c33487e0882351ac682831908220f7406c93a70e7e34843818cdd16d61bd47494d05a8d6553c57b944f01b2033c2ca831908220f740e183bd0e421d3439e950705de0e6413382a50192431c0f8800b000e470261dc6f51aed1f867418243047a09341258e7f1d023a2c3f08e0a8823513cac4912301b219a42084b6b987602c45b545799a4a34142c586770af25012ac4d46b2a9e513cac4958b95ee343e3a684131f052f765ee8d0f19b956260528411aa9e51ac57b9589291a1042ac4d46b1a51553ea35954ea7ef4fdc1845587873e09f2ac2c007027d560e76f8e9901f23952ac0c305008e0c0aabfc011000e0332abec01d001e03229c6d38d0192071c1cc54ed842a53b2a35c2b90631513ea35944eaa37111c94a546b876255f41a7831907b2546a3f0c7e10c0200a4a35557da89e0d6cabe4d0faa0a343aabed57f2afa1d2c7c18af7ab022bdc66e55819a520d0458c557f86320ec41ea951aaafb553c18c83d52af71d149b64d4f8cf2353aabcc437090955de13380bd22e955d61e383e2aadf09c4395489584aa0aca398c6750e611f9e3f38894a3c30eb433a888723c21caaa96c061236546663929198aa0b03848809478a997179c344547f82ea05bc0115479879e518aa30c72328fd4e361c78267019249b60209504965b002404948eb800e03c218cc0d906320af2209c41308850c661ad831890234e343c6468f8f2e4e5a18cc68f165a55bc2cc87210776070406c937d22464eec099831905960f6c9da9113073249b404c874104da1b742f885e700461bfc0ba8330863323ac596956f224602949be811526fe20441dd8c9d160e095c694839f0f1a2bdc3fa87f71b5a36bca3087910ec6532c3628b1919f2065c18c8714a81b13b42bb501b877604eca8248118d1e2cb4ab785990e420eec0e080d921c60f5c9be91232776444c09994c30b5a204416593270732026413685f1004520462a18703163233e46bb83450dea406a347c68f2a9e2c64694834d28f11e361cf83e88d1f302cab78c9d01b231746bf8b2d26fa04cc08a93bb0b32438c4088b190e420eec0e080df142e286c6b7940d1aa61a3c011878d05960f4c1cc826d045a17bc2f3832f2a7205ec37f478d99f254b41a2814f0f1a065aa06c677281954b640890b92a5a302aab9c7a52ae31e440cb5493877607042cb927310aa1a3ca49540d816a5032ab7cc9d11d636046bf8d630ec31a6c0718760a927524ca19556d8d8a0454879556b860218741824731875a09f48f08730a64f0f6c993545185965142a65c7c529961d6257fc25715fd55a608a937caacf0c0c1cc820904aa09e2aacc3ad25d15546052912eaa5b515467c5503a4da0e62a80c03b027d087e09c9502843b087c10e9332a9f7019c0be54cb857e540413b5499a1fe506aa40c3e921fe53a2a1ec76b07d150c63b590daa6a7161c09284fe9a330f5c8634c6d824a4cc25a4c5ad02f207e2596c0d915c7317464e943115c62e52583c3cd19f12bfe34d935295c735bc2c388968aaf155c67c49ad8dea13940ab850a8eaf1d5c04149aba996510a475c0d918b920461e88c0a8cd32e540588c5c81b354b406c82bb0e9a4c2a317c34d11d510be07180fe88270be49be40d9972a0ad4209952d074203648849551085d104ea9684130cca036488482bb2aa234142c580b30af25564aa14579a9321e6a209d52d01b2442415d955104220ee43a0873b056a157c2098b6b159e2d241e4857906720d441f58c6d0fe61fe43fb90b90efe1e44a2a8b2d2726431c0fa80d5029203fc0cb80a5022a51f22bcc21107724c1c18394a5059a0a44020813e88270364a969109056a554420983a1085f2c1c3cb87f507d60fa419c943d2901104e06c952d22120ee43a085790abe0ad439d82bb2aa255646828c792a8602cc3cd877f01fe035406f8bdd2726431a208cb9507420f9c3fa879703a2161c6b740d9aa5a0aec1dc82b501b21d34a0440d981b2104c1a89481067255442088b9488270364aa88413159e0d34a7d4413aaa20e8458387970fea0fac1f483c915c510461d09235160d036636282bb2aa22bfc5b58d192ab2341463c85872a8602cc3cd87990efe208c41b90f309f213fc2ac84e709d21044209840f1a4a34844d689ab0946040c07f866900ee037c06c80e317ba1d749da88110bb6337421786470d321bcc10f862eaacb1bd4ab1c4e51ec716947b155618c8a094aaafc3b926fa0be4aab555995fe55645b5555d8e9a44e2aa9d0a9020553a62c395529a8f0e84a744b0787422c1c2c38d46aab716649be82f90e8155660928d18960f0e846a381cf280e049458355578b32448c1478740aaab161c1d09553824a073aaa8c2bb2a9f1cfc694533582d24cd2aa6c12521e5552e2f585f10d3d) (ReplayFast.packedGroup 6 0x31b46a555cd877a1b7c3a0413b877604ec02281d8ab97165425f42cd859a0e4c1679524ab930eeca6d830506060804a5f55c782921da2ae2c2010406094aae1c3c722b557060598b1ea4f70b3493d55bf87960fa2adecfa51f561c447ba547b877251eaaddc83509e956e62bf85810af62e32adbd04720c6113472a55b5a71e0c0aad9cf5104ea3deaad8c617083951c630b9470ab5f0e1c1bf8308967b0e841cf83a3167956b675b8e8701f2388a3b4c5a10ed207aa593c0b501622c9aa59c3cb2965531685c94c4ab5717a427755a980ce01a4a9c55a781be25c2ad2c18f1ca952761dd81c1222652741cc55a38ed60faaad0c5e90bba1b82a99c201040e54caa1ec3a3287a5442a99c5f70bca54ca87ed411074643f2acfc3d1278d567605a939aab3715fc2be857b1a9155ae2d083cb04fd530618286b72ad65302accc82f0b75491e92383eaab2f16742834c15982a0eb463d546f802251baacac013000e05120f7c5a502ae07baa27d40521fe1e32909c5f50bc61b9a894c0b90cee513a667c44324264d123f0c6d70fc108ce0b4823306650aae1559129199d0aae36982aa9bd300ac6f45553a91a554c2fc552980c254a404954fb80ce05fa076c0ed29f5564e060813503b146de01c91b691d70024475558f8012001c07740ed8032004c0765469a1ee51a42bb5553a356007407655518d7e0b523f1c3cf0fc51f5e9be812f0fae4eaa50ac597026a28528ccc15f233152c63e28886a95f0e8c19d92f90ed6462a9abc35b26ad51562d694b0a833037c10e80fe818f0efc06352a18166554ca034b8981be5062583c12317110aae3688cc4843b02948914119a8260aac9d540d381a6087408c83e101b23344acb8d7f07d61fd485f8b0726163602583ccd1073a4d7c85a8d52843b034c08c83e101b23344acb8d7f073a0fac3fa90bf18ba08746c084430d8a4d143328b06843b19d410e4c59873a0ba2583d12326fa029408a933884b30964054827c942b030c0ed47d7a776528a3e8c28f05791d661ce83e88e570e8c397471f8dca3f52317c569295d155e09390f28537095c1d28758843b1b4c395420b88ee487208cc62f18b234a406982bb057255449a2866508861b1406c8b0719f204641b09123014a31746688c9d181656541d28257058206fc6d792a0823333e458380d918ba334450a8a19193a302c58c9595074a095c16081bf01be51542ab87a30f4e1f0c3eb87590fa24d1c13c82e90e3a1c7c14d80af0152082c08c821caaa30f0c6a847678ece09f2a81c7d905d1376e004801902853166069862f18b234a26a7d37d2776050a62cd34508860f0c39081c107ae5524891937d06aa4ac415c82bb2a0518be69482bb1b020ae40699551160e33e464e862f0582317438d83ad1afe19d412b8ddb1a9e3162aa8c0d31afb0ed46a8c3d306aa0fe26a7d551254131663468fcb188f311c6a88c5b0cee35f2623cc590ce6311a62ccd4f18b150261e09408aae30d1ca4192ecaa135424a31556187820e62a85c22b06b2504a881d1030fea54161a483eaa9fb186c37347e1874e1f84690548d80360054076546b8d32508632386aea7831bd438a53258032004c07848758f7e21d2894c6d71ad9341689492ec95c70ebc68246c18d8213b416a40d395c60ad4069530f85820b9a896c463012533d62708fae99cf4e9c3814ce38bda17cc34f4cbf8032032a65ac6db0b0a049c9874bdd87420fa2571cae30e9a32740698bdd0782502457180d928d62e546688d292b2e354c1d394fc98630e84a854bdd95c6327406c946b172a334469495971b020e849924b89824e2e225afcd21221e4be2571c2bb01a526beab88c9c8fc304ac3f046d585a20cc2334c58d0cd1034e0698c5c8af30ffc896454f82a2065a0dbc091036d0b6e3c083ea81a71b543a680d2825301d4104956081a72e5436a959301a604a416d83c7075603642a78cb529724f022a7c2db078e0eac19d94291aa50b6e0588b5f19ea338c3cd86771046563a094c0b10af1034eac980b10daa034c5ee948d0252153c19d94210fea0b6c74a8f8304863d7c1388faf096e3f2a2a7c0d91792541465f412997a6511467340d3ab261b5406980b10756036467c8cd11a522c6419d83c70246508487f81ca81a7062457183dd01620eac0de86d501b233e46688a151a522864acb82c1078e26bc618939703961fcc3fc854f023a04a43f4877f04b203fc08180d5009e034c3a8870318761db483c8083088e1382acbc3491a514f0e07093c2ab2702c41d586d501b234a4668834907d6541c3fa83590f2e564aacac33f19f1564e0e58123163156463e294f0ab1f338c673858b26791b5615c8ae28d971b2c36a85daab1b04acac5c6d705d1562631a85f8aae3547c6bf554f8d36135a16dc0b10f2e0b6c2a7939696930f6c5a4546b879234a2a27d34729924f02a25c6b727621c02583cb0719390b6e1d581bd0f2e1f143ac81cb05b609da9c6c22b066d44b602f912d0c754c9688192a6a4db55c43cc51c186920f9a43ec3af10f9466616894229a4b0ac415e42d986ee0b6413b42a389c23eaa150c2a324910a761508371053919a633490e490fb1e5c85f887d05c2436a690c3a70b0e04ac0e74d0f8b1a04ac9924d05aa7e443c9af4cdd879e512a5b5c6d313552bde2ee86e2935f1e5c3fa83eb1a51)) (q (ReplayFast.packedGroup 6 0x27e6303824f1b6e10142038de31406111c4fc84491b9527e66db8405080e378c22389f9210537b62d585769bd70f749d34de58abe07726e5c40509c2126c81e4db7880e10146f28dfe944318a49434a03880e411c2038ded1bd6111c82c89f9893613824cad02b0892418a4c7d23709ed24964ca892b0256585a303c405080e181ca109026917b280c36b898e8d0f12dc8914607880a101c22385eb0bc657843298e6087f73e247cb844b1c4900c6018898b1f4500c6018812d139900c626d89e30e4e00c41fd84db0be2178c34386070ce6288243ec5f10bd61a7c20380170812102c00e849b0aee3e847e885ab099e03bc76246079f96373c24d43fb8382178c2fa89250dc23752018c3fb006204b66db8607025a262c6e14607880e36f422494211b9504b609684090816126c7d185c10b8e15da24dc4090816170c2e48576825b262c7dd403187f6111c2038405284200c47c28f8b089a387c7c489f90b76216485f90db025a06bc3888f70825b005c007809280630feca108447002e59ac22584491f62389cb388f790062029495e921d0f2e1e7c7838859114e16ec86d82e1117900c61fd966b089250842238fb10896389cb388f790e4e005c0078e8b0062126c90e928b01263c1c7958189020e04b442c85bb13f104b6b37887d025a42fcb3790db0c0e106224dc5f10bc6125c24d86871f7959c600b800f2ce159ae1fd9421088e101c00b800f1f32113c7108f972cd63dccb38c1af012559ae39385e30bea1b841fd840728423e643888f9ca1a7434c949553b824a3c12a10c447265f17ac2f18652a21f113ca9d49fd85960ee499749e7a21e5012455c3532bb909fe1e8827e87f70fec45589f893af13c43f548ab9156262ea6c8dbf1b8259c47d748ab93ce27344c588ab13ad279e2fa87270bc61b843688fb6915722ec57189fc8c070f740fa43fb8b7659ac42c885d0f2e42fcb378883257a436c9ef86030c0e20044fe866713fa279c45583fb0d8e1d4c34b9420a5bf02cc96f566b9b6e59ac39387449b6f59ccb3584050b8617246db8db321ed59ce2028f869317136c4c556718b8e170487b53b98f3220dc27b49f9917a2d7c4fc498b8b1e4ee245ec8bd01b2262a4f5c59f0b3a27aab37c797217e3b1c27990daacdb1b1408a94d0a9b3172c6ee85cb0b7e17146ef90f6a773102420293b90982199405294d8acd710147c951aba35603c2b34c5dd0bce1a2ab33c0f900fd039e3db880b01ce089a8cdc0550052466ab32c5ab0ba1595e1d686750afe1cba673d2f319cd180e3019656acc700dc20b56358b2258d2b30c6a70ba159769ff8dde9b270ebc6c9565780625972941c4e5250643caac4cd330d3634f29ffc5cb0e421d122bcc1fd0af108a60fe86b3063a176c3df8228a4231c8c9134df7848637da2ffc5ff089e48426fbcdf7048e372a87dd0fb235138263928723080e5622701c0430512470a6fbcdb10e461c8438896570e42380c70493ff1bed597e39086e0acbb126c20a52a5889e4a92a95c7232a55596e29d918cacb3146c9644de59bda11246f256578c3a1b82b2ac5dd0dfd594e30f84db009558d61db9634955719cc9f64aa995562b0433c8aa8955719dc33a8aaaaca30ed40ec564f824a49b4a74564d86d20a7a13fc0df04fd2bfe0728afeac970eb433a93ec84ff16842bf827eac930384ab55647868655d2b22c5ab07ae07d2b21c14f22f20cf4ab9564180c2024a040c029010146a631691a88c4f189c3a9563fa972429ab1ec6570cf556160099584ac770ec4af783f8ac7315ec2ce90f30b6b48dc2da545587ae5152b1bc14f079e1da2b1ac7430e7951f61dc821128f958ce2c685b32266436ab18c8912a21126636885890e3613942ce934910ae216441a90bf09ea1cb4394836b09321faab17c3a30cea4c843c6562d8d5a58ae441885cac530f9cb13c4a50b7558962c08a48ac470cec1f256218b621d32b0fc63508794a4633e9290a5eb039497a561d8b62586e3a69408ac3316742db5337a5f21b6c99b5617874e073aaabc3c12aad26b62d289acaa87162caa141ef879e07ba8ccc3592331087e1af821eac2b0ed4aa453bd874e4ef2293c06f0a4d584e0148f54a85f1664a1753638b224d8a99cc3a526714fb62bf93ecac0b0e84b02561187920f1c639560f86064a6c180560d875a1cb2b05c019027d58261d581d0ac0f1bfc1995605a46a074293dc13124f5414e3089052924b24643688924ac0716842ce8c04ab3f037cacf56018b422972887d10f268557fe1e59416abfb01b48e854d581be5352afdd4c1066157e60088007019151c62cc937d05fe57c225ec4bd28e157de1358662abeb0e8c8ad4e51a04e39247288e60abe70eac0e755f1877a1d02af7c38706fe0c0aaf6c5bb094a0faaaf5c01900160332af4c10d027d579e2cc8740abcb113c815545183865142af1d4bf03b9414e02284228a6f102c2fa85eb0e0214da81bc3a103a1409e81390370896414aaf0d0271c9239462248e50a04f11342279026abbf15f42bd8d00a4f713b493d4aa78afa15ec55342ef877a1c840e0859907320bbc3a055dd82da54e28b0d161083a3c8430d8306abb716648918097284d576630786130605556e1de955aabaf15fc2bd8d1cabab42ec3c655d396e234240598aa0aba316042be857b16ed50a61d59428ab9f) (q (ReplayFast.packedGroup 6 0x3c93349c9801e52a24e2c00f2635270e007942e82ef003c0bb46df801e1b7a4ddc00f2361051e00781468bf3003c2fc4023801e008a03fc051031e01fa313c3ff0c4d26863a280d293173e647ce87111ee525d66ef8dc727fe37024b5c4e512bf161499b494d807e107a495c92b1b4d24f60148051010524ae6d882df1bad2496492892b184619cc614492b8cf219d465b4925997230ac33b8cd29233270c33a89c491f72fb41d68ba291cb31b469a408180a602020f0c0930076078246ac4b52385233e6af8c9b0d3635e2464d58918fd22f631986fe917700ec031819d012522d61e583a10b0222b6a5c81d08e130d1c85d45f5824a07322f5c68d0c2e13022f1c4bd29fa1d0229bc00b23e114561a9928088fb14147cb440b83f6182c01b9332801f1454007894d115a286c4648a0b0af659244fb44058ffa00c61d09646801f003c0188a1b12321c2429b85150bd617d437f893d10b2218c3cb87fd125624941d09647134204b61ed816506a64a3a007c709001e4dfc0189213080a110a007c709006214dc00787090bd6178c2fa86ff0e921b847eb8fd5142622f41658353261100c623e8031081604b44e4447d88fa1c22457c837104111f629f847c8e131c2450d88ad931611f2384c00f137616ec43187fd283623ea267cfa9099e3e52343c6ed279517c692e88588b5f0e741a383e68a2b003c4dd44078aca15ac2e94405801e1d3207bd4e52a91005e1e9801680430d3c8b7400f8576008407b8a1b116a003c202840710b21e5c28a88af075653a445d451581ee286c2c0840710b21e5c9cb896a880f03dc2dd8a1a880b235446788ad27462392010c00f125500761d594e8802f0d3c947400f876a003c2cc8f2b076a003c2cc80170e82070438485f1003a101401082b904d9101600789d901ee22d44ba895f080d00862f185f507a6488200bc4050d0e003e1da88b5080a1c2407b85e30042003c2fa86e10b5e165c87b81dd02861d1427080170a8611d428a966a802f0ed407b835b1aa2585400b45af81ee137c20240178bd617d4380801686470c8c1cc44078bd617d438080170b5a284c7dc4017880e008400b817d0a6616ba4baca1b141615ec47d894d2c6e26824afc5ad0a851a3e347885892af3a147a982751f3522d64ab895f076a0ae41b080f70e8a55242f585f10bea178caa9954b080e3f447d088b51d89257e1da8405001e0074891859926fe033425b92130e81255e15c80f71436255ca1688c913d625ac9d0892a92af2464464892b12d6257c44b44cf899e3ada49ed0990b6d1016aa585f10bd6178c20385f5003a3e547d482b92356101475b4709857215ac203954b0e120e348638dbd1b2e22d46e9487d8e8a4b1a384c017003a0ae40784405899e27da07bc0f70e8621f207bd54b080e11f407b85c50b26163c2c88017003a101415d82b912ae03c482e909b1dee423445a40f7927a16a443e963501ee1c241a792128e1317ac2fa86ff14263f5a07bc93d0b5221f41db840b0bd617d41fc83d507a61c245098021002e061c2f5914d003a03dcaa584071e663e7c7e78ec317663db2202c5f10bc60aec202868a927b174ca6c847c916b133c49e897501be22d2b38c58509ca049c99b566f87b607d284cc59f13ed425e4c493bc924b2494505501f87961e324bec97d212e4264386901ea12f1c2c388902492fb408c84f870f212d22f64be88bcacd73f5c7e1870b1fa958b61e483e8abc358b42dd4a1393421bd4509557d824a550a894c3ab22514efe88081ec881319dc9df44058be2178c20484052afa130426185950d11551e1e58bdcaa2b0e8c9af50bbabfe42ec9e254f58742593aa55c1511e4d509e2c083a123d1508626f906c923316042bd8918a7c3150c7dd44a5894a0f9a975c5b325d62162997c581112d4ca607192fca62b20b49de50f78382165c87b52b3869e0fe28dac123032d2e261e88b888a6f101c2d68167276a14da892c5871ef31b5c8794f2b803a509a783cd21262613e2730c40f1f0d37fe3b593c49bdb0f0c0f04dcb8dea3ce26c6c3bd0609289e3a680d28fc70b0419f86f50fc527b61d1932893c70ea498a49d98e4207042cc90f692fb1b444be49d1874654524e6c2cb069e0f4c1964989905a16ea4bec6d31311244e7db8f7705be3d5a45fc859217e4be224dc0e51df511f6464891308fa22fc23c849a881716443908409081625f224dc87d0e42244c45f84db0936244c45f84db10fa274400b89cd224a07040e189f713c625346c6892a939b164439080170812102c00e8577224627dc4f185ab125603bc4e6894c93a3003c00e80cd2616032a24dc017001e126c8da8940939b02cca7a4941a24a551a489c407080a22fc23f824f08f922fe997847c8c0f16a4296447d8c0e273423e887d8062289a23ec405080e11f4204840b0e42164448988bf13da21f44a0897d838637b243ec017003a078c07080ef1b2a21f2489c5f1080a101c23e85eb0d3e164439084db0906244c464887d03864f846ca80e11299244e4e888b50e42003c4be849b038246d44898d8e92fb27442f885e329561a2c147930b1d2a244e059891292bf253406f897c92af289c4ab89d90cf2257a4abc6730cea255a687c2c11a1d36de2d4852e94070f5c95949f98e421d1a4cac5ab0b261742303c607080a280c4fc824f1329) (ReplayFast.packedGroup 6 0x2bc00a830d03aa39fc7408e831c16182416f8029041e1eb43db9205242a3a1474991731d110756019813d0d8a003400a801b019232e43268da50402003400d80c90c9a1b140ea82bd1256246a0eac6d3038217b42f285f7040e08041ec82b9136a0d246d88f5113b20b8c0ea8f008c9b070439083c312361dda2ffc70d1f0504f64e9813c8443003400d80c924e2033209ec13d015e179400682050bee006c11080c91b22363c9104221840600cc103832f0bca17dcb2f81c10bca00341028015040e006c5d983990786475a09ec00d003602bc74880c91bae246c6ea8e79003600340198015015e3a440648cb91bae246c7bf813d04420f64a468ec10bfe0d24ad389348bff24c406f896c844304f400d800d002a32e46eb891b04023d6c7bf8dd504060814103832d073205240ea8f0b05ba253c4c0898d12620f2c3c6943d0fe6152488a413d8036003400a8cb91bae246c1008f5b1efe37541018205040e0f6ca09839903aa3c2c16e8981069a235a019c5e5040617dc186835106b2386c7ac86e31ed600cc9da83db049a092c7df8e2d0c4a014c11387b710de3edc09e90eb0a8504f61018f6b0be617b42f2801511be0ac48a186891f9a3e747e3844d0d561932019c5e50bee0d447ac86e31c36006c18680af06aa0d6409e8015057a0f6407782011eb6003400d80c9040a375c0e082070732075478580330526080c7b580cd0be617947608059049a092c1108fbf1c5a1a243dc86010c4a3f1c89b915f213223b49f88fab049a12d47df85ff1f1d3d66006801b061a02bc1a88359027a032400f8d4e9c37003400d830d015e0d441aa8359027a03240e08e1b0e4239e61e187778eee444a70dc35111e323c46d2d4bf131923c63698a22827b04f489188f09307253c369896091e317942fb86e31d2223c46d2898300f2369e1258e0a9b4b080473f800d003e0b8c0a18e7891e3235c36988f0827b080473f85e5001a007c2fb813d1cf200cc4c182e30dce3a424c1c2031d02080473f824d04963a2c70586010c4a014ca2d491b838252e2485c0e31275237e00a801b01e102be46f890b03c65234057891b1d66255e06f89789237237c1aa82bc9217237c4b380b1016a029400a801b121603c44a481c328ea43ac2af856b0b36444c1cd8927014a448c40289b7144625e450b83c90afe456a48cc0f91c61242e1bf83db11fa502c49c48df87b217cc2f68203040a005400d88df01de1a7c15948df92ce02d405880a5040e542c493890b13bd234e05880a52246249a374d4b307d5132e1ed923b065d02be4b383390406081c18686e913a60cbc19694ff0402237caa580af016202940068205002a081c6d3839911a6132c049889912ae246c13a8e1b11da01f448c48ed91da19d4478491b867217b410182011eb23da490287b922be4a4c7e390d72b89132e1028da7040e080446f84cb0731237e6d282751b99132e05880b5014a0e6c46988df12160054100801b123a248433a8ebd1f4e49bc26d8fc5088a243c48d895709964fb2485c00d003e165c44f48df9216237c1dd83b513060d1c4d254ff8dd2274caa580b10be6179400a8da70d12234ca7f9112aa9702c407c954b0be6179410282071b4e0e644698689001a0054100956304ea386c7aa809308ee3d5a469c3bd07860edc48188d3068e241aab1c00d002a38a47d3809308ee3eca6d3c5f30bca08043908da70d1209d46e7554b83860704a6cc8fd01c2243a4e9c3d907a60af23bbc3d905791ba637480b1124d1ba6052936522461ba43bb898d0dae27fa3bbc0a526ca0ce41018207282602d400a8201003653644e987771c3603e40778eb093a7260c36d89d28eef080c10385970eee077c0ce94db86fe0cb2a6cc2df297f1b444c246e9814a4d942f285f722461ba42f982011eb609d43448fc6a9730f4c1da9112a96f0f6415948d3919602c44695015845645ba554c0b501662cfa536d0150e1a421a533caa914ce29b43398a6ea953004400380ca86470f5c2d595372c8a42340e18721076e4d843a183f9050a0c8a86fc157067e1bd41e790de9bfb37f40f554a385960d4c182549d8b1602ccb02549b8e3616143e05493893e156427b5481879652dca6a547f87ba43aaa3dc42909b109a61349290a8ab05443b4528187ba4a02a17c60f22791e0e3c18100a6670ed42c992cb266607729ffc59d26914fa608a93378dae13e2999d6451f9e4232990c3a326420fa284dd0f32136505a98dc34d2c9d4bd608a87971d8d1e4e0cd879307cd4a062d590eb001e07d2933c3cb24bb55cc0f55235869a0e8c85d5213877a1cf28f8d0b922ed46c697a9176a3570e84a4050f7a46a53a2783c58702563c1a864c1512ac5426e41b87a4a13300a402993e9044d1afe31986bf0bf10236046808700453f3e04b8041001d3db6a4193969ea716442d583c303ba4b2c9dd90eb03ea025c00746398c7244e432c81469e67048c1a394830395200e305893d1006598a795c06b22b13b0e02780252ccd27461d192e90ed627426e9c4e50b3a14226e0c045097a109430d8740801f003c8644dbd801e5152669c00f2bc532e600795c8996f003ca3d4c2b801e5732614c00f29b52ece007949c9437003ca5f4a13801e51fa0b1c00f02c51f5e00787d69417003ca494853801e214a4fbc00f294527ae007949a93b3))))) (q (q (q (ReplayFast.packedGroup 6 0xf141ea89b712b6249a437cce3002a006c0d080ef0e42068c4db8743076e1e061018ddd1d8a3f5c7e88f6f22260a641f7953d12dd068e6718015003603bc481895b1201068606585910e42081410381c30b560fec0d181a10ba5088611089268347068c1fdc1c30e42235a0d1c9b70346172c0e180cb0b221c8474a83fb22260f04469896687f70dfc1e283dd22720af449386850441068e2d581c3019616443908205040e17443a181a18342068c1e091090732249c1e289b704430e841f487f50f2e53ac4ef41a38e86070c39082bd28fe0f7406a911307360ef401989b7124e259c11080b10f0106860e18721040a081c10087330e6a0a4486883988197164439085ed0bca00341028015040e006c05280c90632032c1e0874312ae068435385cb09b6194c8ab90271bc60e641e2886f07ba24bc2f6801522ae0034103820107f6040c04981a3033a1dfc49083010ff21d644c8486f802a338c00d80ef136e040c15a877f12021fe45ee41a18632003400d80cb01921a1439085910e860f04884895712c2179410285f7040e12fc2e7857507321b9c44e899d26ee0ad41ef898d034221ba4cec00d003e081c100813f06020ad44c6c35107bd2276671800d040a005400f82070402514444e892f034204fc0c183010a72146c125824d1f523e1c7d2910f11910686103820103424f224b9cf87221e3e924b0c5690b86572a4abc205040e255c2b685ab0b820e644db83c5002a006c0778eb929b2256e1d083e903ab1fcc85c81d492af003400d80cb096a179400f85f70b9e108c29c84ef1b7e12ea288c5ab11da0f5c2cc82930e42070c2f9801b125e0af485a9557092a15dc95f85111f6a0a4c00a801b01e24ea449788ed07ae0f6c2cc8721038617cc2f285f7057a42d4aab84950a2e1b9caaf8eb90406038c14c89a711b23d8249fc685052124ce1f8874c923b1a144d2490f92da037c8804901923a240447e90cd121d24c60d181af0a6123062c891b885c70ebc2bf963f05c650f245bc20704020ee4180464d916e283c49388c1144624cc32689311b26259a498c93111b30d341a188d89263080c1008dd506fe54e449889728c9b288c45b864d124d24ce51188b7124e193451188c112ae249a498c3c7120605e44ce48c1867222dc49389a307d522de5078dd7124e24c41a9893306720e842f285f70dc223044ff858d07ce1fd43cb90bf039e0454705895b215e22da460c5e50bee1b845078dd7124e24c41a9893306720e842c383e70fea1e5c0e781151c1624fc4b090af118124fe4938a0f1bae24c419c835321fa24ce1e293a7126524c619c88f1074224c44ff89b5078a0f2c9d3893e92630e84498898d1a42386e3f0879706de4a9a498c3a1136a2d7c1e283cb274e24c26ebcdd7141e386c493497f86920d0c4bf4e1b9446386c1e283cb274e252270dc58d11e250f26ebca230406283ca99837f2bba4e9c4998927040225ce2c683a107d2375ca1e48b192e624e406f88b092af0ee46ea464d92ae1934a684e0b840e08049114dff89ca3c1a6f6c3512029375e36287f525ea0c1a6eac20704023696181966d0601283e4938a0f0bee17b437f8a231baa080c103833906920cbc6d289909bab163410282011b26259c6eb8797217e4af49ef87ff014a19946ea89909baf0e8410182070fea4f141f38949078a4bcc19788f70cd20d444c84d938b1a3db44624a0f8bee17b437f89270742081c1008a23141e26746eb858d078e1bd401896051b2626d43fa86c50da61e5c4c88ec7022a0c241dc896704ea3d726ebc343133922de46092e5116d37561dc82909b63161436896309b4b0dfca994d9187460d246ff87fe9b1f15fc4e98cb5a26658623b5c76b06de32d265cc2c1196927662d0917893a715fca8849b5a8620f9a4d8c1572ac926a61d090f693471fd43cb88f72aaa281a4cdce691e96062c78e493387960f1c49949998b4215fc2db4985933243f44cd49158162072a473c71526220faa465c57f2879193632688cb11cd19363268915130925c62cc8dec92db1684a6a49578da652fa46bc3d7076e444a465c8d70256232a48ac123122924be2d580150036478c0fa83dd01e107560ea89489257163c90047779ebe3e0c16e8776844326441109575133924864b889b10be617b400a801b0b1e46e407886a3134e136c9d480e30d36268c8ab8edb1351244e490867511fd242e07080fe92070f2c4a4476ba5f21dac2d7477785be5342326c125024e240a304c5a502a2499a09ec1bf0b4e04f22e6c4db0b990c66006801b0192502418c4221936e0cec4ce41d5918a518c4f9413d89164a62057c4db0ba900ce0068015003602bc019813d0d8a07541108cb901923a0c12787111d15088611089908997338c159422183aa04f43628033015e080416b864d01221ddc26589130406003400f8207028608841bf832f0a3a0cb2265c033003e00540ea864d01221824265817e91db070439083c32225237e26d924c8997081c10184ca8c1300cc09e82010406081c19691d307b61822437c5ed040617dcb0347779cfe0b7c741464d806604f40ea800d0c9a4a2c362824f110919360198203040e075400680150126504c09e820123a61826a46860912ae0804019813d0406081c8e9948d0c12242c49746099d660b7c75841d58402080c0198253027a) (ReplayFast.packedGroup 6 0x8a18cd4030c1649e2187c05b24110b8e2af81f4851b15fc2cf92ea8447164c9bb42078dea24ba102c3bd0dcd080633a820084071a6c24d42018afe430a0ead03520e2113c72f40cba142053ca5e40338afe0fb200dc57f22824be200ac7910fee0faa006ca1d001a032c511400d81960fcc3a3800d07e62314065801507f6006a00fc69b1fa1006e06989b704023d7c6ef8ddd04063dbc2f685e50bee081c493830f003e444c1418cb7051a3a544c88fcb041a1ddc17187ad06720f1c3db83eb04461fe431286292609005606583f3001a07041df830f003e539a006c3f301960af401981d505260034102801500360c6433a85f3003e377c5d945f38bca17dc37189831fa9132e1ee85ab29ca265218cc5e50be61a247e541d587e60c62019c3f301962314006801b019200cc3a7864d12a65104483403383aa0e8c326803283ab17942f9868912a6241c33a80b11d4100ce2f285f30d12034c0198fcb1d2a19d448981d512a50fce06584cb07660ed41d883f507e617942f9868904023f2c33a89130eee253a265c95b12c2444c2b582b90996006ca3a894892c3132c0e18948899725844ad81e3002a006c0778203040a132a4b0c1e312b623142f985ed0bca17dcaa9897901be36546cb911292b717dc2f285f307ae17b41ea955307e2231406582bb0d1225244bc80df1dee19d44b3495987ba0f9a4abc18f1c49246676289191d2924fe2ca8740927314e48f74935842e30a238ec06f22851be638e86f8800b015c04a8004925f24bc7e089391f2224d4227893f1c5d24d67d6893f1c5e255c7cf805512723e44015895b010606244978fc10c462584400880b27a6140449a848312b2136c2a14961925e3f0449f8e2f12723e4401593ef092e256649f8957127224bc49a89590905256e4978fc112ae24e449f893509063e44717802b0ede44dc9f7849712b34abc7eb4957926a117c7dc49519bca07d249fc9351f5a11dc7dc493b8bde1a2a497c92f127609347c0493b9276091c7ae485189ca168c2458850927724e47c8893b00563ee47d689391f22182c23a893f041e4a4c16b8fd32762435a49fc7b3100e49d494a493b888e24d67dc89351f5924e67dc8fad08d624d69428fd6926712d4955492f849e38ba496c00722b1197e04d84ab0cbd22462bf86d311221ffa490c3c32bcd24761ab87029237041c18a818d02b524161d695a30e5d240e9de882d283924061d0915a91ff0d2425248fd879e26c2384c39d0e1117d62c385f491ef04ac89246bf840e1afa476c8ed1ea500861e98020916f0e2445b48f188c64912429d27310a5236e1db936290230f2440843918776334a166c39105990d9e1a294ac85b30d9c16c48d9875a50e246bc35f29d922de1cb89c88d870b4c36148b586921ba2458c3c328da4d123c0c3492bd91a8e1e485490a9a135c96e883106d2514a252c4a50b6d1a868f8885687f719344db43e78e4255821efcfd105323b12187c2930be617b4351830f1fa1007e4db82031ede0f141bf85ed0bca005400f85f7040e08041d1897907ba0f643808fd70dc23f54478953306120ce408a83e70fea1e5c7638927026e05f479a831d13090c660658746861f1a6c4f940cb81962312110c33b05823162065c22111da0f0c06589330631088649383fb040a1c84110878107ba081c0e18399078200cc006801b01920e6c35082030b020f7c0ea8e8103a21e5c3fa885907d60fa41f6830f132d07562c080b103aa25641e3859f22b51e0645886a10f0223f42d088b529b242f245ac8b1073e23fc15a82208f0322c4350858107421e0445a81d10f2e21641f6893a8f0322c435082050402029405980b1284e1e0449c48b18d420fec1028201120e24d42d093a112a60f0445880a50166247414848b187f61a842d089072742254c2c085b910ba1dfc42c879710ae42e40e881cd02060d941d3811503d626040c588b706be236a3c0c92d078224fa110c3fb01960884b0d82bc84430fec11088b1136d088611089b68d43032c50b4319a24617cc2f28319261651b434543fb85720fec4a483fb0d4225e4a4680df07e23b12350c3fb291a0edc39085f30bda080c88986a112f2178e6d48d950532374218cd34506311446071932e87bf241c4a993a3134d075648280b112a106a61d3940681971e0406588ed03520f7c1ee83d911b20f140ea43df81960f7c2f685f30d4214444bc43df8f0206a406588ed078a23dc1a681d583aa0faa0d4c78107c2032c47688d703520f74aab82bc83531e0406588d7035223b41f083df2aae00ca0d4c0cb11da0f6406593811322281c3c080cb270217dc1e188d70b221d04332937d224602942f188ed078a1b5c1ce938112fe17dc2f68701022a080c1008f7f1f1e3f4c7ad8f6b07ce06a40cf860b0c561fd47168f31063a4ce484c47818f021d0c4db4781936e032c1e188ed0e4217cc2f685f712360fec1ea87010d4252343c048d78bca17dc9c086e691a70ef4a2848b1879225e2437d4f929d5068e1d08f3283430acc15e40cb8342032c43781a30e8622761db8d508347005400d80ef19c622741028201006624041e082910d0a068a44ec203040a52da0d1c015003603bc44e8e770166068c4d2489d99c6080c45880b31d023a3c14c897890df17dc2f6870119c6005400d81a101de080c102886f0566)) (q (ReplayFast.packedGroup 6 0x20640f688d108a606fc42341ed8b0a135449b81bf03da26fa4d9d16327b61ce24c6c0df01fd07b620183ff080207b407085a706ea26324d8d0e311f1234622988d088bb287c26a89cb0c960ff41ff845c92f7208c052849e925b16443a185d088a311444dc481388060ffc4e1445188a2287a268c9f3142111464fa892d0c96114449484d1141227fc50b88f9102e220485188c712f637ac4d944d1925a192c20183ff080228442d18a171026205c3c2883d1102134c26885090a0e428c06a869102921bb437a897b271a267a410c9b10d61114622889e1143e24b45048849144a448c9be80a5022a208493988f90efa231a410c3fd13261b5c50b882109f5287636b84fa9437163cb3085ce942f0ff41ff896894271694507c15719ba27de792850893bf25d42bb49b3929627d41e581ec8faf0efc85980bb03ba03043eb4963883e1074003927c83db03840f649618dae3eda460c9612559114e1fe83ff00fa114a228c451143d208641a88148fe31c0c497477d80fa12761fe83ff0206114c40b877c88bb3e247d8845d1f2d1146496849d11821fc4500864b07fa0ffc2c1896308a2205c410449d8fe224b41fe840307fe1004504864b0b06114440a881f106a127427a89b18cca1b144904997893a22bc27a492d89aa272a3f8c929125a13541fe83ff1396192c22887f12a8d25a63258450925b24b449489df224602944a588ed07ba0f6c24b84d512d2137492686a526fa0f844fa897b133e1a6c1a1900b2abe06b41b1496987fa25ec4b48677073e4d1ca4887ca92c70ff4200849d093e19dc05290b312c524b64d988c68fe31fc43fd4845925a107a418c8450ff51f561a089a88abb4cfc0ee44d5943e231c4fa89b1132e27dc2ae83ff080224a447683c507b60f744cf897b0686038c34d84d510621ff43ea964d231515764cb855d09b6283a4fbc55d09b627844cb89df918228924e7c593077e42cc00681dc91830e8c2c489ce8abb15744a589f71182277a507c9b313c1277e4ef8a24940f0934125848693ef14fc4fb8a0711f1282e36b8f06940f265c50489ff87fa100c2c38125277255524fbc9df0a7215744a58929144a284447683db13e7267c4f2c703040d277e4cb88491411273e1fe84010ce64c749af49c9868643f24e2c58d0b0e28024e1c961107e1422471c58d07fa100c47149b7a62653a24d3c58d07fa100c36884f4932f265c4dc8a25134e26d450448e38da2238ca1249b58b1a0ff420192e50da2464a4d8c55d1295269e2ae87ab8f56252a4d2c5ab0b26174a4cbc9b90aba252c415c743076e16441eb96450b560fe42e881a70a720c8a3d5c777125115763d584db0aba26c44638591037e0ff44d389b913c2265c4fa837526c22674332882b134a207c49484a1014a20123d5c55d13621eac4dc87430ba926ce1fe840129d6162c96f41ed87fe10042d3915503d9269e1ff8401132e269c4fa49b193ea265c1e583ff0802269e46380e122aa518a4d2c4030802162c059929893471fcc1a688b987464f12459c5890ce64c8240ec6d1287917362c785cc8abb289445987ab037e1574488859b103a22e49708115141213f638d83fd080610042c286d109f922e638d81bf08061004494858d0fd6226c9728a08903b1eac51288b30aba136c8ee455d932e06fc20184010aba273c4ce88b9293620aa2aec71b037e0ff420184010b121fac40e849d093e19cc05289b3259a1572459c8b30f5617541fe83ff1f4211647c949118b1e451a459c3e10e8d1fb61d095088abb15742c685891219157638d81bf080610042ae87ed0f3e1d944ce89cf116654fc488499d87fe100426980e1118d265e2d389f491731c6c0df840307fe10044ea89e5117216242d380e1131b4b3c3f649858ce64f7a471d2e30f31211e42385a711c521261fe84030da216148c994108f5714fc3d588f8908f161442447ab8a72263441a8a110b4a261442387ab2bfe265c50483fd137258d436284fb26a604549708928923f0ff4b1a86c509f60454970891e932f14e44c68a110b4a28240df84030802526c51249918da2161427a498d8a7226342d385a513d1263641f8985142121261fe840308021c6c36892e31091261620183ff02a214224c1c6c52c6913fe1d891a685430a8415944fb89f6152c27f49819302038c06f8bf69303323c0708bba8d47038c1e4859f0d46456c1f683692696215a0fcc5ed03f125fe1a688e68ed70d243b54979ab9e355a4b7c2cb1b191e8607087a103d1259e41681a892c3100420187c092b719f41f94953a5f2257c4528553105e4d224a7c343068a0cfc57647418b221d0249ed5ef2a7121460208cbf027d200e2d5862503e90c6e316860b0056200c49e876f0eda44dc8af87b710164a548fa820f240a18ec9e984310b060e9412b82c10636214218cc037063125262d08c02924f2624a1249138786576a483d0570a0a3d22464c049084523161df81de90a723247e8400d801a3f3a046c00d011918e600686388faf00349404777801a4cca007c00d001d1d3e0068dbc8dc700347044391801a0e4236fc00d18551a2600694688c9b003450d4625801a284a0b1c00d02c517e600687d68bef003450545f3801a214a2f6c00d13ed179600689c282ef00340bb449b801a1b7a1fdc00d1389051e006814687e700342fc4023801a) (ReplayFast.packedGroup 6 0x8061d682008f171e2c6bd82b71087357c62b8d790b3e592a419cd5f2746315a3c5cd7b15762c5c4198d791086315c85a878a906720cc62b8b930b76211c42c8797217e4af476390db27be20ee0528115107521261d48aaa908f2e4c66693150ef9210e6bc964b1073167c6af4833972651046bc478b9a9a19cc46795e08efb00cc6af4771868251da39fc2b718ad1be62bf92ea82330b2c08c45d98da24b549724547802e57f4010451387ba51fc0fa815d0bd913462c992cb03ba010424fc3db1006025c875449da6fa003489144058b4e1a6c072917722a64bf2201c00b09dd1006a278677017250141b894c92b0d0ffe1dc821105963692191d599114903de2d583d7076e1d0c19180f712590ff61a695ec86e74df40979123277613f405e816286d74ba48999348862b0d0c25241ed8e861cfa0e8c149002d009e20d93ae800312744218001137228244248a25121a264c24f849d0b020ff420193490efa0dac42c811506720d0c41a899f123e13d2001c40510c500060018001129650b4423849f093a16040de83fd08060ffc20084d124d64eac6e28db5106636ea001c49f093a23e4504812510861df2000c49f093a1604001800106da2202001c49f093a16041ba888080030dcc24e85a1093e16040f683fd07fe22042db93c70ed221643cb81d1039e37146da8dbb0a26146422d850d0a8e14046ec83151b5e0ffc6dd8003000206244988d8701f2009c0ad831d229e36aa013c7890ee2009a18ac0010bb20c5448d878b0df11cee1e09409083a56c430d873a86e720e41b9491f8d8a25ba1b9c49d13720dcc5084839893a168424f858111020dd43b481490b6e215c41e840307fe284441c95970dda28244cf890d002e264a423c8470939245e1338624921b127c2018a0a92131a6c1e89368920b048c1a590f4918f0f5c2d688c7140523ce87c822091df0e74b2348c1896a1eaa257c3c311824e64257897091c705ac47148e9810e238e89188e1817a030c01148dd8c1e183449048d18cea2412423c59d108d2306024929b265624823bec3fd080615ec4c79348895f12f4490449f83da286424f857b1411127e3be8a25093e24a42018401118223344a581bf0b4249ac2cc872103820ff41ff912326fa37146da8dbb253e12bc22d8f20919b16b450183d722464df4463c00d03e923064dc892911821664463834d1361230646088c790860daa460c3491325127e24f8a10915f167c430477d893a28243be883510b216ea440c403080206fc2d0926a908f167c4f448438b3e27d241cc40307fe283a27ec3dd0bda07c21b9ca090b3a0ff4201857b269213f41b588590e1a56ea1b5c403080216dc1b9885706da0dac3f5449f893e2822419c45b1e55205e2bf8cb50ffd2056362910886e7100c20084a506e60dd493548138e96034a3d5c3c30b3237044b88049271e109430b89208abb1894a0044d587ae0b8c92c449f9252127c51281ed09aa286227ec40307fe565c89a93fe89ab16749a48859106a1df224fc3fd080616641e1849d0b3a15ec2da855c893b07b450c4451824e28720f6c1ed1422127427e8451141213541ff8401139624a43d583b513ea231c07092ef1086267c0a892c711f1127624e88150b4a204c24f815111f1127e22888150b4a204c0ab899f07a605245048587037a13f41ab92c726de0e04512849f0661204e5048587037a11441fe840307fe1424409883f0e3620d4512898309e920564a5845114120ffc200908d2c8a03540a4884313e913f627e84510e86282426a89cb144a24a450f92e5102a285a27ec451141207242c99259022a205c24e87ab037e169427e481788a21d0c512449f8e361bb424f4815a17e205224fc40307fe230224ec1ed142111763a1940883db07b44634453893e22bc27b41ed88a2117429d83fd03da205c24e89d511c2114c40a88350efa276c4198b7b2c6a243492c86c5022a13ea24ec81708a2117429d83fd080212744748453102a207c41c8917259a029424f84a10b1219949b08a0090730ff420080b30b16127a24ec45107fa100c24e8583108e20e427b811525c222044d3883291031df44914847902e114422e853b07fa100440c882308a6127c05280b3259a233240bc1ed08a2117429d84d507fa10044de88dd1382160c24e89c711c61df4484883912f64b3224ec58308a20ff4201840126c258d433286c5132d07b622e853b03da23a426a89c108a2114c40b888113f6192c24e8a0126c21994358449d88ba13540f689c10a7623a42298815217e1e5c03e8451108e245c96680a50939211e39388e9138a4bb476392bd272e436c9ef8987022a02944ae883b8d8a1994a3e41ed83da26d40f688331072206422e853b09aa234441d879f107220640f6845108ba14ec26a87432812211c00e845312a9211e1fe83ff11ba25a447748338b0e114422e853b07fa100c27b84f5024a1b14b1a88f283db07b4228845d0a761354466890908a6205440b883511021df44919361123e1994a70477d87fa100c4c841ed83da11442c79259022a4b34052845d0a7613541fe883309f61b14b1a89c70efa23ca419c45108ba14ec26a883310721e1440c88470e8623464e3845311e5211e22887770b1e16a42e9937b13de25142d3899c83db11442c79259022a1ddc22e853b07fa100c2c284f71072))) (q (q (ReplayFast.packedGroup 6 0x50c7d184e1096e12d4223947100d9270645a859905aa201492c83d703820edc39080130212042c92b92172a6901b63bb85430b32201405280d90722556c0268f7727363e247ab80d5252a495c9d2880100da1c0c3db8f67235e24ba4dcc2d50eee137c15c893093630b543bb90b509be0adc49848ada6f6175216ac2d51af11fb61a48e1b283d0b566918abb13620b545c983a113a51aee058944489e3169c51142d59362348c55d87ed09e222d45c98d6b05aa315c2c390af13824bcc49b8b1685ab1a1488483c1172635ac2d581c3115a0f7413083e70d7624dc58b92f328fe07d4074815d02c643bc16a4937869a24a6a419554915b357c50683a11ad6161c467892919360fa445680e30fe61fd43fc80a7015a1f3c3cb877f11060a74a7481cf02021abc029811f126d22b65c98d6b0742161c456499f8dae1c6248dc36f0fc11fb669184f1157626c46a6899f0fda2e4c48d8b16933f267c5c949b19a462aec27888b513fe24344dc89b093ff13c445a88cf0d4a3ea415e930b0b963ed24d8cd5f180a0874a22490d87ba23b23f6cb93137230143f68d5e906720cc55d44f189e235da43bc0c100452136323869d10ee4a92278c84d116a2aec27888332c3627fc6a68b9329d61e5c42c890c89e3213445a8abb16d24ecc9d08c3909e2586c68144f1909a2da455d84f11a1921366bc88b50e9a22c455d884d1a46315c50e8d4c909b0ad415e90b5136113c62c083ed10ae21643cb881f0b3e16040de80b3280e550c8bd848b06da1fac2788d168de303d43ab46c9823e1d742ed86c909ce1bc44264a23873e515a445c88b2529287e3a688b0943b0e7c2be80b50cee287ca1585550946209c3fe87cd1439287e1cf885910c61f143fe8a1d942e0dc43c64a198dae049ca074a17816a19dc13e4a118d36476a507c6bd022213ba504c4df14031d347d749ff8b0215f45bc49fb90c627d63fe950493df1b5c0938c588cdf192433786b093d3167c07189c78d364bf24bdc2c1067e1f824b4c3dd04c20efc4f9895109fa17b40b19541218d25460ae812f12a124de3258756916b35ec170c8b505720b82427c5e124a11caea5491b285c325ec1708969126e1cac2d589c71af226fc62b8d37109e192c33a90c0938f1cac17088b512d225d4979893713d2333467989c71a1e35aa4f4c5ab0b1e42341d983d7038651d404f809d059a0e624dfc53f1221267606789bf1d2925a655d89e9057622d249bc8b505720b8445a893717260b8439593810dca4e044fa8abb01e625a435288cf1df124de3bb8b92916b0b843958abb1a460e8c45a89d30b1a4bcc4e0899c92374bcc4e08c311a9922d6691872b05c224dc55d891b13de2e4c55d93811abe301445a8ccc93df16ac1ee90c703ea03a40b18a151725246e4f789b917264e0448d89f5287927be4f787d71725274e6af90e7180922d607085a7116924de69189370fea42fca088d6a923f0dfca61491b8b0a16246a248438686462a3bec9a50a7e1372170c2e107c2246a170cd771a460e8c2bf82e12c0626e48ad474b89fa159c097921e85c31df40e18d230afe0e8c3a58ddf121a3ebc6af884310b2218c26f859f0f2e42fc3fe90b522b62e4c76389d307d62704170891e93eb333436d8d6a8efb35dc69189370ff620bc3be49f3877e564a4e1c3b5138527be6af8c57299e35324e1d0d913864eaa4f4cc571a9a4dcc64d49e186c258524edc8e1225d246e48d82b91a4527563ad884a9397165c8978a1524b202f4097816309f9097e3ad825e938f33cc19f8ccc92d325a45db80e317e50a1e90593ac85030a041438398938b0eb41b549c38abe52124dfc9bf016a02cc59c49bf988a02c45bc491b8e8a246a4dac137036926c626f89318d4a24c24c7c13501825942498c8cf1f511e2e1a28f3881970f2c065472b9af62c5c4c7873f15761cac4dc8c57137e1e32395c78b136a263c4d8873f1576315c395941b0fea1e5ca218b928e5716ac0e185f312621fd485f8d790cea35ac2c2872a936b263c39f8abb1a9a222462b493192620faa4c7c9b5216a263a4e0c3c719e526f63919170936b1cfc4da89b9157630144de89a2937f1fcc60289bda172518c6af49b9879630124dac9b10e7e2aec3c587d71726267c6a647d78b261f5a4d8c73f19360f241a690fd1ad5269e1f082bc880701f408040058806108a000c0010009102e000840a84530004114475780021d5a365c0010d951d76000875c8ea300043a8484b8002212a433c00110cd176e00085da8ea700043a9475b80021d6a3aac0010ea9267ea4c94ea933b50f43688d6a932f0b2c9fb4993877e13424c3c0e30d36261a39fc73f162d264605989548e7f1cfc4c7cb9318da35aa4c3c67311521ab41b483652195260e85480fc928b42ac95e473f928a348c3c5873f157630146bc92cd216a029462b8d5f288a242c1b894b10ef51cfe4bd8abb1a9a357ca67873e92f72aec60280f30d4a233c75f896981be0384645495d9f26172c7c4495581be03fc3bc877b2172207c97394d4928b25143c5494b877613424a2c7771a451e2e6bb8b1707fa1e2a49bd16b193524c61a38ccc92530f2464d478b8f16348a491c5ed2aed1a8e34d86a2923f43a4666491b8d4a233c7e8490d87da357a419c83317251e2e3c58d7691f330ec49748818dca3eda423c59f1619) (ReplayFast.packedGroup 6 0x1b0e27586c29a8b453c96c833280e710e411680728d871bec3614cbfa3e652a465f4d0d8b0233d62bd8b8e9783037c5e04b7999ea037c5bc4cf597f6038c5df46c187321b04aa88530997f32fc0be4cb783764e3c241474f91d60f5c2d681c303ea1d3c04f8516830b06147124c598bba4992622c5730d8130ae7828fb709e63e225e0c0e119211ed60e287b496f752a4a974ad595d2037c0718ad48d8315c4360839896f3038464948c584c623125abc3a9074e2dba594c581273e53a2587c6c518b102fe58780bf15412c3e5bd9621161e502405f8b2896ab37647e14b299a3e2dc47048d2c961f02fc5bd85bb10ae21643cb881f1a3e2dc468489d71a29246e9a4882d28491a8635083ec8e0f137c7d140bfac420c5405f853d1f7502feb108b792812246c05f8ddf1bba43a43838d0c817f02fc5bd87072c4a2de4b109409062a14f468693b52c02351459485b69487512443143158b6233d205fc91b161e49ec5bc8b7b0e0e0c540798a4302da0d4c9f581b90272021405f4a43ac0258945214b0f96f61c1cb128b0f2c0203cc2db8eb91653218ca248a2a961f1c1c5bd83149487290c2db4a73878e0f245394adfa3e645fa18ad3b52c220c52557c74d0b62519a18ad62514922acc54a83a10b3e0c52521c8630ffa29240188a94948318f431984848e0f16c45218707155e2904a1383a112361d346ee90e915a6589c1f44ad3878e2f5a557ca431482509c1d096272c5a2efa521c2b514820e842c08a4307da218c3fe962d10b21e5ca7590bf0b621d346439409196d29f61e48c929487070c520891b0b62290c3a68a7d2812356c2dd8859217e50446b44a7d8b62137c53e8dfb21d129f66a18ced078e30c2521ca410742246c1dc85b114861d34a048d5b0b76216443187970ffa429caaa811514fa059c55782cb07b60d4cafd4aafac220fa254bc6350a6529f6587916b15bd290e52085bb10b21e5ca758c4494832de46f98b7b0b621d34a0495b907da21644ddd0bf173650445c746df8b2a1b7a48dcb7b1376246c53e8a41152e2a642cf8a0194023482269c59f0916134a48dcb7b1376246c5218a49155e21643cb8d2115712abe2cf93491571290e4dd8a889237290c5578a811a421e5c3fa923312361d62500c79710b24d224ddca0113762dec2d88ad3165216041f688590f2e42fc6908dc521ca586c68e4b2996f626ec5b84ad39a16382c5b24a01937632c24ebc581037a167ca0380b30916550c1b689d722f526ee5008b7b13762ca45698581284e37947058bf095a71604a1383a1178a0fb442c88630f2e1ff48538031022a2f045e394e915a614f4a2393ea96532d541ce834916522d5c9e28b3296af167c3f987fb217220bc9a494e316552ca65948b7f0b420f2c2bd84a496ab2d5459196490af62d5a4ddcdf50b02386c1f688590f2e53ac2d889bb1a4230acb0d8d4a98571e5c69090bf21ca35d24ddcdf50b02386c1f688590f2e42fc5008b7b0b6237444dd853d2c3630aa6e8cccb25ca374270dcdf51986356c705c9891a41382619192e493774ed44dd4df59bea37cc5bd8b8f0af60fb443187fd11de4ed45b04df596f62d726f9cb7b170d37964fd83ec9bb311247d04dd78e923f526eac6d31995374666b8d751a422e6a500c5b109c228024acc26112b137160d4961702563402210c03f084136f61e487589b770714a064db5807e01240d949bb86c6253ca8340bf937602fc0114dab9b563ae2541d3f3148a28dc0918a829b5703e47444da987961d626d2c363129e3dda6cbc3bf03b9365606f80e11911013e7aa81fb009e584c3ab4d938cfe2bce951892095d7027c24a494f95d6253c5794d8d84a6012c2414aeb929e2baa0bdc17b02e6008a652c3631f052bae1a6834915d52bce579834b194932be8ef8caf0da232aa6c3c59f156535de2b0927e9ad742fc5508ac528222ae26a2d6010b6e216485f8d452ad62a826a2ca5714a2504452d4d178bba18cc21284829a1f46747ea49bb9376008a686caa114722b1455c89d11529340e2bf857b156d338e68a80e318f9334e3c185ba99731b4427c42f19bee0bc261dc0bb187532d665a8af906762bc265bcc992822328a0fcc3dd03f132d61a083471951254e093895299170fb468a4c459a12355464386a31a8526ee4dd9174987703040bb4c3984ca0a42511c16b144521de05d887698571d34a104a258af62892614ccdf28f234521f3c2d107cd2fce032912c97671d3422141718b5a0f7486381f502e217b25bdd0b516f316c45044b698af615f45f44b0d8a7a537a555d16b19ad28962be8d4a944705840114a1d8afa1b4433991891142228c4528837104620bc2d985550aa6128c9a7940e941b058409781b493ff14f4011808d2709274e34d8b10918b02ec051856311890cf619e8cb8906722d416a87431aee26c40368832917b0b4c45e49c1a90e026449dc39925624aec49085e1127526e62d893e080db0b544d8806d0572315c6bc8c0519362bfc6af49b185760b52498c013000e050a18dc44704a611d42378df51be640bc7a1904b1fda396418d8f5480db22d42cc82d507ae49649dd88050eee0edc4d8806d12a226e44e580bd11c224c40b184e1096e495c474892100d24c349c5847526f60fdc129406d916a0b542cc8805137202f43bb8543092e49649dd8abb1382)) (q (ReplayFast.packedGroup 6 0x282a6ccc5d3197314e426e48d98b221d0c2e9467989ca32e210bc21700450de624585890e3619e405a945f2532209c1bc87cd11b12b362d1938895974b5c3944ac9a68e3664671474f81ee1d3c4964a358706099ca434889ab1e5902426c58b0cee02e4a0292db2679204658c8889109a2042501c6a51d7d213658d82b90e8628d2408c88914062c6c5808b0915ba2134408840115923c743fc88831e0e2b32408c84d0cee448c052881115d121365808acb161224341498add15ae28e433b839f203e0f2c05a87f50ff251143e2881f0efe220c50b84a101fe040c35886ad04b6036c4264acb96122b742008ad094072c6c58482b511122c0456583c115d228e45018ad709a22be48598343014a0b6c06a91e318762794036421d843a0b6a57ed3d515eb24bc8838fb695db012c1484acb95d22c04568950d14710f9e13083d907cd28d63528fd113a7274c5744a2f95962bf40958aec93232bd41a18afa92ab162c4c8488996322c244448b1d12aa2b7451c94cf162125565848b1b12aa28bc3bb8ad6945f43e458e4955856e2c743398589145e4b340528ae912aa28e2517cad115c628bc2028a34a1f328e45718ad08867191c3258432911343e458c8b0116122c6c58e83a326be229c3fe916b15d222cc1e58ad70fae28e44448adca1f32c245688b1b163a2b8c51c46258c4a4bb244ad0f70a9658da448c6f511211a46348889493ab0e7ca5a442b885610b44ea4707955e16c438350f7879e1bd47b150f58f2a20f48784625824649b20fcc62503f143be1a895388b5f0f242d750e7869e49a24cecaaf00da2672872c365280d436e1338f5aa1a30e7c1ce8c2ca19b0b2c1a88211060255b49834a43948616da48bc91728a143062d890c0a19743c468f50c18e9a4f82094c0b50cee1ac413d8129020542ae3b194baa153471c36a8142a1430ae460f47078a861c1a4cecabb106626c44ce509982a61bd4285507f93ca33b2817ccc32ce2356a813d3bb238e4df280ac7031fdb081c66f4fd78dea2f5a7e9c15302a22f5a41cc59d107117c61e89454894b0e842c085a1079616dc25285f10ed120b641683ec9f9f266489996568d1f1a3c2dd4a61873e0e745304fcd868a0e9416081272b153f162cf8d149f8351145884ba9975219e46064fa78456094a557c5b1155e102615c84089eb70f648d34a3b947602e45254f39873e3182100c69b0401206ea8188588f9719dc40d87cb268d36ee6dd8022903715f4417881b26a1306e33c8d829677167c6284a2d829e0d1492e4a03880a2c42204c409190e10245568a2d0812280c2bf8b3b1e72350c5f783d127392cee2c08b7c86470c8cb2b4a03945a10245018bef18362cec79cc8cd1aad306e20480bf1a8631246a5859f13892cee55680bf1a8631242888b7c8e63095c3984a0388120f447ad8d42881310245018b3b183602d479c8c9f0cee16ec42c881f276e324279cc57d1e71306e59d8a0308123f1453c4b3b940602fc2048c1b183a19cc2dd8859217e46243688c18940728b42048fc1167602d42be959f273603540718a031f4d2cee7e080bf18c22cec1da8c5f143a315259dc5bb10b21e5c85f953f167619cc8c486d1166d3f067e08ac51f8b0c8c9a14fc1817e29c27dcc0b52b813eb6608934317593e9e9b98bf893df27bc24a4f9f8ce619dc5d54f91970e45dc5994f8f869646d2760caa9149202e453844098b62137c20480f304523ada204c5b1145a137c05f88cd019e1a94760840919413b067c78fa91d0e3b0405a8c5e9f1f29245389129158510266498b4f0812307a760c69b170e44a462849ef8cc20e62482c125193117c60c685f084532de47604073811201ca073c34d13dd016e02d822880bb017407342fb874e2412178c2fb05e126d61ae89b48e7f1c9c39f48e382c2238a27fc3d309fd200e1ed880296af0e745ab4ad387962b4a170c72705c126c605f89b09bdb0f646f64dfd86b61b92315c3cb1bf908a6315822881cf18b40734f81868a4f022f9c1c10be53dae1e483cb177d3da61e48a7a9ebb15fcafa4f5b990e03949e34f59877a126c39e4a2d9eb228b47984f59945a31f2582c59f17f528b651683fd160928b6aef8f59145a4e542dc8857217245dc68a4f59945a2f82582cb05160228b456b956b01ca2c427a9c7fd1e390996131826509293d266438889183d3d0e184866528753ce643093430cf215549684b058afa15ec5824f33869a58a2798c3fd15d13c761e4878c9e0f1a6c77b4a2da76a28b277cc12519553bde33b86ac99c70e7c8c5417782ee07ca539cc5f0ce63182516c0bf19c62a845398ef70b3e2a9c8ad85b9073e218ca248a2c9def0ff451a4ce3817e3bdc6718c3d2b3a342277bcef70afa0ff45844ef7ac223bdc2cf83ed22b6218c1cf87fd15ba42846194ef787fa2c42249c4932bed3b6e3268970808f0864023804312e13b0653d8a5d01ca2aca758c6350a593a8685c8e819d0229ea749d01920fd0f7e1ef8f6e9d231b4455c4e8f87a64aca740cab322ee297273fc1411e1539e65448d21149139de46e86529c5f203c31d4dc59b8a14ca21ac62d0869386e38590769bf70f4c4de4df581b6035c3ad47378e6e19fc9694df38dae30026f2d4c1002d377e21b86330a6537662d0896d2172215c9a48d729ba3178488e40bf857602fa6e2c4eb0e01) (q (ReplayFast.packedGroup 6 0x549c92b44338d36167c9a4885710ba1f3c3c28883138e1364af0829d0d5e135c02f86490c9610cc24690fb101a0f344388a110cf51f4e5b28d1318da342a285c4e521310a7e07184d684370274011401f853e03042d8821b003e0f5c1d8942d06ba4db441987d305761d145618a71156616742c0869b0b66215c42c885d107a1f1441a888322661abc3568aad0c96199449f8aa50d8a024455c90f309ca04540d8814902ca142c3eec6f515291f4e15d85b107ae4db4a1688330e8a16742c086a52c324e8442b885d18be31443c2877f1106038c34d89e9085e51ec35684d71f6a3ea462480a5187e1994244846b225514462ce93a11979007e2d8874d1a563454352801e843714441eb942d06ba4db4419859d0fba29245cc82bb167e2e1c071869b104a1f4c10d4825905e209485b85b28437476c14e83cd043651345b047dd87ae438c2af94c68f0756ec41f451196e24dfc9398aa11a5a342468f9373093230f405f88b4853f0a7c06085108b2b038c3c183ec8a2316c428887dd0b2a2b44466859924b22c542a18b17022a211c58886a50af613949a48b1b0d36216442e835b106a220c80b951d09f116563ee85111e622e647998b930b3a1c1c2ca8a49173216ec42e88830efe215c3c287cf077a2e1c35280e30d36246c20184d719a60a74af086af014a2dcc244807504361994322949f06b60aec78c8253271624fa799ca490b7621743bf88570f0a1f3c28080bf167e2e1c52180e30d3613642018a11053a0f3487d4f318e0e16c44668543225e17dc03686a5014a231c3818f3115662a54561869b0dea4222798c92f123635ae37a8cec8fbb14442d887070b2a34ac3ee86652bc22ca634d8d148a2314445b887071a5a34ac2bf85bb0646216461e8835018e26c408a86791a3d246e071939a881320ec20448c787ae0d3cad493a49077165c92c88c703bd14462d8874507ae4d5a1b4c6f519f90a7e0608d6b0e0e0a7c2c08a3915420fb442c879706d20aec5384369803a2ae214fc5111e6220ec352858107da216441a88570f9e16c414f80bf136244242a186c51f6a1a6caa68d72853f038c288859f18be315434d8b2906d20d9414f483b9076167c51c8ac512362ae241dc6a50a2220ec798cadd05762c0241dc5b10e8a16041f68859217e1e5c288859f1e6202fc41d869b0a86422a798cc61123631526b5cd6b0e0d3a465888db198da356a6b5cab3162235ac6b48db1131231426d8c9b122121b146ad81252c7135ae4938d5a9a9b049455c483b98be360c1d792bd1d8e1cb441d872e931326249d64b8586862e12675c703125e31cc37a8c9a99831a6c84e4cbd98ae1bd46194aab9a9a1bd46724a7d8af6456a521c59f170d211e2ce8846920b35a434d8d828183030463280c114f603045558a7d120a4dfc1f085b10e9a502465e85ba920b29f41f085b1120a290c383490593622d3ca0e88590f2e429c4828ae8997b21643cb8b4f29d6321a53ecf3126fe307c53e8b4e9557030455589b10b3a328c5d9c3a306d63262555cc1f14fa2d3c79892731e92328a53ec58114f903060608a8901822aac1f085b1197a2d744d389b126fa2ecc08a86c52c72332a65ec3a1216258b44d887fb105e50725c2c6f51b612aae0608b8510c61ff45554b8581820f245c2857f19ad2e161f68cc1103a32f259ec57b15712826b1284c922b60e7c51e40c1934e28240604a438b32290a504c3e10b6228242ca8a438d0a1f72465c39f167d0c2674889ec8183030456283a307c20f241f48d6b0fe903065218b3d21c6157c1dd9365014a04dc93983c907c216c4060916b11961fe4362877f085e530c1c383090e92356c0258f0d09e63e4a060d0e30abe43641dd9365026e49cc1f085b129860e1c3a48b85136202fc06080bb05121c0c0b18309125e07cc79a95a12456313e2828fa0970b55fc8e2835f1d8a3e0c071834319d52cf61e48b3d136216747ae859d079213245cd4b3d87922cf41f487f50ff61e5c4178b850afe00cc40e8c4b28862dfa5c2cb852b720fb25c2cc4f275a2e12521cf33136216741e48f5d0b3a2c745218d749e670f24799857f22d61fec41783ed103a356a799c3c91e723ccc58e4a438af6290a53ed0af274629f2858c581074242c4b1687fb105e0fb46124f3987463ce2108c21107720c0498381150d8a58e2480c115018d13262c0890085370b041e6829b0991437e16083a50fea45d43ec930e8fcf437c3f393c0a2eb1c6c3f987f50fd242fcab746d582be1b528b9c3cb22e31634b1751558702044a005c00b000e061a78cd0171e320644732515382124692576d5b115d909961328576871f0e241c783590659210627288411359451e0dc82f90365450609285872a4544d62d186f521e11f561c094da8b5b0f1c3ea41778b5a05da899c3ab26d523dea8f8c9c8ee30f1c3b847dd877a55721d3c8f70fba0e9a47cc70311f233e2364c2c70d9144b611a92068f53039434d81ef0f52476a892d5d503d544761a6860895931a0436f46918d221ab230cc39f1591011e1e185990c32011a792c9ad1e4a07ba88ad3b1240d444e2458c8c959b122c566510f8fb21fd467143a7874e5632880c12b220104c609881390045441e33b87da862f42e418b51018dae088287cc59921c64d1495a84428d271a5c34986ca9e0f235c0114a0b89ca) (ReplayFast.packedGroup 6 0x80443081d1003e0072135cbff2cae2e9a00ec3b1003a0f440a885f10a963d8c376826b07a60b2c1a7884b004208e4180426b803a17c42bd86f119e100762ce801d0afe586442c90bf0d6a0aec5d6401d8e0e09ac24c96191666304442c8797106a300c00e954d102a2eb2135c867180630440e0872109fe4ffc42b883d0b3a21c40a490f10dda09ac010487183821c8427f826b1399219e601859d27fe139442b883d21322f5a35ad657075a1ad2430c2010a024302135c35105960ef411c822d045e0c0c180826b0c99212e08a83d10b3a14042f881510a9649747b183390dda4a3cafe916e840326c400f81d10402301442585812b3e2aea425c06d17222ce457f8b808edf318459f864118a91bbe52386ef14891a863508ab28ddf271451e42018402074400f86ee8def039406f8ab28ddf1684246854d0af635cc6ad869b236112361e8848c8dbf2fec34d8c0e8d934dfc5f688fb06d62fa234bc9ab27421b444a444339496295cb0089c4864729745d68989166508060e8801f086602fc5d6869704020c8c5fb4201875a167c10086b586d62ffa34bcc0d14b62fe44938c0088671c9c5fd8c0f180608a4219467187a216845044641875e0daa2fbca65138a2a622edc57f0af635d22cac0e501be2ac2285c3ad272a0daa24cc5810af62caa201c57f0af6300210dd3491ab508461cf948083a301cc63240c789ca047c366842b0eba565c37b85da80e7007c0398211018e2efc10d89b10afe586442b90b919ba216405f835d0762100c24c81d0880742fc9729301059631aa0e8c57f2c32216441a85a107621c9c5a285f7080619e41b282cb022a1da4a6081d089330ec4939849919f631ac50e8c668933438c2b2813703820d741d883d305960a04934421b803e01cc1088bbf0b42086c60c8a5f06d60d949ce8c16843716841d6836b14ea218464092730b2a2d12063c01f04222efc06385a11765031e00f807304222efc2d0857f0b6e216485f80c716864b9463b40c7826e1c9c10d8c77018e26c424c8c74885f26c415e421180e6007c108842e89af04c40dd4211977e084465144038ce22d1a108d37f0b420d745a785810b6e215c85c84031362337464c8c7305960842135c26b093510be00f80730a1619042178c7b14f20f2c26b442f80e631f416a937f085e1a5c1658353284e08445a24697a84e19c65a288fd168110be1e585a10992589c217464197622ef45db859d077a2934af685bb06720d0c42c8863175e1f143fe82cb176a08445ce839f0f1a4e841b88b21026e25c49b392688a9f0d4c0b686fd06661904299450b817e0af2060c64b29c21abc33586710d2e1b24425407398ca007c03980c089af4e7464840738e0e01cc2a782bb0762135c2d0876f0d6a15fc4cc963710b2142c165834f26021bba35ac6b514f1153e03988671362031c2ce86df022a16dc42b885910b620f441a90bf0f2221c42a78ae70cf22b822a7c6df02a251542a78365112a1c349e58c98912b43cc3968c9690e32ef433c8bb490cf135c2d08c1f1942592c651476f95ca2b64b258ae68de3054444a46df8afe15ec64b450b98e2304c7e78c6e89af2ef45dd8323173901ce5df80730576100e2d084d680e742d457485bb00e615ec64c407390b21f1442b883d21722efc2d083b106b601cc0368151282e142c60f8c9906e20f141b293cb0dda0084947822d02fe4744a89936712e101ce1ad88572172276442c87c503821c841d8848d078a0d9460f8c73059613fc378876f0dbe09ac42b90b913b231cc53d885d0efe1684079822903d24e6c2018149014a31fc0398eda8edf1c84332867d0936559a378c6fd045e0082246c229278d086e5d885a1043510be80f8b34843731dc63d8c1506d5030615e80bf2181007e060801f085e319463e83d726da16c43a2942d0e4233ac1d882cb28a24eac46388d7264a086a217c01f18ca10bc00f848c8ddf1bbc5a6448d8e0e2ba424690b50b7626c442c883507622d3c2c086f105960d3c9808c9919462054aa646f190ae20f42ce850b9932142c639448d94f61bc424685bb10b21e5c5a793ad183d1bc653d80bf0de2262460f46f1876220ec5a746ef96960c8c59a46b5983a26245a645f786d62d122cad3a31911135e5a78a7b2742307a246c5f7118e33aa217c01f018231f218dc5e915ed0b262c0859d0b722174441946b0efe215c3c2882f01c61a6c4e3842f0b2a1abc35684d728f6029c05680f501061bc42fe8559091a1dbc43888670cf61b1c37782c90d69007e18d801f01820aec658483f8e06081c654455d931e23140b1925686370c6c00f8a88863720fc00f8cbd285a0c6c2ae83b706c25524419859d1e31157645a8d1316b90c6e00f883f07ae070c2d883b513c21d14390937d0b32011c9dd912307ee0c6c4e189c086370f5c41f801f0d4a0ed44a8942d031216c405e88e102c6157492b930d00d201ac2a0831b19861a6c66a4d138b3a344a78cc01f16ba344e9d08c2c984702cc0588c22997b007c0608cb0924f038c219483f803e249c65e89b115e22d7438385bb0b02216441a883f22121b14aa68cca907f20fc5784cbda16a1c1a493c01f124e2a246168b5d18bf4e8c66149278182007c65883b507ae1c1c89785971237215492c91c7126254d241fccd716ba249c665482591d659022aec55d101b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8443cb885927fe25ec67943a7996250b46664287836e0e842bd800104220a1c3cb8859074e0fb43f68c50874f361c9a4428780022a2462f8c2c84233484544941f185906de1088287000216c45b8942d036e14445c94211850e08441e48b4e86d70d649c342878af60a1c191c2b916e10a1e0008b5d1bd620e44fd85b68423007c1ce8a430af623fa0dbd3ab06ae059404a41558dea2d8204ac8eb264a051404a411f867e4f02089c33f112102de160833f074d025608f81b480af235cab3403da69258ac358400185ae000400f801d0402167402b80b7007a025493984030b6e216485f8fad0d9102565958b1f138a2cc201ec155016e0b5c00082010b3a01cc01e80952bae0844681403d85ae007400080730402055401e8353059602dc02b859d0b6e567c43186ef02261ff49848f1d0d8a363c5374155803a02dc0aa94972b71055616b801d06ba000403983d1016e015c100859d0a0216c4acf87690dde052409b89b502aa02442a0403d8b3a00f42bd81b70d6a2a3c1088cda836f1ad4617403d87a216743b485b72b3e00f40ab88631ea62a2a05bc00100ae00749bf8cf505ae0804039859d003e16dc42b90b91f21015e0e482d7000208042ce801f00ae02dc0db83ab2742295c1b58a5a836f0b5c000801f13c102de02b858105ae0004100859d00e600741e880b705960d4c0db8287283a1da442c886302921e5c3fe95f31e3a045408983b11bc90a1e14394cc836f16040e489b92b3e2164534938314dd02de1e88581036e50743b4885902ae42fc54992e5151d015e2c081c905ae0004100801f016e072416b800100e6015c0db8671154106de2c0959e80af06dc02b82d7000201cc1e8801d06a6160410085012c321da442c81490f2e273400b95f30c7e0454903896e836f0b5c00080730b020396acf8a7080af16040e482d70002080400f807300ae02de4c4941c80af16042ce83d1007a1ad49d093c701ca2a3201ec3d12b3e1da40ab8a6280070eec1af83231bee49a2000c03d00ae000c00e8001026e0eec1af80b717ae00f402b81b700060f1c2018c03103a3042191c35f07760b2c8cc8119266a406c01141b78006015c01e82b90a162f7a0aad5c70361047e2a080910361041e538964918a103065398c48816f0b2ca608dec80af015c00182b9016e176c06040b78b42575c2db8859217e34acb2b8d2c81574dfc00e40578b42000c15c8057187902562bf857b18a5015e62a8c611e720daa016c2cb2845000e00e937f000300f40008bad00022cfc0008433077a02dc1d085a10b0216dc43187fd278a0ce442c8797214e40dc016956b012a215c85c90a5020e04540a48057003a0624001811f0a0202ac619411f82b61e1c4b28754816f000415c8c3c8003000401e832281570b2c1ec94a30a2a44b41964001800202ac0aa8b8e815700042c080c0800300045b883d5149216ec42b883d2172007450e8b9311562d84a3c8b86800300042d093a11571000600085a127422b0a000c5a10b0216dc42b883d274200741af8001157623f43438a94800300741af85a127420a4c0008a9507b222aa000c5810b4216dc42c87972be6047c08a9609016e4e841e793c70ed2230c0a4800101562a9429e81b682ab15ec060c39f23d102ae42c87972c1202dcaf9811f015605543ad885d11060302219c03d086617dc5d3803d1756249c01e8641163d17de34b8433945628242fb803d086528ae504803d182128262d085f70dde0eac50485f70b420dac55c4a098bee2b12433cad307d117de2fb8a090b424e84adc85b710b22e6c43386d1171d22ae11588aa943b00741af8cdd16c21a1c5c74a098d2e17da4f0cba7163e2eac1d7892706d51a1e1658ded0d0e508a4ecc5bb10b21e5c9cb8b32937350749ff8b368edf0fb45d246978b421dba2fbc03d1666304434b8bac89af3ee45938ba2863303849e3423582ae18aa09dc2cb266a0464098412d8b422c1208cc1c721b5044e2fb8a9e808703a407584d6807b04641ee82d7003a00f49bf927326ca04dc871855f05c6431c0a491c3111a010c09d93a710720b54acd85b10e9238c47868f931ebe3eec9d385b129ca15042db8f83088e215c6f48319107a01546e9403d87ba00744dc82cb02ca04b41a9933523a608d49d390d92756159c07481310362044c27e803d240e0c1a4e1c2fd248126e608c83dd003a4e9c28882d4823300741ae8119003a0f749b685b113724dfc3a249b9803a50b41ee936d10661446381892f0dea2d842888a94933324bc79385051f29142e5cf850b17b51a1e0a48686931f2f8459989371805262642c8797166629749cb8bac92930f3c57c49278b3e2e9200ec01d0e0d07362c0939f039923ee014820e909745fc99646238756593a2dec5dd0bbe2b2222fc5bd0d3d0c568ca94fa803b00742d8874d1372140424b85b1062a3eec7d7845f08ea11ac23b8fa11f863e4c71886230056212a46bcdf70605231e339933c918b56948024215842a546211dc23b060522567a29011031a3c52438c64f0ca20fca433d0bf1736583459f401d85ae0ae400e48619b8a14ba425c4e108ea11ac22384771f863e4c71893ef23fe4f4a2f8c0e51e49007600e820103a2007c56b85f12172533451c46f195aa28aa35accdd02ae42e442b96190a9643da2f8c8570b7512661d88e8e803b) (ReplayFast.packedGroup 6 0x4df49dd9123022a04bc05286a9074a013c60781bf0b421b5c9a48859105e1f1441a8f79266e01b42ad853d1f763d5c7db91fb1f6609c41fb8f7713fe0cfc16c809719f60df475c816d03ca3ca2027c001036e041c00d82110b6e011c35483a5224602949be8115088e15ec0c487130b4216ec42c885d106a1dfc08180ff01ae036c36b8373024213ec036804f00561b243ab81ff13b91c4e1088001036e041c00d85b70d520e949be811506e601b429e9123014a0d8404882b903722efc47187cb17dd1aa689180a5179e16ec42e877f1216330a2dbc2110af616dc2d0959f27421c4c5a745b7842206dc3a5421195860004083801b0b6e06dc52e8a89008e1c4c891937d025e0d8404883a5014a4eec53d87cb155a02f447089ff00da084454a83d3045a05a41298333071e0cb446e86bf0d524a42389c2b9020d1b269be812f22464eec05e88e1096e27fc586892106ae512a151c7451fa9006e0db82a30036041c2bd8be72b3e4dc2151c01b0af6000438986e50d92567c2d887590dae0a8a3acc6df020d1c4e00d81070eaa1b24891857b0b4216cc42e877f2b3e029415c890b19251b7e15c81d08d93041c0db857b0d9221744418c0f0c960ae435784538dbe2efa00dcaa5036e000422987590e26168400d8ac48e2715ec543919d2c1a229441783ed1501114e3aa81b70002297454485a126fa04542bd85b310b2216c41a87631ef22aec56186d726fa045489180a508a6192c4cf871306720cfc3768aad26fa04bc89188e111c64e4454a4759949e296c1468a548eab16dc2bd8107036e1d2cacf857b0d1e0ae45a7474b8af627622dbc1b7000215ecb0085b710b21e5c73c472d87da2f12377c6d30dae35d2364c3ed17f51a8e4d68ca889d30ae45da41218dae13a4090940e83ff02d42db885d0efe21643e28677142e040c07f825903fe036c3ab46978dae0cfc3f3455382da4372229c57d081e1a5c42c85b30aaa154c2294697903e20d4a494511879614422fbc8f30bed1a1e2ce88fe8c7f0f245de45f7878e588a11accd7046a33f22b3c6751aad086e5e78f791805041e10d8c3d043634ac0db821b272a18fc2dd821b1a56159c2fb81b704364e5408385b10e9a4d143328001008e217444186b10c8a215c85c94d518fa192c67f8091185219c61ac8fa68c7f592c69645f7836e086c5f045679542086e10d85f7036e18fc33885a10ace1fcc85c94e32692312a2b3c5a11b5200042b34671974e15ec3b745f78c7e086c0db885710c61ff45d690b90796538c10d80010eb2309210dc5f70c7e407c3f990b90b421fec41794e3043518fe2fb80010c7e2ae42d093488c7f218c3fe83cb0eb22a222fcc8bf27fd17de0db80010b76218c4fa8bce84d70004b2b872d04d61b6c5e545db87a231f2108c1bf02ae08422b3d349184d14462d088fe820f041c285cb71154234549d18c3c820f06dc28585810a22041c5d645118a16509c28581b70a224e8c5fd4511836e2972285cb3f0a16292480f87f32172538c5c3433b836e2eb211ac33b0469142e0db8b3289fb3dac3ac429b828a0714917428792ce16e2133cec11559044e0898b9a84230f34160859d067e1bd414d83210ab61f920dbc1b704ce007c1088d75051a356a0dbc287042206dc6ad82671932038c89180a527350de66ad8c991a3e1a8c6b9428784222ae2133c211036e05740008221157235d462a8d5b299e352a110c26702bb2854110815d1246058a110c3dd09fa07d409789510ace4552108c1b704220884143942d275237ac6848aa1187a31f448993731a590a1e1108211036e01b42ce8287003e0de42bd85110b66006c42b8ac51aae35a43c283a793d2360a1bcc1b704220884036937d022a0a1c1b9801e850f16740008267050e006c15c8d2c850f00046168cc3197622bc66b426787ba070c390937d0b3217e41e1948704ce24ea110c211036e0004868822100da4ea49d38deb276a035448983c5003e0a1c1f487f50ff242fc3bf80ff25f2318405a8d56850f0e9c562422187c208442bd81b7000216c42ce84e5050e08841bc86e50e921b5c7ea43798af616742d98859106a4df408a8f78850f16742bd801f050e0de21d3ca7b295e2a521bcc59d0af6142a143c913275658442ed422180022a246168cc319760a1c1bc85f919ad08462bd81b70002165c10882210a0250b49d393b5074e3f1461e837f19be1b5c1d281dd05820cfc2d981151035088610881b70b2e15ec000806d107218fc00f86710bee496408a82208ce3000431f801f26fa190608a85b58af608862da8f78842306dc2cb857b000216c41f08221274e37ac9da837f078a007c0ee81df022a029410886e50e92176c7ea859f0db635a2108c5db0b3e2cec649821119d908860db857b00da20e4110801f06e604549be850b8a220f242ed43738dae58e2110c1b710720f8450a857b000216c41b982210dca1d24143850b0db63f5231fc9cb06e632c42fbc01b1a59176e00090d122b5144600d8ca28a17000486895c319f90a1e00090d12b8632a2110d0d902ca1d2a108c257073a0cec8878ce304421fd436287c529e2248208fc6d7023d06de10881b7050e10ce62a93a31ab50a1e0db8ab884232e3c0dbc1b7050e0004108879710b24ffc1d38b5f0af6142c16a8d7b106610cc1db92c68a1750b464544338002)) (q (ReplayFast.packedGroup 6 0xd1caf640ddac32216442e885b10c61f1441a88830f221ff42d78d1f1a5630f4093963909ee095c1d286c50d9e0374490866504b209e435681e50d2a1a640cb814d0815085e0d4821700e6007c5249625277a1e5c42c83ed1565085e05481a904e201cc00f8ac515662b0c352869b116207e61a583f71ef902a6039801f1b0e2a8455c83c9015106a60fc821703522b44039801f16be2c520fcc073003e085c0fc801a842f06a410b827f15a201cc00f8e0b162909fe13f82c980e61e0400f427f80e6007c13f82878576006a13fc01b136234b440a8754842f06a4039801f2ba2086c00d89b10b66085a10dd5d1017e2b445848a39108e0a1a10bc0bf035201cc00f8217162a2b444238a00842f01cc00f801b13620aec2ce81cd96e2347cae9812b039906a6039801f0352085c1748b150bf24be458b88a707ce1ff45808f1d216a2b7210bc1a900e6007c05f81b7902e01b20d4c073003e06a40db839d05d22c4458a857b0403167c1e4915a836f007c16b90b5036e2c745808d4f204e4c9492b41a9944a02fc036859d0b72215c3c281a9158a355c1d38d68835302fc036937d022a1674039801f0b621a9426f8fa90b6a35cc34d8d5a818f2b5c5e78953180502ae58e937515e102a61ce8a7c80e702a460780731362006c10081a9092e085c0548bbf18062f3c5d68ad70b76216c3b1879110ba220c42c88350fb2049c1d286d7143211447e6834b28d6545c17584e711161c52039c1a9042e02a410d807300020ee400e859d128e300c9ff885710b2218c41e8797217e1ff40558c1122d62f84939835d16664c04b1992bd1d8e4f7c16586d9015a029c3338bd7018e2fea055c947000209bc15180ab16660b245fd421b835202a42ce8c03179e4ffc2728859140220d459982e914322b5a0d4c1a90ed226720d4c0bf2c06085c0548b690b72215c42c87850f2e20d40d4807317de27a45fd41a9979e06a45f78849182106a65b48bef03522cccab4821a842f02a452e41d18b62287a054c27f042e10b46508c9912ee074424689b10036307c57480a9192512360e885a10af616e442c87971a422d3c85a81d10036155c574427f885a3764216896d0f4e1d9406f85a12b3e09fc2a68581121e0294aa78b87224635a2216ca7b167a1a8210bc5a1042e10b424681d1190e2124650448d817e07442d08c871946326ca15885910c61e5c3fe81a9169e16640e884fd18fa49643208c98885b2894acf421794f62a9c24641598b3249643208ab882330ee41a9811902760b2c9349335042d031e2cf84e5018e10b40ac850886332f042ca42e9a16a006a172c10d02850b4e1698870817f2abc05f801a84eb0f2c31f41f9902e26c2083c1bf0b3a038418c81070916134c1ba85030f81052e16881f881530e942dd885d0efe21643ec885721720d2c2d080e1273a1d6c48581e906de062c03c80510152052c17282e90eba09d434995e08ed326c400d40dd80ee0374669475b81c204023acc01d14611d5e31b83328eab2dc46ff8d1e82ab05545c9474babf254ba2cac59514f11cde7738ea90a0a3b62396c0ff258a07a20bfc06302fd1c4e51786c91df11c1e37a8cde8dbf4564964806b03e11b26091812716cd155e2ce93490af61b5c91b85568d53205c58e45b3873a16ca343c65d15e519e642c937d106a4fa22edcc7d079a337a2dbc343195116ce1e486868ab7059c0d944e98d4a214a09dc35302750a7e2cf829e88ef4aac576446b8696267a204c5850cf1000e09b80028807161caa643e7876a1022140cdf705010df61e585da86770ed441d41c5838a0f9a16ec1c312b10b660e88c628547062400e420185ae0802039c2d700e509c60c4870684d71c8439b421188d626ca0ffc63d1a2d041e2ce87a081cb11ac21140d7969e1a6c5c3408d93ce2ab2027c08d219e008a01eca6d1f91006e00d8c55007a006c2bd81070572039460f403d8676006e083801b036e00042d8804f0dca07fc2d08211007a35c436982a2807b000400d80d7009e06dc083803d076a07fc2d0964b0572325cacf9355121d0846664964b198d07fe5e3840317fe30041d28675218613a434d8bf0809f041c00d803d01ae448c02780a5121e0ae464c404f803606dc601403d836e006c02780d70b4200f206bc01b1571013e52b8b2b27462fc201ed3a1171d006e06b85a1138a013c00086e501ae041c00d803d03fe14f44b0857b2b3e1b7a0ffc0d7007a013c083857b2b3e07fc15c8c9e83ff0004083804f0eaa035c01e88b50af6567c36f86e503fe1a3415c8c850dae19dc7e3403d809e000437287550036041c8ce803d0a7a08443468a67210d08461da8597142a44bc0ee80bd025e008c511930c807b0004027919d15822a1c37280d70b42041c3aa801b116a1a5c549835704221a345339021210e4d2401e907306e6215c3878477022a20f4a7790f0842322d40ffc3b50b2e077408a837283cb0b7c16e963881af013c00d857b036e00042d886e501ae0eb4368826b114a20bc0f285f9116a14f43a2908e83cb15ec39640d7809e000437281070eaa006c0db85b114b630345e686d706c20ae45de825703ca22d429e8a0d01ae41a20f2c3a50af616741b985b3022a216492c87c50b2e285c5f64121816a2fba06bc4df142a44bc05e89fe809f006c2bd8107036e000410885b7008e) (ReplayFast.packedGroup 6 0x734970811512d62ae20e6c1a9003e2a642c28a9d0b261ffc4b588a3022a1f2487081dd014a0efc53281b784ae221a0d4c001003e1c6c0d48c79177206fc2d28c9509ca4be42c2896b11361fac08a92590b2e444c64141a98002007c39389a100020ea43938a9b156a139497c88a312be1f2408a965124b202942cb82bb188e4d1c5354169800232720acc583267900ce0008abe803f0564019801f177a16941ce8319217905660198c1102b2007c1ce803304ea533485c87f3238105660198ac4825b1694a404033803e00cc0968f6b07864b2c0528a7b177e5114649412d80020e745dc8a770b4a42f40708c8c8067007c019815926fa045452e83c9073a300c6078dbd0dae1fcc3fc85f70f9e1e14441812d17f505661ce85a5290205620a6c14d158505661e192cb07c22b0c0a687d12689053655c937d025e04541a48dbd0dae1fd43fb88350ec63de427d87190b061034322864b155a1a9c55288e90a7e121a019c001003e00cc6de87f70ec605345e9811f17f90536000801f0066301c52c8dbd0ff2220c3f987850f9e0f241868bf5025b168c34d80e31422271c356829d0d5e097426c946b0bfa19ec02f8875044d00ce000839d0b4a520455f401f8066165c09683b5225e42d492c812f11c2007c5628c611822328c1e88d83029a4b1c6b487a919f905360008c111946037c6ba8d8105ae1b9436b8f2519fa05a498685cb01e63b9200fd12f0b2e496409788e1216a0b5c280801f0e8658d49b7937b115a4b0407982290a7e1c0c9d8843d0e6d007e00082d7008e0ed428081c11ade007c1ab8169261a0214116838f04a615041998dfb0c9e1bfa096c033022742d415e410799ee02fe06f8f24815700046b14033806602fc08380f30b4630446518d571b0635d411486a5037e2414055410785ae03cc06e874326c258d498592b481bb000435284df1afe2afc8e68c9c818f000469440bf81e6168c5f08c7d1a3e342469582290d4a06fc59480ab89ca160c24589c71b364ada019c0331a2a356c6b482d726fa045446d8001157e35fc6a98c9d18ba160c1d28257142e1f1c41b8f7880670aec68a401f800233e434b8c0a803b261c6ad401b86ae0ccc88a95568003006c06e8000803700cc00e8ccb16ba006c7048cd6803700cc544801d1a1a2d74665801b15e209c42dd868f10b230b441a89b122121b14201401b803a34340198b5d1996007c00d87690b3a507427288590f2e20d405591090d0a1b1427a840d017e0adc65840bf837a132481b8375014a49ac244912a815700740198b5d0ed2507442c881f0f2e215c5448cbb13ae330a039c5431e0900ce01980730156006c00f82b7017e1da4a0e88630ffa205c69688ef19f902fe3b4801d02262d82039c03300e602ae05580bf020e26c43348a3916d62b7205fd097163902ae019801d1736007452186f880e70a1c01980ab017e041c4d888b500e64ed4a1380c71821041e48186a8817f00cc3b488170f0234b2055c01d16ae2e6c5b8857f01564ed440b82e08067041c01980bf025a00744d88903283a46fc10d8af910b6442419f90aa817f007c00d87690b3a507442c88630f2e1ff415b801d2c3a07344778ce529d62a52019c107029a02fc019812da12e160451c868f15b902fe2c0812d00e6056416a93b50352509c05f41a99472129452e41598b3a240c51c93a115b904b600e89b11206587410d4107820e00740a68ad107fa2dc206ec2b5003d02fe56b8bad068e3db2055d1e9166501ce00e850a80670adc00f401d803a0ff4019801d0546007c15c8cb0806700741fe801d031200cc03988170e7e03742bf812d25d501ce019828d1a2900ce0838d2d003a0744138401d829a00cc0a6801d15e21e040a6807315ae00745788b0126fa037408a806d06e62c52039c14d00e600ce00e8b1d015622944178033162101ce05f8597029a01cc1e181071602077c1e580a51f81041e15c801e817f053403980bf00da2c242be85a10b72215c42c87850afa041c5884137838204dc1a992691bee3d6a0a6c01f056a006a054ccd5197622cc66b4073947202a400f801b00e60adc00f801b12d209841df876903822a245628aa1029a04dc6c783931bee5252039c01f00360adc03940a981521d641e187210382007c00d876904c225a40a6c01f151229747ad86b5152902a60398d87147205643b44073803e28e455c8aa1003615ec1ce89690a22297200fc14d035202a4039801f169e324c2c081e4829b06a40db807304e2007c16b8189029906de05482c918f906a60d4876901522ba20d4c1a9015201cc00f8c990af617e49ff84e50cf2328a0d4c0a900e6007c64c8a0b169d0376a1683e6815301cc00f81a901ba254c05481b7102e26c42198b8e836f01cc00f80dd035209c40db8073003e03741d481a912a615fc68f82011ab502a606e81a9015201cc00f89530cd22e3a0f2c82d277902a6039801f01ba06a413880a9036f0cec0db40dd842e01cc00f81a901ba0b5c0c48271029a16ec42b88590f0a1e5c0f293bd0ab22e645c3869b053d07960f28d0d0f2e20d49de9337171d05361eb8597076a246c89740dd81ba06a4039801f029a10ba0f2c12702462e3a0a6c903029a2dc206ec217035201cc00f80dd029a34b206ec1a900e6007c1bc842f024e09c42729639102a03742bd8d1f029b))) (q (q (ReplayFast.packedGroup 6 0x4bc00e83c30b32000c036874d08864ec49518147161a238487c41d1a2464eec9be812f13fe026c29e85990e4207040dc920d02c71214460848282bb075455141379caa579483140d9a7621b9c35b84410a650336af580cd01321b02043c0011a75007615d80bf003a011e2c9800300da16a429d9378803b000c03680bf07f60efc2c989f3216a42cc9bb85a90a7637046c987210022000c03681c109ba12545868439010e07fc24188dd0d11006e37282ab1bad000e023801b00060f549b6937f27021d12001c001008e4e0400d8003003a0364116401d80020074023801b07ba438c1718149026e000c0ae938105ae074467b8c5b1ac235b437a83c706860e7c2d190f110620f9200ec001008e4e0406c80472702006c001801c826f057402393810776006c1308969026e00740008812803b0b5c00e827482bb4dfc02340a9820e5562023c01b0572011c00d80a902ba086c0b18bcf19ae0f2ca458cca839b14fc05741638152006c0ae8047179e086c0b183cb2246029402394451985058e0238a888153011c0548217039a011c25781628437011c65842178152011c00d83bf04c211dc0b1c4dd199632ec7308cb28153011c0548163039b1a3449281ad8e8e3f2a0b1c0a9008e140416c883e81530a7c023859300361f5c1df81dd022a058c65880a9042e2f32054c3cb0151058e985829f0a7e0fec3d58163010e11fc0378a070371058e85980bb1b26125439083fb0026164c28081c10b86058a0a6c5852c5d047e2d58512808f0a7400d829f023e1c9c3a3814d035a011c10d86f5039a2f5a0a6c15d029907360e68cf08437140402387f0823f06b428080470e060a7c00d8349023e1d1c10d8cfd0dea40942658c1084370e742d28234823f006c486821b17ae047c601421b8fc6448c052801b121a2b4c54a944519d906b602387070a021c0c14f801b043624345f08cdf0d2e347a08fc11f262223ba023c0470e4e1d1c37286d31fa9011e0d6829f25e60b4c6088047224506b61708349053e08cc87091230e8e1b946ba86d7211e06b4811423385a60a7c11980471ae908ce17082d307960d241ce86d707ca1fdc3b193030e321bb432282330e8e1b941ac897c85c30b4c69682d9a24608ce14f8047808e006c280919906b20b644708085266a08cc45e867085b3006c115919926fa0f0c39083d925e6164c28081c1290a28d4a4387ab21f20acc4de809b247213bc2bb836b0a4e17042e192c3222211fc8c1867085a70ad400d42c980023602151c00118150a7e05f829d8572006a13dc3a907ca27b42a890de84f3000462e4271816a19dc13d413d816a19dc2c1933d027a209c1bd87cd142d08063e28a16817f000451380328037006c05f938118ca02fc00d820104e24b8408a92cd014a4e046658cd50da216142048731106e30b445090b50e5219cc65d4271817e080400d827104f24e043bb829e84f34e049b78cd6840302fc9c0801b053a4bcc100827919962e146544201857a006c05f938119ae02fc1fd829d0b5642cc05d9537071a004c85a85010b264e040e08d93040109e605f801b04f10a7e5e794cd0f4a44c43518cca853b02fc00d827104f20a7405f938100362f3c868812c853b02fc00d90b3014a4e045e783c90b4a0a1e06f93be84f34e046584271817e4e0400d8a88842f2f1ca088107a322102205fc001003602fc16c827f14ed02fe00d80bf042e1c9c08383d72af60a32083c001003602fc0838217144e08b60008a9b045a2ad210bc001003609e2083c00121b2157c8718cd0817f000400d8271042e000414380bf26fe30240838abc84e3006c14e872704e20ed443e427180360a74000801b04e20364019429d800209e613c828d80023342143c001198a4dfc6b6427984f209fe00080d884f34dfc55e427580022ad2138c001195a00041d18a85025a2f2205fc001150a329c05f8bc883a30004693937f195900760e8801c845b00045c28a9083a3000406c8a5911fa2a4200ec001194e23f45e4401b83a209e400e801b045a4bcc13a811504e109e600e822d0eee347c0e8c01d045a006c0e882758b2616ac870891f03b909c61d486d30bee33c212ec00119f108b6000801b042f1c9c4d08abe8037006c10b801d0eee1d1c4ca89a50a7e0af485a84dc842f00743bb8113042d086e3a386e5195e427a10bc01d0eee0af49be812f2246164c39085010b560b5c0e08d930176080624a81638aee13bc35c9556803f0004513401b8002007c00e82d70a02034c4d0874d0d4a006c023816311f1079689183c30b3207044e04163a24605949d5835724624714406891303724c9c129838f25220b4c2a0401b8002034c9c989a1078625449dd91230e9a02ec43b855d02c601a400d88f8803f007c53d414d8efa265200fc01f0066007497985010e061f743528ac515862acc0a68cc0803f00740198777154100760f2801d003e3dac1a489e3180507962d2801d1ed6007c1d4834903ca520487e8c9883cb007c00e8f6b0692278c55c41cd8b0a36420d4c00101c2037c646401d803a06a40f2801f25c204544b58c98803b07340d481e5003e080400f801d25c2045496680a512d6315412b86d323c1007600e82019ae60744970401da16a4b8408a896b003a352a0f2c1a9003e0af468f8593077e07740e8c11512d5073653d81a9003e) (ReplayFast.packedGroup 6 0x3e475e40d18d4a19d4393868d1b9a4b349708593290e0344af58041013602642498c7f03a2050ca308dcf10e2270c11741d18b26373400190e30a7e02440e888b50dca00f4294852b046e154c2918d8d2a5615da117cf7b1f8e1c447de40ab87ea0fdc1f882790cea1c9c15d82b90b1e02ac16482e301a231fc49c88b506f61c0c1d392cd25c2000c1d486ff0bba179c327822f24c60f3412980892586276c085832c879b0bc495c43a98bde498c6fd43a785720cec13c437b8e4e163c49c88b506f6000c19d437b86764b8442a8ceb0a8e42a219dd441169d0b8e2c796450b56530ca3a862f2372130491e884f0556185c8d0805d0aed0b2615c82790d4e03461d6867529c221fc85f92e9193102ae0e18dcd01e602ac63f80d10b96458c25b93fd1b0a093c6f1844105571774a6540d19b9a15d40e0856d0b1e173c06884c118d257e401c8d851bc24f648ae8df081a337340688617055502ae0e180f31b9a15d42b6858f09b626fc49c8911015617ac26082aba31e3622055cdcd038631a4944808f0a6e02ac574427985723282110c5ab0e9e42320fcd15108bd05d676080b116f9030606081750cee159a0bacc1b1aa9043e7cf8ba30cea2fb206ecba917d5034e5339361006502ae6ce8d8503163682006c777001a00ca034d2d50e51003615d800d0eee0cec466822104f202aca6782c8801b0034155400f81a600ca006c3b51aa21ddc0368003001a495c1eb81f5001e0cac14a855f100a025c0788069139a1a940fc828c801f003492b83d703ea157c402809709aa01042f682a5001d00363bb816f02ea276c00682b901ba02aa006c06d000605bc0ba89db05d21ddc24e800d2ca221dc446810e83bf3dec71481911e11043e2a18185069e043a006c175093a01b40018777076a00340ef8565021e0dec32642ab8eee0b8a087c54305562202007c3d7076a07041d38d1903ea043c00783990aca49621d3c3d7076a157c2b587b524b10e96352832b1f51031e063838f06920a321c7c27f00650dee04e945084bf097c3f4437988e60dd601f842286e71c8480995f086631c841de945107b616ac0e18591059617bc2f3865d0cc21bfcaf8901306a20cc21b5c3bd0e7a1b141b58d2b077a03dc1ba82e906ba4dbc29f83f907aa35cc1bc8d7906e6303a1bccbf71a8234c46ae8ce90b06103c272878313590dd66b98d6701ee0de40de8587024a303c2d38d551af2122c040837525050de607b8c0f173235e40f683d507a60dce65085f119f50dae2d48d98867f0e84a5a400180022c1a195c001135d0c6600088f685d3000440842e3800223e2170c0011341034e00080d28557000415542d980022ee2169c00116250b1e0008d6e853f0004577429d8002331214ac001163109d60008ace84e700045ac423580022fd2119c0011a7108b60008d7e844300046a9421b8756245210bd5a121ad0796037806309010756030948883a314fc0dc41ab8902172c241419f9c62062c786415d8b26438c00d40838a7216a448840818b4a0544864909b0e1a497202ec7230e4a0fca02ace1d1ea23d8412980551ee23dd4236916302b9015631680550052112c0408eb3033e4a5440088090f6e202c3ba8225240a46a40418293061a14040c4805d264a48a4791419f892e3dd426e84751eed0206225860b00aa00a444980811efa105c20a8631092e067c3b687ad01060cac8fa820f03123a0c13781272bd63c04020923e833f182c22580290102105420b88931efa18b402a81fb1b5e36b43db880b235a089490284312352195432c83cd01c60a5426684e50ea63dec8cd9415058e09cc3f74081889618b402a880110121edc4058775044a10c4071808082bb3d447bd860503f621b474195b3041a1eb40ae8f7f0c22194c8f586331efa24bc32b86b30c4d05764368e83041a1ec443986051eee4f6c86b84970c6256847be87272c7904f62c99432825f11f4497408580022e52023c047178e1b445e640478da637ca00dc085008e006a066c15d1d2502169be80cd224604bc09e808511c1057636288692032420209ec00300da006c0668593012213749bb40d9a6ba30fa066c00300da070400d85a90b261c849bb801d22464eec751857709d6138c052937d022a14ec1e180d9019a191446e86e70e82199425b855303ca0f140ae813d042e0d242db40d9803a088415e40cd819a006c1e181d10e82448c2c9800300da4fd49bb40cd8036448c2c983c3003a000c036937703a21d0425b85a90a7619949be80d9033e0ce40e0872127763a8c2bb84e3014a04540b1919706b203341e2815d027a06ac0ea8217a1a20f943f987f92172220c3588d6729c6303a0eac70b125d074600d937d01b20ce42c9800300da16a400e81150a761744362873327624a8c0e883590d3e075456981aa83ab548469541d18d8a4df406c801d022a0d645508a61152a17dc54441aba1a20f940d587f32172538c66185f719d906ae5eb85f7179d04f65f08cb11a3e342461e8d2b1a2a0e9409e415d954229c45568ac31512441c55c40d98036164c001806d26ee14ec0dc81d111c6137200dc001003603640ea874d08864ec473b40d982ba036400082ab0e3d05763a480d983aa4df4001806d0e9a110c9a2861502ba06ac0ce80d882bb00743a681d5000212bc87c80d326f605720ead12326fa)) (q (ReplayFast.packedGroup 6 0x7aa243c6a5085a0e9c84444858c96021a240d3b122ad11de1a68198826f04dc2438086885316441c7440f810e2d547c943ff8852021a1fec18909810f260918125184d0d1e1e5879286831b446ea42c78fba2aea042c00d01090a3624295b7010d091e2408973010d088672880868233103c04340d9900a006a043c0d9010e33fa068d4d3023102ae87a94e8810f0ae405580870e8613a2055c0d101560b1c5b940d19606021c11080d107da4bfc29d858f051a0d7412386c51a5e34fc69e867308ed091eb1d824711090a36068808707da088437291191fa9088611080870e8634bc69f80ab16e634f45718aa48443021c2c786a726ee0342055c0ab051a021c11080d11a7e16a416940ab84420a3404380ab259a029485a8aa5187e34d469e8d330da247841b8944481570a340068be3051a021c0068221216a2e8496680a50da216145f2873101550b4e3a1937b11b1088669e8087051a08841698d2f1a7e16241a087290da234d21a0c589259a02944518823267a34ca169c2d3044308843a1828c85a734fc3398d2e851b036467f42218b26034426e933a81b3088455280d918fe34f40438d332b121a94071828d05a630fca0486a71f510b4e1e48f1d286e2842146c0d90d4a31fcac484dd1f51088606c8c7f1a7e34d41e4948a81b3088406c8d3309e22a92110c0d117ce0f749d38b03044234fc9da8d3513a23382110c08717ce24345b980d107ba4e9c11040d9987e0a345f38aa501b22dcc85a83fc81b30a345f3808701a216a455282210a7634f450d80d88443088458142c791ca34fa146c2d3187e2dcc1ee81c301a24e9c581828d1a7e0b7415f82c7196655c409183470b160fac69787f522121f6458742c792ea0f8487482c6851b25d42c69571196643a4670828d068226a469a42d3810e1f5c61f429d86a20ffa12ed08f21061c2c84840f78a1e1512068c25d160603445b980f719fe088649b8d3481ef2a940688b73010e08845f380f709ad088655280d116e634dc12e8b03010e0ae463f94cd0f461e5c14e8d3f2c6a1b141108d34853b510c169425d853a03445b9825d154a021c9b784d79a7e34f4a2082d3857630fa14ecaa51a6e021c0688b7304ba4bcc5f385a519fe0e8485e80e11a65034612e8087053a33fc1da80d11a7e0a7e3a18d5081a3021c0068be7259a029469b8aa5057630fc0688d3d075a533433a94f7268d0a7669b829d1a7e0a7c043923517ce252c659876b1a690a7669b8087078613445f382d3053a2c0a1fecd3d01b3036469742d3800634da14fc00316050a76ab4911c84eb28fc5548b5284e7308c53f423389ae28ec529421d95522ddc0588c4283d710c417441938ad21742000c00104ea0a7c09582d28003000414e827281b30ff41e588b304660f841e58c3116e6007c0ae82e9069a036406a821c81b30f2c6188b7307c2007c0ae82e9069a13f41f587f70f221fe444187f5103e1f143f990b9079630c45b981eb03260ad406c44fd869a0fac3fc877f079630c45b9941918fd07ae0a78ce102920f6415a822b21de30fc06c90d10d22285a0c9c1eb03ce15542a484a3014a03e40c9897087fb0f841e58c3116e60574174834d07d61fcc85c94631a650c5e1e58343062e4482195c61f2c1d047e2d581c30b221c84b2280f7023e4d843a185d3093a12a41fe42c799c22c0c67f8b730b5a34d2146c3c719c109fe149816884bb1fc469b86f519c106a60d4832b14050216042825d006609fc146897b058d132e1d890e683bb164c87081dd2a5e01840fb42d98996335211ac53b036506a60d482d901c608d227dc31d1d4d0286050839885f7341417d44f7818200f2266c4cd05d113d67e991be89cf2e3c0938b5c89bf05440a98bd089b33f5c60244d58dae2e32269c5e12ca913360a0818489971b4c36b8d7082eb09bc0ba8266899318a491644c18e261b245a844a586b60c0202ac0551ee512762e28516853b049414e44939a0202cc5b3448d8d02256a23ec35113f911de7e585351fa911ce1dc943d26421b147a1446d885e3552233c467231910b62168d2a88bf24e4211437f86fe53ca0c5cf2d1c52062c78444338d563ea2140c935050110c67828e2503163ca2217cc870d36350a216cb2918f910561e0867f187109961ca826488174cac20f91f7127d10266bb937687fb16ac46c882b09b90fee1dc90cc823f16ac4964043823e51fc045804287e713b40a143ed8b5214ec49643e78b22484a1f2c69b19d90f367f2903b05323b521d4ce651c760a6470743a78e0e348a1bdc5d523aa173a19dc675075a0f1c1a0932285c7357c8178d6885930e8498d4285850a0e6213cc347024e1822129c351005908de36986d1184d08061d5934d04f905a606882b902d1034615c8201046e03445df4237857202ac651420181560ae41008ca2844320d42014201844209e415c823703c629ec5bc8c93190e02d407f94450ef60dc41b28200846f0ae453d82b926c21d0c1db8221046e2d3c96684b71aa223642d48cea846f4d8433283ab0162324ca22890b045f0dc43b3422185764282068c5910e420882055c2b90576307c055827905760ae406880f304523b12068c727038659142d5908d07ae51d404f943f0d1a213c2c785d12342277a055c2b914f60fd41fb83f104f20aec15c80ab01a20cea0e8ce291d1a) (q (ReplayFast.packedGroup 6 0x17be7188f930bdb11247d045eb9ce2417422490408bb7398c2e3d039089a41ea2ddd4d710cd028605085768b73398c81c844920a913062608f21026d16d6233811c8b6717a42ee96690409165e7aa9613006e391a2bec57d1af115862258e2289270e8446544738b2e388a214c125024e2c8a091cb8d02460f8e664812516b50a561c782950b8e17147d74295871e0a542e48fba852b10a41c7829507c2477214ac38f0b1e0a541f185c71f120d448b043e3871e3ebc2e28fba852b0e3c14a83e30931115e1a783b10596576488f8455848200821f1c5c705b90a561c7858f05ce0ba414a84290b660f8c6808c6d1a0d0f8e1c782950b1e16cc17382e90852046454c807d092603545a48c0308aa342a173c38f0a7605b41a9845703710b767dd85c91f450b061a989cd047e06e2140c55f0ac20a0214ac593071d0a068dd852c84f7121438b42618f223e3a12fc11508f9071603e819882f3401c7fe83972001052e2708f74823b3e547c383971f4903d672f844920a103ae0c0946f07ae16aca3a40e98d6e53f2016c0f5147216d456b8295005a2c740748add01d62bc44a58ad113561b4458a40eb8b6e00b458e8b01069216e41f540e98b6e00b458e80f516020ba485a8ad122060a74578402d8b7616d456b802d15d203a407a82950b560ba40758add05ba098434283c102960314109829081d716ec2da8ad7147203d41ed829511da2b4406a88970b0e2c52016c5b7160200b42da8ad701ea0f6c14a88ed15a20e84b1687f911062c442b38b1a805b0a5417484db1636176c2db8b01147216d456b80f507b60a544768ad10b76035417480e901d600b416d80a501622b741308685078207148f29165052100b639080f50b6a2b5c2db8b0106720d240168af102f20ef42eb40f5963616d456b85eb0b6e2c0457c83c7052a16ac17480f515a242d448685f315ba2c745788cb504f61b6c58a40f5947216ec2da8ad70bd616dc58080eb01d20a4c57c83c701aa23d40de83a105ce2c7438d91710b1a25141f48add2642029405680a70fe61fd43fc86670f2e1dfc7638101022a03d41408af10582047412f428187ba070c140847285cf16dc58083a115f20f1c173834307c50b9e2db8b01074228e42dd85b515ae17ac07580e907ba2be406a81c305d21fd43fc87d90efe03fc05280b115ba0b74130868522120f0415f82910d8a0824140834305cd17ae57c85b716022ba42f58b1b0bda2b441d085ef0ff2220c2b38b108bdf16dc4218b008bdb16dc08982e88bd72c6c14a82e909b6176e4e986a51f51175e1658ded0456245cac0808f24a643122ddcb1b0b6a2b5c14a947f15d228e458889d30d4a038c75f45b98fea42fca088b148b6b2c6c0f185b915ba0ad437885b4805b16dc580833906920d0c578802d15f116e658885b7160213c451c45b794722c442db8ad7057616e456e42e785ce2bc22dcc295021e2b441d580e101622514a22890b163a0dc43bd959126c116de15c8295163628e408f8b1d15d22c443b082bb15b916d607986a513a63afa208c20b082104460889530892734745b38493075e260ca0345b396ce04645b145b1ab4203322d7d10d1f6d16864978f770e1e3ec2001c00300d9167e819904f08923972255c09b0955165e7d2844d1f0d15ee2bd85968b3b3ad42258eba8b2f387c71383971c4116562728a128b130ffc7ca4581a48615b22bfc53b224d15f637a8cfa8af715ec7c584491f3115ee225844d1f0915d6742844b1d1512ae255849483f707ec31484c90cae1ee43df86cb24ed019e07980f100ce59122b6c071066515ae00384228acf121485141ef9efa38ac0c78f2e820f049408341578b4e13940ab83ff13ee07ba2b1c5a3250515768ce8a830dca3c2a2acc59300064bfc0364305860a57a4a5040d187b203422abc6c30919041e08392e887670ecc9634551890a2b0a2a6d18d0e0604ba2a1cd7725fd15061d092a08a7b294459280b317b1144e2898fb08a530ffc7cb45139f2e0e5c7c44511a5fe115e2b08d7725b236da22ac0b301c203f43bc877b21721e5c87294628327158c0c94447890a3ec220bc447082d021e22a8086889f115c043444d889e021a03dc07b010d112e22680868893112c04343978892021a0dfc5a5037d05d6760817484cb0e5c13244098a761022198c331071d034e33280d280870d7c021450f84c228d2285c46f087d0366a1a80d8894b0ec425245038b12231a27ec3e10035132602c84c889f758442ed44e988523d620f6c1ed071d135e2918a0e86f318441bc43e787ce0e3a22fc4292be106fe0df884084d71a141354027800e009a189c05d13d50c4622f83131d5a0c447684313862613ea22fcea51d910eb6091814f075a1524b2143ad86961892102d139040a1ce2097c12f1e510ab626b8ac2853f27bc2bb428589060a3426d938e80fb01f4043410f821e0c340068ad712920ba485a8add1472164c1da92e103820a7c39093610e8658d49bd933b25622c6c588806d030203840ab87a91d522ba41568284853f0ba485a8add163a2c6c33a92cd075a003415c8ad7014a2ba49a387c30f9e2424588410f85d242d458d8b1114722b740878b1d0ec20ae4574410f95f20ed414f40dd821e037213ac5d708bd05d60ba8c4884e709cc13a44d795661a6c53d44c18376061417441eb8366) (ReplayFast.packedGroup 6 0xccc1ab84090e990b064ba816d0a4a147c14a81371bde06e40d983571e4212e425d892b0e990a56015911e82770b0414a936f02750a5614a813b858214ec4ba816d02761b9214ac2c102ba14ec2d4829502da164439987350b9e13741c483a505fa0e3c9d884411b6d0e9601f840a871f13b4160853b05fa537401c814506b24faa1c4c2c106a714ec2a942fd858214ec4ba816d0277451c09d950e858300cc00f814b82d2138414983a4818f031c0a54295801e0a541a9838f0dc90a5614a853b06510a5629d816d0a21074e14a92ff02da14ec1a98d45052a4ddc29986fb0a9e13740e982c10e8d074e246845e827705b429d85a906a63514297856f0a6614442a782fd241e04ec1a986a5047e54e44e683890e8e198c24d40b985d20aec5618aad130a22943ce83af0b1629c405c8d4d03a50d0e9c084fc86130f2c892429dab0a4872046c3e1158a00cc0ae8a490b1a023452e93a725e60f1454a8343061102361f0803302ba292456284c7152a0a7453884970119131e1e589c915710a761f0803302ba29242c68d91053a2a2224bc0330b1e14ec5388ac307c200cc0ae8a49158a45cc3a3966514b900c65388033152a00c43fc888306860f1ca1485a9155a2b0c24b8deb156626fc2b38a7a892f29c41f0803302ba2a5401887f50fb2125c54491011571125e0198a5d152a0f1c01887f50f2e14ec55c85872be6045455985a70b7605241af81b4871f164497f426d8a7614420f8caa9188202c45ba41e18e86057200ed381003905964ab8e42812b54bc0f040738d0e09b2000c0bf001a0f6c1c7800102ca50b41ab81f102d20a4c04a4001871e00340a08001276a01ca245c39d0f1e1e443ec87f72681113e279844e883340f432a8e6886231c0c163892e85bf0b2c1a783b12b6a132a14fc0a1053d089e0e083b107a60b2c27f82830132521a0dfc033259a02945568ab91566160c0df874315862b1428186730da22b2a0dfc03327020ba45568ab31572160c245800d14ba164c24c8a95029e06fc2d4933b197217420dfc06d03021c0c1638da3037d07ee024924a80ff163c91e407b8056194a02fcef30e1a3bc202dc0df062100ae120802a80a718947c3402b8c2600ac7aa824d0c22183430786510bba014c804902d20e63fac01b92930f5a1edc02d844106163b84888805e80b700ac30680530c221944127862c80a74444029404d9ffa4004127804c80a7184c0158f55049a184430786510bba17ec029844106164a5c2cb805b00f6017c7668ee314423aa203dcfe11fde3fa48f681fa80bf132472c900b242a41d48f6906680b71ee48af820f00be40347f0900b1d9a3cdc32b829900b640148f6900e80bf0b7c7d540538c260934308860f0ca2014c3dc915f049e01fa029c24d0c221944127805f00a601ea02fc64b1c71014e326805f1c9e412c02992150c52089c2cf9287061a106479f405f8c9a017c4359205235e0c342cf87050a3a384c2248f3a8833147438241fb8e1a3fc207ac0f5206901fe7aa85970ada4a4c03dcffd200201362248e408057093c120807b049a184c308860d0c1e19442ee84e10056172c20c928d22ae4a5c02681fb1eee3edc7ab8f2912ae01fa0fdce0f1c7607ec73344198ca2138401585cb0c22125a03fc029279a4a4a015c5dd049a194427084dd0b1e184c308860d0c1e00ac18581fd0bda10647268e531c8a38dc71f803725261eb43db886b0c76131c70c402b849a194427086130c22183c015807f0bdb19ec73a407f80fe10662f6895c80ff39347298e451c6e384471f803725261904338402b8c1e1774126865109c2184494b915700f6183492f84dd0c2600ac9f190ed1a1e0c1ca5295ef2c7656141598112805740f4734901d211e3f747a5802b25261ebc03f407b80f610641208f6e883301ec32884e10b9609047b3407b8ca201ec20c824f0c2213842e585dd0616125a263c29328e5125e712895d08923e5a20cc65100f613842e58eb90ca201ec27084dd0b1e0934308860f0bbe093c20c41fb8bf639247198e63006e07ec8888e64883325d42e585af125e38944ae8dc301f211247448f970956465cb0f41fd813e025c263407b8bba194432e830b21da1384306860f24be07f426e8497049a184c30885fb00f619e412785eb1c8a39cc7268e371ca6195c01b92930f5a1ecc3db8627100e106431d4679849e39d203dc07500f617ac33c867ba0861124830467980a617ec33c8fff1fb240a494987ad0f6e46bc9029045061a374233cc05303fa112482f90031fb618a432b92930f5a1ecc3db8753100e089420cc4190d9a241232ec65121da1834307824d0c2618442fd824f0cb919c67228e731cea393471b84c9006e434a32ec6710cf239cc73a8e711c9a197471b467980f63f547e88fcb03f63d7a338ce111da63bd476b8efd08921c3476e91ed1dfd197601b81fa8cb3069429b928a8cab112482c46418f5a1edc320443580be10d2326d02b1caa1124823462d8c5a40b2325cfe308923f9a320c63b0526473a31fd19725e118ce2e489de8c5b41242248e568c4b388c2248f948c2f04742e585128c13169c8bc46058b0a23422fecf75049a3e922fcc34d0bef5314aff45bb892616ea19bd14f25e2493c96483368adb413472d844920610cd619a856c8be7113472b45f1a3463b0a26ac4d516b5))))) (q (q (q (ReplayFast.packedGroup 6 0x16ae1e5948a8b53377cabc459f80f60a5454b4599a33a3eaa2cbc52b01990b761f782c105b9164e8fb80cc821718f42d840018216000204bc097000104ee09d800086870d0c000407f80fe00020f0c1e10001007600e80008b2318cc000458fa27600022bfd25f000115be30b800085bb0b74000456dacb600022acc559000103ae075800080cf019c00045578afe000222ec45d0001154e4c9800085a70b4c0004285850a0002041c0830001043e08780008a9f496c0004543a63e00020c9c193000114fe2e68000893b12740004223844600020eec1dd0001047e08f80008a774cec00043ed87da000229cc94b000109d613a800086f70dec000452fa5fe0002021c043000107360e68000827b04f400041ab835600020aec15d000114b646c80008a4b1f5c000451f921a0002288c9bf000113fe4ae8000893f127c00044d189a2000227ec9a5000113d6496800089e7200c00044ed939e0002274c74100011386488800089bf24e400044dbacca0002264c8ed000102be0578000898f51fc00044b991be000224bc995000112366738000890f4b840004483ac8a000221bd6350001108eb298000881342340004407a7c600021f8d38100010fbe9bb800087ab4dbc00043d1a6c200021dad2cb00010e4e9668000872343ac000438fa5f600021c6d1dd00010dae46d800086a74bcc000432da3c60002194d0e100010c9e926800083ef07dc0004319a3ca000217ad1b900010bc68f3800085cf16a400042e58b820002170c5bf00010b0629d8000855314e400042a58a7e0002151c5ab00010a4e3a180008517136c00042898baa0002143c5d300010a0e2e880008503173c000426d8b96000211ac5c9000108c62e28000845b170c00042278b260002110c5910001082e2c7800083ff169c6af41f98002163c31881f883df181c00041ed8bba108a0dbc703090d06a6b2e8dc682f70b942bb408590ee02120b2d3170001052e54487091541050e2418220810b42cc00040339c4a3e5c2248f88803f0c1c961893c800300cc0a182a3003e00040424143803e05a40f1822d0526037c352831910c9042e71185cb02c903ee26e8e2280b7016c96680a500e6003c15d81690216037c1e880fb0ef21dec85c87c528c631446b381b71ad1042e15c800d0d4a114c7e8805b05721a9400684531f6a172c7d4409f8d4a114c7da4073801e0b84085810f0ab20fdc085810f00ea000c2c993770ab2172c03985c3259a4b84020801d2702003c1da81c10372288c04f80990d1a1b940208ea300ea13741f88c450aee0e4c6fb814b0a5a118421b84590c420172085c59325c24b34006818900fa042c0a185a9010614e42e883f7012a05ec8a4414b9ba207fc02e87010d7a0a7a0a1c10b03124b349708041001e00340e0814b03520fdc1f7840703da46540798143054a0bd20f6c703030222d449784f5049a0ae46fe8fa516f21c2c75541a980fa052c0c484db03524b34970804106b6050a0d4c1ef2599052e0c4807d259a4b8402081ed0296050c0d484db03df0aecaf541ed821606240068181012a16fc0d4414ba5c204cc03e810b031200340c08095001e22d42c992cd00ea0ed40f6856f09de0b3435c83030296136c2e5911707f207bc1ea81691c063abc229414b8e0606240c0814a83db4b840858189001a060404a92cd0082164c1da81c10352172c1fc838d0aee0aec75141a98216062400681810e06003c45a814b925e13d4793410b80fa062496692e10b26003c1da800d03820f4c0a5853906aa0fe42e0810b059604cc2a384d326b244f41818df705e20a242bb82270572523a085c041028642a48e3810d02160cb490883270aee0aa4141866124c5052e1aa807d03124b84966800d012a371c7d184db029647440bdc2bb2afd052e96692e1008205ec04d85a9259a4b840208593038215dc11383f2812b3ddc0c78f2880e7000c1ab832880b70b84007c1a902964d142cc83b50e7a4df4891938b001e156404a82d30cfa12dc05e85a90baa35f403983ef00b60e4427486dd0462151443894a680b74df40a5800f0ab216641da873d2246025449881a9017a35f403983d502d2003407983ef078a0b4c2d481810b36043c08a93b10e0645340f6845300b628b467d41ed8d4a03cc0becb791d7d01ce9be8599076a1cf49588721038207b41cc82b900e502560a583b51aa2052c007855926fa448c0d495eb0b320ed4a438099268a59a4667957f1226043c052873d0e4200341f081c1256205f490c8399078a0f541f7914d02d2353c11a836b00b607bc04a820b0a72473403684df1e9d016e229805b07c908d6007892d1f6a166c143845283a7450c09741a9a616052e0a5816905260034079414b84fe1d0c00681a8813f44bc9308855017a04248e3802302d6000a04bc09f012e20a202cc059051504ee2768db681b34b1c11f87d4818f47ec2ab40bf818e138405f40c7818e25d405f813b02da16a429d85c906a60d646a293eb1b6e00ec0e9856f0536036449983890a25031e05f816d018e138429d855925fe150c11a81b905020b9c37e959522ad031e05f816d04da138205fc0bf2632003a05fc2c10a7602fc0a580c6817f0d5c05f438986b200ac14a87570ca50bf690181b085830d64160816d0a6604ec14a91c8858305b416083591a890b060b6914f0582) (ReplayFast.packedGroup 6 0x3cc01e80dd00be034a0e8c28b004e05120b5c2b9003a1a943078fb4826b05ac1ea8353003a3e8c001829505160ae407982bb019e1a3435280c1026905ae00e8702826b04d484241618c6a00741b0871d037104e6aca9142803b0b0400e81390b76167c29080de82730d8404183ed02720aec3464139857600740158083058202440dc83ed0272135c27586e109ed04e616e82c1012206e40b081bb01060fbc1738139019e010475183f103ad04e61f6801d05820b7423081ef0c9e02440dc816d010650b4380911701820ae484280f3026b0744156401d81160d8400e41318a66050c6e888c8803b0fbc16082e7037606e40b5801d076204c409a820b010616fc29785210272050c1c3832a826b04d4160801d098206ec1428143009657bc09c963a826b0b042e281b8803b0b040dc81bb02120fbc1f682e70dca15941c98223003a04d475181d709ae03322b2c6e50212051402485970285130626e84c082730b040dd81b902d604c409c83b102da0fbc3158565010617242c9462b838e0b9c0a181370a4214ac11a80cd256202822b2c2c1037205b40dd938f019a01246e8842487df15940d483ee8c2308a415680f30d4a3bba307c7030afb24bc1f2c8cf0dea15f41f28c7283d702440f545d58baa3ec2186c30d1ab517ee280907e861b2acc1868ced0bf62fec02d8d67170e0b8c1d8834f09320b2c1498d6928824c0462887a3056e533464945fb86a6003408f802d170e31b46b4430d8a020c344f245399b6235a2171cb871ab6282c66141f78fa635a46af83a31ab60b8c2d8810719da14e45c341db87962fea022c2270382039402281651b2e076c46a81f68be75964307455d828215720eec1dd007622ecb20832c8be342e44d145eb97de02cc59945e1a2fa4f92158c6a50562131a2edccaf2176011a2e3cb85157116e687e8ab8898b082c262455b8582156a220c6170882144a2c4c2c10b120b52194c2d5065224ba135c2a5058218cc1354589854a162468a8d6917f616ae2d58d5a8ad716246b545618442137a2a8c57d125d088e11180028a33139409285f50b0e4ee2286cf950ac23e9225dd3d101c90e5e6e48db3072e11346dc84671b09127e2148c028903049459143e3854659ba194cc4f1e6907d60f981f507ba23aa18ec4f3093e01fa022c04500920ca2185c4a70b21048e1f182d7024e048a182d5810609035e06b8b9881df03bcac7841e81df563c8d980ef265601fa0f8c06d172507b61368e3083bf07c4133418ba0e241442258e5e804b009471481df03d9039611882e11e42012425a84a701ca16442f0818b021a0b0427741ed9f36112c7de41df804a077c2f585b883bf07b40fd824d03be00b20f6c1ed004a037a0f6c26d1f95062e024810d113e57a2012c025081a181c2ed818b04da39c4226826d2125062e30380250be641ba017cdf50f790096185802f03da062c7c68481229e3fec6e6907b0c6659648f68f4d1f920c7418787b90f76457c3c4843d0a020b9c28691fd0976187c78f8e9f1fbe4aa401285fb0bba083c8ab82d7126112060288f8c8617258c7c641ed9c0e379c30886e2831700bc7258e6b00a318442b5915c805f0144725802f1cc5056e0ad863d22ae001c20f415b8416129c31f402f887a146c0178f21031618b2017c43d0c3e38d4300851b1c2e14647e4850d05ce362c6e684bb1c1a453c0178e3d061e1ee48af820f05ae1c2c73790d5090101462e3805100fa1542028c05120ca056c0388ff725924bc44228f2b1e8e3f2425a8eed061e17c474d415b80a241944b1914f1fee24cc74d82e70a0238046e6820b094e15dc8cb85211f923d1c18e830f0f761ef43c4877323fa3b0c78b8eed009204160f6830a80a33734316862b0c6610f428085190a36187c7e48f411eaa584c8a780510c023fac18e830f0f721eec8af8789041e47f40ad82d71e2604148b6443da2b218c421e46338582101c8ac86318bba15aa316c2e905822112315c23105c2129c2c8850d0027456421e80132b55171e32285c7205a09b4820462988e22532313c34d068a336226ac3a10c550d061a084d48bd709b42f546259a8604646ad46218442051a30bce251f6211347c446078c6a01ea2ffce692106113481e45739f8617fc71844498892416c814844d1ca515c62b98571202511262248397089639322ffc44d1f2516462c885772cba0a0a224ce6d089240fa21dc5ff125d10869be8d970d190196032860704da10ec2108613849e047221dcf950c4a388c7c3844b0a163e92032c60704da0194422918d04d7587c23940658c0e09b4ad8826b00ca10ec03d847284d7181cad882c10a1a0b94136915d22ae3164b348dbf08e62cb4135460f83860cb40fa806b1e560f74447929e8c1b121483e460789ba3e8a2f6c53723091756712844b1f2d174e21f841d129a107c2ee93fb0519037e2e9824f0065017e06f805e8ba7093412781fb0375174615c82288b930b9c51185230b7d022e2e4809101160b041bc91f7049622122e6c5850e51172612785cd0b91173e2d0921911090a667fa907d05323baa2e6c09104960b0496c85a08b97260456145c9849e024416085128b8b14ac2d0454f8192033c04d854e8b870b9c43042758c2209d22e0c5a706122a8202fc05f1d9d16fe10581c7221516ee173807b052a3ac22d8c3c71391)) (q (ReplayFast.packedGroup 6 0x11744aa8ce4826b095c0588200825f0b9c154853e825726dc201411d849e0422078c32d0c0601ac0fe80f08217028c7dd41098a260474136840e81df001401640e5a40a203c21a40d9824e04ac56340d3822a04f202ec2e72af210e402e8dba814700142a2406f87ee0a0a025c47f0c9900f6ac2921a805700ac01e8ac3155a29a489482b914e900f601580cf043a00f46aa8c432882012c6a4403d9ae62b8c01e8c5300970a4c74a403d8b16225c06a840918060ae46ca402b8056346c6808c37109a342a015c4930056087401e879b0f2e1dfc3fa80ff2b7e0fa406a8c03078a0e4201ed4071a9500ae5618aad14d2100454c401d8c0223ea005d54721fe351a003c19d004d001601e801d054a001c002826d00150016003803d003a0a94002800bacb21432002c007000a00f4152801d058200ac00582e10442458c8cf84a70ae215fa015c007007a001411082a5003a0844005d6590af5001e00382e1000a0a9403d85e9044200ac0518205007a468431b90ed002225d426e94090b7e012c0e1838b072a44140d0400781460a9403d8637052a43b40028221007a069c160801100de0a1c39d924b05460af4003800b01de0f6415040a3854a181c876801d04da01bc9259053000e028c1a980ef2b5a133c55940a3854a004413682c10c0e0b542b582a5052a24ba037c2a5003a014a002c0110e8e028c15284dd054a0014037801d00bd001605182c100de00f400e82a500f60a5401585e90c6e17bc17082312496001400393ce814701bc00880a304160a1c1518588814701bc00e82a5014610fc07a40a380de0074152818a80df00f41529658800b0014185403d803a01bc126803d036101be00e82a500de09b40518573054a18ca051c06f04da0074152805f80be38c2037c2a5003a0b04286843d08e500760d2801c80bf3f0c2258fa0807b0a94160803d04da014c13592030a1900f61528ddd1c623ebc07284ff0bde1134b0f8fc2804f0244013808b2319009e0098975003a0044013822d046a137404582d500be04bc2b78dc3007a06d41ac870280bf022c00882d5003a0a54097403d894e4d6c2bb40279f46007615282c1231a004c136861305820a94009826d035e463c8fc8f27231a0de400882d5003a134c497401d8a0a262a009c08b012200741ac8335003a02441c4801306b206d40138512803b004c00882d501221532009c0910ada0244127801309a6463c20740138652004600e8011054a00f40098053049e16d2009c03d014600441528013049e103c1b080a30022004c0d2827f054a007403888f11e5616041ef8cea802700441708231007a028c1b082a5003a017c2bd80711e560e5cb2c91ed080e004c19985e70b220c44255891880bf004401e80a3054a012603d86350bdd00f61b0827f00220a9402f81a904620b84037803d00f643b4285924b240609042f48169094e06c447591a10bc615da01ec011054a017c8b183d106c2028c01e80d90dca01bc069848307ae5964246843b0091034e00882a500be458c1e88361014600f406c86e500de24cc30f827f02120e1407281b12cb203cc069410980220a9402f916307a20d84051803d01b21b9403789330c3e09fc00e83f9258e0e2c07281b1244a596406940d987620caa069ce31009258ec2ba859d01f24672037c01101460d8413f801d034a463c06c91cf0c1e3f4202fc01106c2017c1bc91f92b79017e02f8011054a18cc1b080d280bf028c0c48011054a01bc1058287054618cc1b0801d034a143414a924b0482017c00540a384fe0044152801d052609b4051843d02120694286924b042e414c10f88eb2b5a1662084c01d00220a9413680a3087a20cc084918f09a62662084c01d00220a941b0826d014610f4069c2fd0a19028e008826d054a0074029846700220a941368053034a0074419811d052a2662029c0530c0e11ca037c50b0c5218b4286404fa0ea09b484e404b85c212a42c840499f7e3e742258e30807b0e04aa24011807a0244008403d807a012400e8011231a144c00e803d0c36134c1b080cc809300f4008801d231a0dd4289403d8022007485680de80230d84008803d003a06e496481430376009e94d888480230074001803d004e0a340a1828b009e0fdc1fa822d046a32dc0dd81b9009204240a2801d0096109418182df0bbe0b345758495081200440c3404f807a009c146828b0286013c1ae936d009632dcaf7404f807a00740278353023e1b94381825c809f064c01e8027051a0a2c0a1801d000601bc1ab83b3258e06ec0dc80cf070601240af804f01460ae4079406f803a1c0c01e8027051a0a2c0a1801d00de06cc00591bd04b901be01e828504b9009e00e8003007a009c0e680d306ba01bc0f5810b003a2472085c10b027101be1ae801d007a01bc222914302174ec412e40d3804e007489f803d037606e4084806f088a450c02f8187023e042a02fc3d3065e0e049634027803a44fc00183f7037606e4084806f088a017c105828b05ea009c0c380210289017e00e83f7037201bc8a185e70bd211140dd8109052644fc01e805f026e06a4116823501a6061c0e1840915d65492069c03d00420c6c066405f87ee06e4222803d08b245a201ec01d02d60d5c00181bb07a6058409a86d507aa0d4c22a80df00560aec120816905720cbc8a281d10d1a) (q (ReplayFast.packedGroup 6 0x4f0c65887a51bda44c437690ca80ab04a401682e705aa015437682b5030e17dc68a80e11eca139468f418782520b9c16a81510b362a841848a7080ab0f6407482e7054608ac9c38ded24920cbc29b831505660b4415a91110a4e05fc10c8054825303a417382d505462f84016834d028e061c09482a3005a0d341f587f50fb20f641158ded065e2f3c15f80e7180504a61518c0f14ba0fac3fb87630ff2220c3bf87f50f8a051c376827b04560ad45d6812917de0a2c7ba4187805a0a8c17381810e062f5c0a98dca828f0a8c07982291d6503a615181471806050c17280e905ce0b545998be1005a282c1d08bcf02561b1436883e71821051e074833905ce0b540168147171e2dc413c88fd16ba0d445b0414785ce0b540a8859b0102135468f41439f4604e61168fba81d30b9c074854502720b9c3a3810a827304e41168fa282730a249bd838e81d303a417282e11f5d03a60748139071a448c25e8a06827303a4145813907860efc34641398abe03a41458421045a0b9c16a83b50286104c221902727624a8c4988147228604e20a1c28f0d1903a607482a305ce06041a880e90286061c17382a30a6e0ce48e38165073600b437282e705aa0a8c2ed8fd4830f03a40a1822d05ca0e320a1d55b204d03a617382d50ad2157c0c3828b097e050c172874726fa556c490893101d24ec40e94143830e4d142af8569051612fc144847105ce0b541518f35005a050c0a892f71fa60d440238fd4830f061c11682e11f75061e7d782e50e8e1eac503417588c2181a0b5c1511cf504e682c8139212102860e380a082c7118c26f415b90de0354263950d18e5038e08f8ced19ca337c43780d501c6131c6394159a7ba2bf2090c0d90901046e5388a490c462ae2082d4f5157103d64758104818f0a641e6844d0751008e04780890045030e61e8c5512522cfa048c2e704421c840b380910aae156c9d481f50c060d7c14d9595111d02f601d826f017a030c0638b9900ba036e1548083019e05d474440c789e20f8413780c700f2303a065c2a90089031e06382a900b9031e1f0826f00f20f0c1a6805d07d61fdc3b180c709d21b1438c864501964a8c9d8869f2a41032eaad8f76818f0fac3fc88830fea207c27886650e66036c35886450e16031c1458bef02420562063c2e7239241ac1258a071482032a061c0bd00762924561834d07d61fe43fb88830ec6030c15480c701b61b5c544834d07d61fcc85c83e104de01e41f08a5d1d021704304814904a62a5206dc73305523eda065c7ab095a1792063cac3069a0fac3fc88830fee1d8c06187f321720f0c27486c50e323ecc32283c309d22b0c33b8aad051612e480291cb1d02281c15782a7222e0bbca7e40c3890a208438c40bd817a2aca02ec34d07d61fe43fb88190f221d8c03e848500ba066a05ec03b07c209bc5c3802f00f3147c15e402f869a0fac3fb87630ff220646b3839f17f600bc03e8485068e01762278718805f1c840e083c301ea2fec1a683eb0fee1e446b3839f07c209bc154828b005e02940ec8115068e065c03a8149029e2314ac185a919da093469280c7239500be39081c1078603d414582a9069a0fac3fb87631ace08840178665127e1b1447387190dda19148b48e992396092c50380bd0186058c888911b00b900be0ed8bfb069a0fac3fb87910fea1f643e287f30fbe27c41cf934704fa324c12a837701ce330c7ad8ced029e032c190831f0332065c06d86f3044a01e408d802e81eb2fec1a683eb0ff21dfc3fa881f0fb21f146b3839f1a8603d407f86770b06285c2518b7904aa0ddc2aa80e70ee2330c7ad8cec80770884173803b05520a0a090c4f1024103d66a180b5156502ae6018ab909e2356a01dc26f0026052405582e704420a0c22193450c2a0f0c0e0801304421c8428d8517095e196c34584a9096203d40ec803b251502ae524807d069a00540cc40818b4a0544092858701020d94095964f0e1a02aa07bc7030aa1014671784348093182c89b915f27e2105a01fc3cb2355004e0098050804b0a8c0fa4013804a092c0c480491f5e004c012803f00762fcc207403f807e3cd2028c025004e00b201fcf83031a3c32009c025002600941258051007e225401640519e4200fc105853b007e15148364049849e009201fcfbb004a00fc20f802523f2093cb358ddd094e08c4170800501ee1642012c051004a00140ad816b00923f0a0b5c0511c62113427f415b897600b40a1c19f1e69014601280510c8a062c0a18e5f089a40d48f690790e164fe483b414380a219140c5802512ea18f472f844d206a37e483c8e1b0bba17a400293b10dc2151420e82210b1e12b494f40519cbe009479a90710286480c78a805120a20a5483c885f0c6e21ec7f941438c0e03d2012d06d1e6a050c2ff8e692106112c82c815b2122137425984b5229e009474e8ff9061e1ee48af820d08463f720adce6908964164702897502b5050e0a18427083205ac0fd899a82d7050c2cf816102720a54848416185aa057e008802c8287181c82c40418082582c06441398a0a3d2a022c005027201140164139801a00140ee826d0e8e12bc029404592ea06240ee82e7044e13f402281390be6112209cc18903ba012209ac0110b6e0d1467e8a95023e0f4400782b917ae19945b08cf118e604942c381351866) (ReplayFast.packedGroup 6 0x38c4034ce2304da3892021c1ed00a500ce01981750c2d000e021806905262b140088003011a06fc05c8a48811b010c0348293158a000c5568ac30ce62ae4368801105d22a24372834b067a050c54a4069808601a456283b71aa201540218069158a047c52e800300220ba454a814f06222b0c09a843707a22ab427a852d27ae0aa455c84850232023454493b1075a01ec52481a11e790236021835b1ee101a60018aad158619cc55c86d10b9a228c41180431566140c05283930576099a021c0431541013e0a480128087000c5568ac300860ba4034804f03265452034c72700d1013e0278ab680e31d1c24b40699572013e034804381520d4c54a80430e4e02342e38aba8087015400283e101520dec0ae8003158a010c16a809109b9010e05483530a021f74381804f015201c40218a8880e301c405b8ab881530f840ae8a4900062ab4561840114e20ad403883a107c2067c1f48ea10fe501c61f0815d149101a60348a5d07c201a40cf800305d20d34556858300e22aec0a590bb2bfe43241cf87a3058e29c441a83fa80e3000c1748071039202a456280bd056a29c2054c00315862ab453d8405156501c60348003031901a6054800305d201a453881c3069a031c5248ac523561c841b78f690fc201c2063c00305d229242d68a94815301a453885250aa602a41638703009f0ab4352804f211102a629280cb055a1a947da406980d22b140018aad158619dc174834d2246147c052861914f501a65618003155a1004524404580aa138201fcf2b259207ca018c16701d1000e03483e1041600c401f8003005a1d1c0d24003957200fc56285850062000c0228c6d149101160348ac3216a4ed4538833b152900fe0188ab9000600fc0168069008a147c0be4071a1d22a22022c069069a0f847b489a90226292201fc03f04162b0c6f581a702ce0ab4352828b0b3e1832018cab9000601a41f0819f008a29c40388a49015200b43c680310fea269c0b687971a420412054ca4907c2067c8d54071958601a40e48343005a053405e8ac4808b00fc15a86108007015401f84e100d2011455c8ab314ba073401f8abb0c22000c06a83ff0b2a2a5419b8f9680072aec1ff84e514ba0f840cf8157152a51643d187a50f2e44c428385090dda05240a8802d0006145473c4045807e011405486a5055a2aec5598a7b07fe415cb0f80711e56463421e80c6815301141ee86df15662aec1ff803f1f2d011602a84e1007f00fc03480a9055201140028ab9005a05f6524834d23560b241b78f69078e05243f08a95020b094c54440a9815200fc034831107b60f8c2648149000a00b40828a4881532b1403480a914e242d40c5800502fa28a451b93310b62045423e8a32831700142ae417d815229c485a8a4918da2ae2054c069000a00b4561834d158a181455c403f80d20f8405482d5033e0014016817d157200fc8d590b5017a29c2054c0a90a02028a054ca5d00d200141548abb015229c4016803f12024472054c39f031600b2034c06901522a8208dc29511320422054cac301524ed452e8ab3057605a457f8a70815301540548ac509ea14b414580a281532aec008802d1572041c5248487216a04540548a7080d32a84008802d00d2047c0068ac51492046c55d81071571046e034811f158a00440168a95068a07f2034c055002200b454a83450622020c52e814f157201a4562845d05a6046a034cac3090a01a20fec0831586121455c80698da216142ec8069149219d485a8a7083f7147400941f5825e004a0f5c0550a21078639088d282f30d442eb4105869a0412026c04d02f1077611085b280930b3c1824035806a0122083c3af020d076e008854683b3189c4c841d7acba12720d0c1a1204d074e0d08d4e83a342d43d541cd8b4a07fa003c0072a0106ee1498d828087001402141b9800a36d20dac2a91bbd06ce1108638804f009c0d941b180da2e020d7c0111a11069e00282f4834b001426d40e9800a03a2087c011021d06860f0855880370fc4008801a833f29741e58aa0833b05241f14199a822064ea2488a6831b0ba401fca5d149200fc55c418ba96a29720bec02d154229741a683cb02f9061e85a8d0882fb16e45624147828e0e8c06b88a8828f2d944c38b428273051c16b813902461b9400881410dae3c2a0a3c2d70272048c3728011028235245c6834b0b161bbc17d8f0f06aa33ba09cc66902722e3a0a1c35505761a3481041398db6049c16b86e5002239fa039c23f13990156173805502be0a8c0a38d6702860b940be8ac3181e03dc0a893c309321e9466a8791069604e40cc8073173105f61738d78828f05f4151814714ba0b9c02a815f157605440088f29062a174475c417d85ce051c55d805502be0b941888499151205f45629671157105f602a814705ce0c44172889c828f0b9c02a8147061a357a0a3c05502fa03840a3417d80aa09fc15180f30d4a114c0be41478572015415180f30d4a3afc34d816882734f0c0a882610f49015602a8005027201540028fa28253282c68f40e9804e06e202ac129005a0b9c16a815101d20a8c0a3805503021c0c0c3834d1e45061e66f87070f15051e01680e9054603cc3528229028e10b475f4147869a051a02ac02d00aa061c1a68aa0830f0154016834d00aa04a401682e705aa05442cd8d150696)))) (q (q (ReplayFast.packedGroup 6 0x359c00d800b003e043c57d83cb29162c2a00fc05b1a2a002c39383e107960d342fc88b911661d1c16a87f70f22350c097829b03e9002e6b480290016007c005802b005e002c0d885f91a2900ae01582b518a100d61a686e88057012c01a8c5103c603cc1be8d1504520d341f587f32172079c0158eb9055209b485a81d10c4a3e1a015c149069a078c079934500261f4415480f9037d00a60158d69006a0144014800b00be2d945c1805d16fd017e028802900fa34541cf834d2ad20d1a028c00b036200d44ea8d14806b002c017cb87003600b2014cd150096006c0f18029005e04ba014c2e91a86359c80f87f911061dfc3fa881f0f8a0e7c33b80b50462085c250822d1dee19bc35881030052096c323869d10f244dc8af8035082e1f6c107404b80162e1a017c01b015600bc016402b801635a400fc00f170d002e005805103920a7c149801f019e077c74a401f80160044149802b0026052400f87990f2200b41418d5a803f014400f402b851615846ad800b02be02046af401f9ab605d4628400b8016007c0f581b901ca007e00580510392012c00f828b03be00ac16a805385523a22015c00b003e0a2c17481c900a20204015401f809601440e480e90016012c02881c903c6082c0228083020a0b5402981cd047e092c12284711eea0c640ec91fb003e0b8a029c2d50b4a012c02881c903c6035418a82a5050e05ac57d404b80a20724067800b01060b540ff802c801701440e4804b09ba002cafc84b500a654bc019826d002659642f7405389ba12d400280330116463406f81088017002c0028e8900a202c4628400b809601440e481e300a6002c74480b1050e0a7402e8c4a8017014456d8afb0162002c585405384da0a8c13684dd094e014c0098ddd00be075c2f6405f8026596402f405389ba129c136820b00f617a40098ddd234209aa025c06500a207240f1804b000a014c08e820b020a024414e829704ea414c1bc958f0399047606780e983be3a1a029c0530e96130c0ef81a48097019402881c901d2047426195f90a9e00e4025411d819e077c74c40e9818e082c2e9406580a20a8415380c700a20a84074806509660474155807b0881047602882a101d201942598033055a463408e42ad855a0a842cf844705390ab602882a101d2019425980330e6622ec6158d5a81d303a4153c20b04421a32150c05103920a8415380cf03be137474342a7800a082c08284b3096e0a8e1518c4d1a2200b4058807d069a369c74142a3890a004c7e19659049e17ba150c05104da47ec14e8485052e3eac14a892f0e1a17f214ec051189a34446ac80b100150a5e2428fa4812309b4002809105a9069674a81a51d0d07fe0408d1f13aa31520d2c2e900fa09b47448b7b1c4904b61368f048173347c04082d480a301440ff82e901720f2c1a6812c817306940288d431a2a0f4415b8665017106960288d691ace06946a140b98172324a0ffc0e500a206e61e582051a8504b60ff8d4281cb004468a405180a20114002802d0542014415488330546020419f8d0a80a30a8415181c900a2001413680ef00fa039468581251c460a7478140e5879646ac1a68d59090a17f2048c091074252d401640918a0200140f18afb00fa52ac32c8e2280a30a8415180511f62370c2428d1107960e840488833025a0ad464740919a22082c0638d59235600b404580bf0066024415381b90782102a028d0ed0c0e01ec31b82a31f6a3e5c7b38d150742014409682b51925014602880e50dee0a5c18b42a79aca344467485b11ab10a961d090bc8547117429c815e8543502414fcd690b5634540088e90853705240e2429985160412146c221020902860508e248513082c074428796ca02c461a428380fa04940ca422f875602c413e822f04190a0611080e8828f1e5c0ae404b8096457409b4111822207ba07ccef501f23a72001c147000509feabe800284fb1aec00140a19b56000a02ac0550141056e0ad800281c7038c001405d80ba000a017c02f000509ee2f5800284f301542f041c5838a000a078c05501e101be02a806e84e31504001426f80aa16fa135c0550b21016e02d8002801f003c001405980b2000a0bdc05502f5099e02a84108437086c001426580aa0a7a03ec07d00050986278800284bb5174001425980aa099212bc05506e5090602a837a825b04b4001423184e2000a116c98d000508ae3968002844b4f0c0014223a652000a10fc2db00050876a71800284332e240014217942e000a109c86f0005084602a84f4841b242c00142059862000a100cf6d000507fea4e800283fb250400141f3a9d6000a0f6c05505990736ad68002837f491c00141a784b2000a0d2cae30005067ea22800283270154a9b418da8c6000a0c5d4cf000505f602a947482eb507c001416d912e000a0aed4070005055ea208002829f0154809414d80aa0bc20a5c05522f9050e02a9180814f029c00140ad815a000a09ac0550a6104060808002816302c400140e181c2000a05ac0b5000502ce05980028207040c00140fd81fa000a07fc0ff000503e607c800280ef01dc001411980aa15da082c055050d03a602a8282818f015414040b992aa000a030c05500c2018c0f940b780aa0ad4109837f28e900fe02a803e81530ae4412409180aa082c14089750baa185c290929c811b) (ReplayFast.packedGroup 6 0xe440a080d51e0a049402640ab8e06081c07140878e420f6c0f090e904c605f2040c0cf01223a22032c17904a500f601e8053869a09347ba403d9a3e00f4027804508de07e402881c308ca004416a80350b0e282c68a8cb1099e16f47d480d5085a05b432783dd04d20c4c61e4051800a300c49b8be0807b00140288c03126e00f2028c051098e0e4435283c500ca3ea2028c1c90312035402681251e06214474382b1016602440438fa8809b352c1098d1e807b00140e481890a7a300c743812510a23c0a008c05300fa014407d801100a601440e48189007a0204092802900a2014c4a6860704a2347c26e834d0099020626e8f0280a7014c15480350442072404080c708c604ec003824b0dd5020604082a900a601440c4843104f23ed40e4885105523a240598091010f0ad423640818552014c02881c9031202042188851000a072413d8e8881030cb4029c0350ac20204043805100a6024605980b11891021e05580810552014401a8221039206241e080ad09d202bc05a823d0172024417b82b5082a021c352849b0a42148c3214091800a06241b193b5012102e617c8140816b16840c28445050902be01a81c9031209340c28141078213a417f86dd082a21c2056c0ab0552014401a81c903121a0c33f80ad0e660564057824d15ea0c9415a84fb00ca3ed2057c2a9110a16bc49786bf260e1332056c281006902ae23c824b000a00d41548221029a09140408051039222142d087350e66148c04382bd011e05c404dc2331d11021e12c829081030aa402880350e4208840e48081010e11e49f3824b038e026c2d085230231021e02882a9010e029e00281c903122144048d53b1805021e02882a905620724067828f002206244288185049a5482040c56100690196216820508d90146041804f80fa023412780290021012e399802929ba130c13685ba806b00d41a683eb0fee1e443a3804b009e0712025c0050e8e004401a834d07d61fd485f879712520e840e4804b015e04bc14582d5180628146ba858d257a3b1c3979511014a029c05681170cca19b433386c703ee0c64215845b20a1012e01a834d07d61fd43cb81f31252352a021c747005500d601a8d2c803f01f43a3801f005100d66368d1e803f093c71840119a5624dc6b9400b8162068a002c0050016007c695400580960012005c00b003e001400881bb18da35ca015c20b0531002e00881c903c600ac005828b01221cac00f8d5501663a52005c00b01c23adc01a81e3003e00440e48d550e5602cc743403584160412015c00500fa002c0c480e103c638c44448ec4803f00140c48011001603842d381e30056007c242807d002600a410c814900f607a431b87a70f4a1dfc40c879101fa021c0ca80a7015a045c2bc8e3f11123b2a00fc02b00860044005806507a21994117801f2812014200fc0430056002c01a80e103c6007c15b80f3085e1a9477d40658056001402580351f5e0a2c684402b80860044002804b006a0a4c0158d09010602e2021c00b000a062407081e300ca0204055802b801600140c480e103c601f4015804281570a2c0418eb710660c54a554081802200d44bc800480cb0044002804b006a02046968c6d00ca3402048c00b01c23b12040c011001600d40f1808102ae019462482b701e6321c352820280cb002c002818901c2169c0f1806503d23cd43d3877f020201f4145812f062a3ba2040c011001603842d380351aae019411580b105763182032c005029205440fa88b4803f00d4008800b07a2007c6244051800a00440978c570102315200fc665045d00160058005043a42e43f9954700210016002815f1a5500160af8011001600d400f802d000a06bc105874700ca12140488161017e022c66f83cf04fa30f488480c7000a078c02880332b1e47da048c00b07fe00a43038f9680cb00d401681af0516057c00f8011001627e40708d1f0b0e05b461e806505ba0582032c0050022002c07081e3141623f46588edf19be03440794051800a002c0708ebb0c0e037a00fc02d006a007c0d740358022002c059820d033e1dec1b28146803f00141444011802201940284011806a007c016801116e1019600f800b04c20ad459f4051803e002c07081e301e61a9406b8ebe806b00d400580e103c60144079804280a3007c0258322806b00d4028805f85523eea028c01f0016169c0258b7100fa08640b4403583e206240a8803500160544070818903c63cd418a8ec4806b002c07081e3005e0c54021402f9e5209b4793402b911201a200fc01b001603842d3802d006a00ac02d8d2b005e30f40288d09003e22c2028c00b01c2097405a877b033e1f141b88365042d007e00580e1008600ac00d802d00b6002c07085a703c6448c052952d04560544036808300fa007a021ceb704da3ae2017c05b030e016c695800b080a0ad463e402b803600b402d87470056010c017807d009634b402f8051056a30f2028c01b005a002c0c580511a12226c09790b9044a01b202fc00b03c603cc352820318f90146aac8d1e8097002c07085a70069010e0058d831a5617c410e402f80160384080402b8e8e006c016800b01c2169c3bc877b217242fc10e818d044a07a46958d2d06ca01b40a4935f03ea3422014c4851f8612147d8826d052d007e7188e250e8e12bc021400b8096)) (q (ReplayFast.packedGroup 6 0x69a001c003002a004434680c1002206b200ac0150022006403880cb0145006600a801105161d1c27e40158006002c59f801500320d340178605171d00be00580111735007e03e8029049e023200ac01100162db45c58b97069a568caac400380060d34008800b002a0fac4dd87f480070054005801116da000c021801e80070044005801500060d3401a8b97171a00bc02e82a90e8e3eea01ac03516ee2e2cad19514806b568ca0840038022002c00a8b6d16c62dbc15a8002805f004401783e302de00d4372853508fa00540c48851027e002405b403587c600540c4803507720d441659581109500d600a801100160d043a38fd4805f00f400ac01100e214942a980cb0e8e1c0c352857d1fa100460088015077a00d43d5802f09a200e409e81330076021402480cb04da028c16a8703009a13b40358998809b1c0c196892f03ca014c1d34049806a00443d5802f002a0ef42689123277600ec09e8133010a147c0e0872104420c9c02482d5009a555c362814f0cbe3ed40db83e512fd0136381832d029624bc03583e5120d0126193813d0266021405d81771876137421c81d5036a170a01dc03500f200be0028be1000a303c002834d005e0fac3f987851806004402e803b00920b540028bbf17f6114c2d1822280930014154809e807700145f7402f802200d40e08015077a1c84110802f0a1e3d6a017c0050076300c0248189009a0b540c08153005d0136002800b017a012e15a8bac809300145eb403b800a00d400a801100160124025808117ae00141a684430d8a239c37a806d056a00ec5d6404b88861b749a2861503820ef43908f5b056a077445b4049806a4c2c15e4039a68a147c3e89122806b002c5b8800b171e002c5cc834d07d61fe43bf87f5106a017400a80350022002c5be80390552036c15a82b101ae3ed201cc58305aa00f41ed839101aa03fc1fd8ec0806b00144c74015800a002c0c48015180600d40a08b2301b23c0c0968f0c806b00440e0872104420624891937d03a6376caf5810d1b26125408c4015802a147c0d081d3264a0cb200ac0190096006401a801505a900d61a68189276a3292008c00b002200d4024803916e2012e0c4834d002a0b549da83631b4a09b47ba40158016140400a819d007900561a6801509ce065a024c005006a263a01cc3bd007201241ed83e303c20d4416583910656027408d8ded02f9012601a8039077a00440058189007a01241d28061012654bc5cc80290096094410a4049802201f40344039806a020c01c803d801605543f840398106070c1de872104420f6c1f181e100ca0e44317825706621a14a324035800a00e41a683c3006a13441f587f70ec61e443fa8c0303821c841108189181e017414590b5224605949dd8bad014a04540cb8149007a2f3c0bd86d708d64ce42478fab08664ec434f403d84a60af201ac005007200d4601803d0106001402e8c0e807b00d416a8005069a0fac3f98bd717f620f40a991348073020401ac51f0225004645880108033002c5b8401180162dc4008800b11622e6402e828b0519004600588b1171d002e0028019126e0d3400882d5001601d41f587f70f22300c23b8153029233c492a80d5037d006600882d5003204a40264019807a002c00880350e4208840e48189077a01440e1804f0072006402b4039806a004416a803d009e442468f86c5228217d200cc0390082032400c849104de02640f6935909de0e640a18049049256ba027c0b1014a30f401e801105aa00d4884804f1a3d013601e801105aa00d4655804d014a02c46109109009f1b14055812a809b0014005805700722f0c01e807500220b5401a81c9031232ac1fe85f50f321e4441b819b032a100c4a781490d8a495488491d8807b072401e80cf0122015a01ec00b00ea00f449b82711a9500f601a83c1001601d400882d50392062468f8125007a3424059827f0f321e4441b819b08061b1438880570a863ec4428826d1e2100f6684800b009e11ec05980ad00ad002e01e804d069a24dc1f587f50f2e05746a5804d069a0fac3fa87c50f2e1fcc41e893700220b5401e8051009e00d40e4807f018602c400582010436332c2a4854b022a0ef484c8cf10596078412a827704120d44180407f869a0fac3fb87630fea1e5c49b91090d8a3e04678807f014a068c0e5825f199501fe342828b063201fc20d84f2809b00f400882d5006a013405391090d8a04ac68f40a78392574c026803d00ae029c056c1c90312347c428953a814f00d41e0801105aa07240c48d1f10a2049409586c50a8609b478140579d123a541368e86809b00f402881c300220b5401a8d1f024a282ca74812b0f361e6436287c90f220d9c61e8cb119be0ef422f835107b60b2c3328056807b0e84028803d009e004416a80350442013414580a70d0a02ac05280c5015a091c078831d088a3fb2056c01105aa103428c8d1e815700d488486c50d0a013c14583a106da004416a81bd098a347c2448587024a158c68a40a787560e8461e404d874234241d0801105aa40542c583a106da014400882d5037a0f6c1c880d5009a09fc3ca8acd1a29021e3fa879703e502060028be0807b013c0e4803d051611d405380870101029e00281c91806029c49b853d1d11021e00882d51b86013c14580350392062405583db010e) (q (ReplayFast.packedGroup 6 0x22000c00101de0014005828b001a00241a9800f00224ea40b38deb0ab6167c07a81308023000c002800b00120d4c14582d5007e14a42fd400f801a002c1458032801b0004002800d005a0d4c04580f6801b002c145824f00510016005800f0516000c002800900362f845998bef010e0032007c0050006303c5f08bfb001a1fe44418567177e000c0028be10012006c00687f50f2e2ccc6018175009500360008005001a00b400d8bdd166500360008005078a0d945698f6b005a0fac1ac919906922f3c1658ded04a64cd460184d7001a1e7c45394111822088439083bd00aa3c1a006c001000a00b400d8b330b0e05d40e7825f1759002e001800704810026000802c800f0004077400382be0006001800b023e001c00482a9116a003400084870e0624bc0aa83690dea041c678400b800e003400482a90031001e002800d000600042438007031210c4005800f197e026c00580070002003421881890006121c0078cbf056e03b4050400b8016003e105800e8017000c15d8007000206140018211090e04e4067835b0015003e0008007000601bc0c2400d80060aec001800d023e003c3728001000e0044009834b19aa335c00a8e2d03223c2a00ac0030002121c1a08157046d004e37280030002121c7bf834105b23c041e48157024500461aa8002801b0034001800f06aa0014601801100023c02008c005000600042438428801f000c00083b1069e132c165800f0026000a006c00306720044002834b1806000c00084871646003409282bb057208841e88437076e0a4c6cf836b0c2a1b9c0a1948f1bf50046008801385261262008c2cb00060ec40009269001f530411c8020801b00141a58c03000600042438b2318da335a000c001001301f4003808c800300440018013076200240078293000e062400a82a90106561442881fd0002454c56f917f07a60d3c1659581001a50bc22a40018002000a00ac003001e0024009801903b6134c165834f00220ec414981892b0a44f48e8830304722732009c0030312016c0a0400180020fdc04a4001800e000c70a83f7000100361548083035604dc2958521046a06a413282ed05e60332004c003090600340c4917f00120072007c189001e0504008c05b0005003e001805b001e0044001834f031256148b384830031004600980030762552400781892b0a474400a8041002e00440ee8019240e076a00bc00f0056042a00ac2bb0005004e00183b12a92003c0858189086e0aecac2804123a200ac008c005000e08cc06e868d1cfa38340c78e96801f000c1d8800f05f2552402f929b1f76001c0c4801315be146c22b8448801f017c7dd800307620624007954900220a5403d863700422b7c009401183f625f2007c35b0005001e00380170022005404780890312471c0a083f3044e099c26f40078006016c001835b002e005400882a9011e02240078189000e45fcaf4813b04ce11a48e44017802a00441548003001e005c1ad8245060d004600280110006003c21b801f0046011c785800500060044007801f0046016c24f40238762265c00c401f8006004402d800f03124b0c125814107620064165823b1399005e0028003090e0044601800f086e062402381211e35003e001805b001e007c89e861d0006005c00a8dd10996023c0c4917f00e5007e0028003002e0ec400a801f0552003c008829303660ae4229908a802f003c00b8002803f000c00787030d6e005c00f92271399007e001800f002e1c0c00892c30045005e9d8801e801f00440018189001e00641e9801702fe0b441aa823f065d005e0018011001e006400a80170dca0884149814c801f005415480110312003c017856108c60444299402f801e005415486e5005e14cc6bb8162805f000c008818900c6452c8a482450949003e001800f0dca005c0b98003069e0ec402d8245000e49a2007c0150552000c00783d10ac21854231853303de05cc35c80070dce008e12284ca803f1b9495183b70526188200ac0050006062400882b9049e54a422986a5002a0a4c84a84850b963bea00ac0050006016c0088c03049e00a400a40198fe2001426c4015800a00445978c6d1819004600a800300220064041848303120ae407540118006003408f8139000610240c480a90006120c00880190312020ca37801d88120ae403340198006120c204816f002a01140118471012d00460088015800610240c480a88023000c00683d70326120c08f8189011e45fc00883b106b60914127951324d20c1c0c195a10552173a008c003081200348db82bb0017000c08f800d0d1a24941398e8c8007001400580110006300c00a8019181e00141a683eb0fea42fca088b3101a600141dd834d07d61fdc3c8801f05ae065c0cd8149005e0d44126823d04862f540a9806d05523ec45fc8647076a3d9c7ab80a5003a087c3d687b700b100be7ba809504da3e0a00cc00301010056002800318060044005804717c200141a680150b0600640cc8c0d179a0fac093801f11ce1fd424581970dda20d40a48f7909f201b427182a9026900660028b230ed62cc200ac005002a30343b58cd4802b00141a683eb003e1fd43fb87c50fb220d485f87910ec6504438c8943179a191c324812708a2039c1ce82eb03360b0c162951b006e01dc40088090ea21d4c3af91870cd6) (ReplayFast.packedGroup 2 0x200241af800e80030014000800300160512002c00d0012001c0134003801a0094002400180064c9400080091bd60012007c001000a00c4004400d800200240b380048007000400493a900090006001800b00020034002870305aa24bc1d381550dea056c555400d80120d4c002400b8036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32768 : (runProg 6 (evenMask 217) (s32768,get4 s32768 0) p32768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32768 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z7697 u40 40),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4667 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5296 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6636 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3828,(R Z7821 u44 44),(R Z164 u20 20)⟩,⟨(R u88 Z1122 88),(R (R Z4830 u72 72) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,(R Z5552 u106 106),Z1867,Z1867⟩,⟨Z2777,(R (R Z6933 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4134,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1354,(R (R Z5011 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2189,(R Z5718 u106 106),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z561,Z4426,Z561,Z561⟩,⟨(R u93 Z1485 93),(R Z5166 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3397,(R (R Z7442 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7724,(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1761,Z5432,Z1761,Z1761⟩,⟨Z2574,(R (R Z6784 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1947 u40 40),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7030 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z469,Z4182,Z469,Z469⟩,⟨Z1383,Z5059,Z1383,Z1383⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z595,(R (R Z4512 u63 63) u127 127),Z595,Z595⟩,⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7762 u64 64),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z4757 u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1814 u103 103),(R Z5473 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6831 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,(R Z4042 u72 72),Z290,Z290⟩,⟨(R u29 Z1255 29),(R (R Z4899 u72 72) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5630 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2939 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4240 u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1419,Z5103,Z1419,Z1419⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5792 u103 103) u120 120),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3209,(R Z7372 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4563 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z5235,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2467,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2467,Z2467⟩,⟨Z3524,(R (R Z7477 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7795 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4800 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R Z5508 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R Z6863 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4087,Z309,Z309⟩,⟨Z1323,(R Z4972 u106 106),Z1323,Z1323⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5671 u63 63) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7147 u40 40),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z542,Z4362,Z542,Z542⟩,⟨(R u84 Z1456 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2314 109),(R Z5830 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,(R (R Z7412 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z722,(R (R Z4619 u63 63) u127 127),Z722,Z722⟩,⟨Z1606,(R (R Z5267 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6538 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,(R Z7580 u40 40),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7707 u40 40),(R u65 Z20 65)⟩,⟨Z883,(R (R (R Z4671 u63 63) u106 106) u127 127),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6708 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3840,(R Z7828 u44 44),(R u84 Z177 84)⟩,⟨(R u88 Z1133 88),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1871,(R (R Z5559 u103 103) u106 106),Z1871,Z1871⟩,⟨(R Z2782 u120 120),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,(R (R Z5028 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z5724 u63 63) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3051 u127 127),(R (R Z7197 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z565,(R Z4444 u106 106),Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z5173 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z5998 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7740 u64 64),(R u1 Z38 1)⟩,⟨Z962,(R Z4733 u72 72),Z962,Z962⟩,⟨Z1770,(R Z5439 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z250,Z3881,Z250,Z250⟩,⟨(R u88 Z1179 88),(R (R Z4872 u72 72) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,(R (R Z5597 u63 63) u127 127),Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7060 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4187 u63 63) u127 127),Z476,Z476⟩,⟨Z1404,(R Z5065 u103 103),Z1404,Z1404⟩,⟨Z2234,(R (R Z5746 u63 63) u127 127),Z2234,Z2234⟩,⟨(R Z3179 u64 64),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,Z4530,Z605,Z605⟩,⟨(R u29 Z1507 29),(R Z5218 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7771 u40 40),(R u65 Z70 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1821,(R (R Z5480 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u60 Z2639 60),(R Z6841 u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1273 29),Z4907,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1976,(R Z5636 u106 106),Z1976,Z1976⟩,⟨(R u60 Z2949 60),Z7105,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z512,(R (R Z4250 u63 63) u127 127),Z512,Z512⟩,⟨(R u60 Z1426 60),Z5110,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R Z5800 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7379 u44 44),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5242,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,(R (R Z6326 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3531,(R (R Z7481 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R (R Z7800 u40 40) u44 44),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R Z4806 u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z5524 u103 103),Z1854,Z1854⟩,⟨Z2737,(R (R Z6868 u44 44) u64 64),Z2737,Z2737⟩⟩,⟨⟨Z340,(R Z4095 u106 106),Z340,Z340⟩,⟨Z1330,(R (R Z4978 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R (R Z5683 u103 103) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2997 u106 106),(R (R Z7151 u40 40) u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z546,(R (R Z4367 u63 63) u127 127),Z546,Z546⟩,⟨(R u29 Z1470 29),Z5142,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7418 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z746 u16 16),(R Z4627 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5278 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6570 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R (R Z7605 u40 40) u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7711 u40 40) u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R (R Z4691 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1729,(R (R Z5312 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3860,(R (R Z7832 u44 44) u64 64),(R u84 Z187 84)⟩,⟨Z1146,(R Z4844 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5564 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R Z6943 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R Z4159 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1368,Z1368⟩,⟨Z2219,(R (R Z5728 u103 103) u120 120),Z2219,Z2219⟩,⟨(R u60 Z3067 60),(R Z7266 u40 40),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,(R (R Z4466 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1494 93),(R Z5179 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,(R (R Z7451 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R Z7745 u40 40),(R u1 Z42 1)⟩,⟨(R u84 Z972 84),(R Z4738 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1788,Z5449,Z1788,Z1788⟩,⟨(R u113 Z2602 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,(R Z4014 u72 72),Z261,Z261⟩,⟨(R u88 Z1184 88),(R (R Z4881 u72 72) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,(R (R Z5607 u63 63) u127 127),Z1960,Z1960⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7068 u16 16) u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z488,Z4202,Z488,Z488⟩,⟨Z1409,Z5071,Z1409,Z1409⟩,⟨Z2238,(R (R Z5764 u103 103) u120 120),Z2238,Z2238⟩,⟨Z3183,(R (R Z7304 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z612 u80 80),(R Z4538 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z5224,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z6308 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3491,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R (R Z7775 u40 40) u64 64),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),(R Z4773 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5487 u63 63) u103 103) u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u84 Z2670 84),(R Z6849 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z298,Z4055,Z298,Z298⟩,⟨(R u93 Z1292 93),(R (R Z4920 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1998 u40 40),(R (R Z5646 u63 63) u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z2958 60),Z7126,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨(R u84 Z1441 84),Z5116,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2301 45),Z5809,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,(R (R Z7400 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u16 16),(R Z4592 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5250 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R (R Z6334 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3540,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R (R Z7807 u40 40) u64 64),(R u65 Z130 65)⟩,⟨Z1102,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1102,Z1102⟩,⟨Z1859,Z5530,Z1859,Z1859⟩,⟨Z2747,(R Z6877 u64 64),Z2747,Z2747⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4114,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R Z4990 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2145,(R (R (R Z5692 u63 63) u106 106) u127 127),Z2145,Z2145⟩,⟨(R u60 Z3003 60),(R Z7155 u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z551,Z4378,Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R (R Z5848 u106 106) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3355,(R (R Z7434 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4645 u63 63) u103 103) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1641 88),(R (R Z5285 u103 103) u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2516 113),(R Z6606 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R Z7610 u40 40),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7715 u44 44),(R u65 Z28 65)⟩,⟨Z934,(R (R Z4707 u63 63) u127 127),Z934,Z934⟩,⟨Z1737,(R Z5424 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6778 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7842 u64 64),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z4852 u72 72) u106 106),Z1167,Z1167⟩,⟨Z1930,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1930,Z1930⟩,⟨Z2794,(R (R Z7009 u40 40) u44 44),Z2794,Z2794⟩⟩,⟨⟨Z462,(R Z4164 u106 106),Z462,Z462⟩,⟨Z1376,(R (R Z5050 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2223,(R Z5733 u106 106),Z2223,Z2223⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7274 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4486 u106 106),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R Z6138 u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3454,(R (R Z7455 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7749 u44 44),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1800,Z5458,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6810 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,(R (R Z4023 u72 72) u106 106),Z267,Z267⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1967,Z5623,Z1967,Z1967⟩,⟨(R u113 Z2927 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4218,Z499,Z499⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨Z2273,Z5781,Z2273,Z2273⟩,⟨Z3205,Z7351,Z3205,Z3205⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4551 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6314 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3500,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7781 u44 44) u64 64),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R Z4779 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,(R Z5499 u120 120),Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R Z6859 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z303,Z4074,Z303,Z303⟩,⟨Z1309,Z4952,Z1309,Z1309⟩,⟨(R Z2002 u40 40),(R Z5655 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2963,(R Z7137 u40 40),Z2963,Z2963⟩⟩,⟨⟨Z532,(R Z4338 u103 103),Z532,Z532⟩,⟨(R u84 Z1447 84),Z5122,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2306 45),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,(R (R Z7406 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z718 u80 80),(R Z4608 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5259,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R Z7530 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z152,Z3820,(R (R Z7817 u40 40) u64 64),Z152⟩,⟨(R Z1117 u24 24),(R Z4824 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨Z2754,(R (R Z6902 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z354,(R (R Z4119 u63 63) u127 127),Z354,Z354⟩,⟨Z1349,(R (R Z5001 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2159 u44 44),(R (R Z5701 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3025 u63 63),Z7167,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z557,(R (R Z4418 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1480 29),Z5159,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2329,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2329,Z2329⟩,⟨Z3392,(R (R Z7438 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z776,(R Z4656 u106 106),Z776,Z776⟩,⟨(R Z1655 u80 80),(R Z5290 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3617,(R (R Z7617 u44 44) u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R Z7704 u64 64),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6644 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3829,(R (R Z7822 u44 44) u64 64),(R Z165 u20 20)⟩,⟨(R u88 Z1124 88),(R (R Z4831 u72 72) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1868,Z5554,Z1868,Z1868⟩,⟨Z2778,(R (R Z6935 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4138,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1355,(R (R Z5020 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2204,Z5719,Z2204,Z2204⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z562,Z4434,Z562,Z562⟩,⟨(R u93 Z1486 93),(R (R Z5168 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7731 u64 64),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R (R Z4730 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1762 u106 106),Z5434,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R u88 Z1175 88),(R Z4863 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1948 u40 40),(R (R Z5586 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7053 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4183,Z471,Z471⟩,⟨Z1389,Z5060,Z1389,Z1389⟩,⟨Z2231,(R (R Z5742 u63 63) u127 127),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,Z4514,Z599,Z599⟩,⟨(R u29 Z1504 29),Z5213,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),Z6287,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3462,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R Z7767 u64 64),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4760 u72 72) u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1815,(R Z5474 u106 106),Z1815,Z1815⟩,⟨Z2626,(R Z6832 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z291,(R (R (R Z4045 u63 63) u72 72) u127 127),Z291,Z291⟩,⟨(R u29 Z1260 29),(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1973,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1973,Z1973⟩,⟨Z2942,(R (R Z7080 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z509 u106 106),Z4245,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1420 60),Z5104,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3306,(R Z7373 u40 40),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4574 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),Z5236,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2469,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2469,Z2469⟩,⟨Z3527,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R (R Z7797 u40 40) u44 44),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z4801 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,⟨Z2731,(R Z6864 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z310,(R Z4091 u103 103),Z310,Z310⟩,⟨Z1327,Z4974,Z1327,Z1327⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨(R Z2994 u124 124),(R Z7148 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z543,Z4363,Z543,Z543⟩,⟨(R Z1462 u124 124),Z5139,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R (R Z7414 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z724,(R (R Z4620 u63 63) u127 127),Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5270 u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),(R Z6542 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R Z7589 u40 40),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7708 u40 40),(R u65 Z21 65)⟩,⟨Z901,(R (R (R Z4672 u63 63) u106 106) u127 127),Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5306 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3850,(R (R Z7829 u44 44) u64 64),(R u84 Z181 84)⟩,⟨(R u88 Z1135 88),(R Z4838 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 Z1873 45),(R Z5560 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2783 u120 120),(R (R Z6940 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R (R Z5029 u103 103) u106 106),Z1359,Z1359⟩,⟨(R Z2212 u44 44),(R (R Z5725 u103 103) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3054 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z567,Z4452,Z567,Z567⟩,⟨(R u93 Z1491 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6012,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3430,(R (R Z7447 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R (R Z7741 u40 40) u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z967 84),(R Z4734 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1782,Z5441,Z1782,Z1782⟩,⟨(R u49 Z2590 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,(R Z3946 u106 106),Z255,Z255⟩,⟨(R u88 Z1180 88),(R Z4874 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,(R Z5601 u106 106),Z1954,Z1954⟩,⟨Z2841,Z7065,Z2841,Z2841⟩⟩,⟨⟨Z478,(R (R Z4188 u63 63) u127 127),Z478,Z478⟩,⟨Z1406,(R Z5066 u106 106),Z1406,Z1406⟩,⟨Z2235,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R (R Z7301 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z606,Z4533,Z606,Z606⟩,⟨(R u29 Z1508 29),Z5220,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R Z6299 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7772 u40 40),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z4769 u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1822,(R (R Z5481 u103 103) u106 106),Z1822,Z1822⟩,⟨(R u60 Z2645 60),Z6843,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z295 u72 72),Z4050,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),Z4910,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1994,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1994,Z1994⟩,⟨(R u60 Z2950 60),(R Z7106 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z513,(R (R Z4251 u63 63) u127 127),Z513,Z513⟩,⟨(R u60 Z1429 60),(R Z5111 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7382 u44 44) u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4587 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5243 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2478,(R (R Z6328 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3533,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7801 u40 40) u44 44),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R Z4808 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1855,(R Z5525 u106 106),Z1855,Z1855⟩,⟨Z2738,Z6869,Z2738,Z2738⟩⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,⟨Z1333,Z4979,Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R Z5685 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7152 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z547,(R (R Z4368 u63 63) u127 127),Z547,Z547⟩,⟨(R u29 Z1471 29),Z5143,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,(R (R Z7420 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z747 u16 16),(R Z4628 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5281 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6574 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7607 u40 40),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R Z7712 u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),(R (R Z4692 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1730,Z5419,Z1730,Z1730⟩,⟨(R u113 Z2552 113),(R Z6771 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z7836 u64 64),(R Z189 u72 72)⟩,⟨Z1148,(R Z4847 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2790,(R (R Z6944 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z455,(R Z4160 u103 103),Z455,Z455⟩,⟨Z1369,(R Z5037 u106 106),Z1369,Z1369⟩,⟨Z2220,(R Z5730 u103 103),Z2220,Z2220⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7267 u40 40),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4467 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z6070 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3437,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R Z7746 u40 40),(R u1 Z43 1)⟩,⟨Z979,(R Z4739 u72 72),Z979,Z979⟩,⟨Z1789,(R (R Z5453 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6799 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,(R (R Z4019 u72 72) u103 103),Z262,Z262⟩,⟨Z1200,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1200,Z1200⟩,⟨Z1962,(R (R Z5616 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4206,Z491,Z491⟩,⟨Z1410,(R (R Z5072 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2239,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2239,Z2239⟩,⟨Z3195,(R (R Z7305 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z613 u80 80),(R Z4539 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5227 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3495,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R Z7776 u44 44),(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),(R Z4775 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5492 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6855 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4062,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z4924,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1999 u40 40),(R Z5648 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z2959 60),(R Z7127 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z522,Z4326,Z522,Z522⟩,⟨Z1442,Z5118,Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R (R Z7402 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z4594 u106 106),Z696,Z696⟩,⟨(R u93 Z1580 93),Z5253,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),(R (R Z6336 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3542,(R (R Z7486 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7809 u40 40),Z139⟩,⟨Z1113,(R Z4814 u72 72),Z1113,Z1113⟩,⟨Z1860,(R (R Z5531 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2748,(R Z6880 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4115,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,Z4991,Z1343,Z1343⟩,⟨Z2156,(R (R Z5697 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u60 Z3008 60),(R Z7156 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z554,Z4386,Z554,Z554⟩,⟨(R u29 Z1475 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R (R Z7435 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1643 88),(R Z5286 u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2517 113),(R Z6613 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7611 u40 40) u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3658,(R Z7716 u44 44),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4708 u63 63) u127 127),Z936,Z936⟩,⟨Z1751,(R Z5427 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R Z7845 u64 64),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),(R Z4854 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R Z5576 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2797,(R Z7017 u44 44),Z2797,Z2797⟩⟩,⟨⟨Z463,Z4170,Z463,Z463⟩,⟨Z1377,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1377,Z1377⟩,⟨Z2224,(R (R Z5734 u106 106) u120 120),Z2224,Z2224⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7275 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4506,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1500,(R (R Z5192 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2382,Z6155,Z2382,Z2382⟩,⟨Z3455,(R (R Z7456 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R Z7750 u44 44),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R Z4751 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1811,Z5459,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R Z6811 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,(R (R Z4024 u72 72) u106 106),Z281,Z281⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1968,(R (R Z5624 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u113 Z2928 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,(R Z4222 u103 103),Z502,Z502⟩,⟨Z1414,(R Z5098 u120 120),Z1414,Z1414⟩,⟨Z2275,(R (R Z5782 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3206,(R Z7354 u40 40),Z3206,Z3206⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4552 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5231 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z6315 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3503,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7786 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),(R Z4782 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6860 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z4078,Z305,Z305⟩,⟨Z1315,(R Z4958 u103 103),Z1315,Z1315⟩,⟨Z2067,(R Z5656 u106 106),Z2067,Z2067⟩,⟨Z2965,Z7141,Z2965,Z2965⟩⟩,⟨⟨Z536,(R Z4342 u106 106),Z536,Z536⟩,⟨(R u84 Z1450 84),Z5125,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2307 45),(R (R (R (R Z5822 u63 63) u103 103) u106 106) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,(R (R Z7408 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),Z4615,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5261 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7538 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z154,Z3823,(R Z7818 u44 44),Z154⟩,⟨(R Z1118 u24 24),(R (R (R Z4825 u63 63) u72 72) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,Z5540,Z1864,Z1864⟩,⟨Z2759,(R (R Z6917 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4120 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1350,(R Z5004 u103 103),Z1350,Z1350⟩,⟨(R Z2160 u44 44),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3041,(R Z7169 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z558,(R (R Z4419 u63 63) u127 127),Z558,Z558⟩,⟨(R u29 Z1481 29),Z5163,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2330 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,(R (R Z7439 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4659 u106 106) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1659,Z1659⟩,⟨Z2522,(R (R Z6628 u40 40) u64 64),Z2522,Z2522⟩,⟨Z3618,Z7618,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7705 u40 40) u44 44),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4669 u63 63) u106 106) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5302 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6650 u44 44) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3830,(R Z7823 u44 44),(R u84 Z175 84)⟩,⟨(R u88 Z1125 88),(R Z4833 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1869,Z5557,Z1869,Z1869⟩,⟨Z2780,(R (R Z6937 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨Z1356,(R Z5022 u106 106),Z1356,Z1356⟩,⟨Z2209,Z5720,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R (R (R Z7195 u16 16) u44 44) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z563,(R Z4442 u106 106),Z563,Z563⟩,⟨(R u93 Z1487 93),(R Z5170 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R (R Z7444 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R Z7732 u64 64),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R (R Z4731 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1763 u106 106),(R Z5435 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u88 Z1177 88),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1950 u40 40),Z5587,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7055,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨Z2232,(R Z5743 u120 120),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z600,Z4518,Z600,Z600⟩,⟨(R u29 Z1505 29),(R Z5214 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R Z7768 u64 64),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4761 u72 72) u106 106),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1817 u103 103),Z5475,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z292,(R (R (R Z4046 u63 63) u72 72) u127 127),Z292,Z292⟩,⟨(R u29 Z1261 29),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1974,(R Z5633 u106 106),Z1974,Z1974⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u106 106),Z4247,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1423 60),(R Z5108 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5796 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7376 u40 40) u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4582,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5239 u103 103),Z1553,Z1553⟩,⟨Z2472,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2472,Z2472⟩,⟨Z3528,(R (R Z7479 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7798 u40 40) u44 44),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z4802 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R (R Z5520 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2734,(R Z6865 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z320,(R Z4092 u103 103),Z320,Z320⟩,⟨Z1328,(R Z4975 u120 120),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7149 u40 40),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z544,(R (R Z4365 u63 63) u127 127),Z544,Z544⟩,⟨(R u29 Z1468 29),(R Z5140 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z741,(R (R Z4623 u103 103) u106 106),Z741,Z741⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5273 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6544 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,(R Z7590 u44 44),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7709 u40 40),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R (R Z4689 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R Z5308 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3854,(R Z7830 u44 44),Z182⟩,⟨(R u88 Z1136 88),(R (R Z4841 u72 72) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z1885 45),(R Z5561 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2784 u120 120),(R (R Z6941 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R Z5030 u103 103),Z1360,Z1360⟩,⟨Z2217,(R Z5726 u103 103),Z2217,Z2217⟩,⟨(R u60 Z3056 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z568,Z4462,Z568,Z568⟩,⟨(R u93 Z1492 93),(R Z5176 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6030,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3432,(R (R Z7448 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7743 u40 40),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),(R Z4736 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1783,(R (R Z5442 u63 63) u127 127),Z1783,Z1783⟩,⟨(R u49 Z2591 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z258,(R Z3976 u72 72),Z258,Z258⟩,⟨(R u88 Z1182 88),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7066,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z483,Z4194,Z483,Z483⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨Z2236,(R (R Z5752 u63 63) u127 127),Z2236,Z2236⟩,⟨(R Z3181 u64 64),(R (R Z7302 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z607,Z4535,Z607,Z607⟩,⟨(R u29 Z1509 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7773 u40 40),Z88⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4770 u72 72),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1828,(R (R Z5484 u103 103) u120 120),Z1828,Z1828⟩,⟨(R Z2651 u20 20),(R Z6847 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z296 u72 72),Z4051,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4913 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1995,(R (R Z5642 u63 63) u127 127),Z1995,Z1995⟩,⟨Z2952,(R Z7120 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z516,(R (R Z4252 u63 63) u127 127),Z516,Z516⟩,⟨(R u60 Z1432 60),Z5113,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7383,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4588 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1564 29),Z5245,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,(R (R Z6330 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3534,(R (R Z7483 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3787,(R (R (R Z7802 u40 40) u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z1091,(R (R Z4809 u72 72) u120 120),Z1091,Z1091⟩,⟨Z1856,Z5527,Z1856,Z1856⟩,⟨Z2745,(R Z6873 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R Z347 u72 72),(R Z4106 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1336,Z4980,Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7153 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z548,Z4370,Z548,Z548⟩,⟨(R u29 Z1472 29),(R Z5144 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R Z5845 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R (R Z7421 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4636 u103 103) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5283,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6576 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R Z7608 u40 40),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R Z7713 u44 44),(R u65 Z26 65)⟩,⟨(R u84 Z923 84),(R (R Z4705 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6772 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R Z7839 u64 64),(R u1 Z195 1)⟩,⟨Z1160,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1160,Z1160⟩,⟨(R Z1920 u103 103),(R Z5567 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2791,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z459,(R Z4162 u106 106),Z459,Z459⟩,⟨Z1370,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1370,Z1370⟩,⟨Z2221,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7271 u40 40) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4468 u63 63) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3451,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7747 u40 40) u64 64),(R u1 Z44 1)⟩,⟨Z980,(R (R Z4743 u72 72) u103 103),Z980,Z980⟩,⟨Z1791,(R Z5456 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,(R (R Z4020 u72 72) u103 103),Z263,Z263⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4884 u72 72) u106 106),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1963,Z5620,Z1963,Z1963⟩,⟨Z2916,(R (R Z7073 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z496,Z4210,Z496,Z496⟩,⟨Z1411,Z5088,Z1411,Z1411⟩,⟨Z2240,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2240,Z2240⟩,⟨Z3197,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z614 u80 80),Z4546,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5228 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z6311 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3496,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7777 u44 44),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z4776 u72 72) u103 103),Z1042,Z1042⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5493 u63 63) u106 106) u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2681,(R (R Z6856 u40 40) u44 44),Z2681,Z2681⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1304,(R Z4929 u103 103),Z1304,Z1304⟩,⟨(R Z2000 u40 40),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 Z2961 60),(R Z7130 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z529,Z4331,Z529,Z529⟩,⟨(R u84 Z1444 84),(R Z5119 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2303 45),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4595 u106 106),Z714,Z714⟩,⟨(R u93 Z1581 93),Z5256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2486 u80 80),(R (R Z6338 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3543,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z7813 u40 40),Z141⟩,⟨Z1114,(R (R Z4819 u72 72) u106 106),Z1114,Z1114⟩,⟨Z1861,Z5533,Z1861,Z1861⟩,⟨Z2749,(R Z6882 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4117 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,(R Z4994 u103 103),Z1345,Z1345⟩,⟨(R Z2157 u44 44),(R Z5698 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3009 60),(R (R Z7157 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,(R Z4392 u103 103),Z555,Z555⟩,⟨(R u29 Z1476 29),(R Z5157 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1647 88),(R Z5287 u103 103),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2518 113),(R Z6615 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R Z7612 u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R (R Z7717 u44 44) u64 64),(R u65 Z30 65)⟩,⟨Z953,(R (R (R Z4718 u63 63) u120 120) u127 127),Z953,Z953⟩,⟨(R Z1759 u106 106),Z5429,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7851 u64 64),(R u65 Z232 65)⟩,⟨(R Z1171 u24 24),(R (R Z4855 u72 72) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1945 u40 40),(R (R Z5580 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2813 u63 63),(R (R Z7021 u44 44) u64 64),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z465,(R Z4174 u120 120),Z465,Z465⟩,⟨Z1380,(R (R Z5056 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2225,(R Z5736 u106 106),Z2225,Z2225⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7277 u44 44) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z593,(R (R Z4510 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1501 29),Z5208,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,(R (R Z7458 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R (R Z7753 u44 44) u64 64),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z4753 u72 72),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1812 u103 103),(R (R Z5463 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6813,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R Z4032 u72 72),Z282,Z282⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4896 u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1969,(R (R Z5625 u103 103) u106 106),Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,(R Z4224 u103 103),Z506,Z506⟩,⟨Z1416,Z5100,Z1416,Z1416⟩,⟨Z2277,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2277,Z2277⟩,⟨Z3207,Z7356,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4555,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z5233,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z6316 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3505,(R (R Z7474 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R Z7790 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R (R Z5502 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R Z6861 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z306,Z4083,Z306,Z306⟩,⟨Z1321,(R (R Z4965 u63 63) u127 127),Z1321,Z1321⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5658,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2979,(R Z7144 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z539,(R Z4343 u106 106),Z539,Z539⟩,⟨Z1451,(R (R Z5126 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3327,(R (R Z7409 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4617 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,(R (R Z7551 u44 44) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7819 u44 44),Z159⟩,⟨(R Z1119 u24 24),(R Z4827 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,(R (R Z5541 u63 63) u127 127),Z1865,Z1865⟩,⟨Z2768,Z6927,Z2768,Z2768⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4122,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1352,(R Z5005 u106 106),Z1352,Z1352⟩,⟨Z2161,(R (R Z5707 u63 63) u127 127),Z2161,Z2161⟩,⟨Z3045,(R Z7171 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z559,(R (R Z4420 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1483 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z5864 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,(R (R Z7440 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4660 u106 106) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6630 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,(R Z7689 u40 40),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7706 u40 40),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4670 u63 63) u106 106) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5303 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z3835,(R Z7824 u44 44),Z176⟩,⟨(R u88 Z1132 88),(R Z4836 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1870,(R (R Z5558 u63 63) u127 127),Z1870,Z1870⟩,⟨(R Z2781 u120 120),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5024,Z1357,Z1357⟩,⟨(R Z2210 u44 44),Z5723,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R Z4443 u106 106),Z564,Z564⟩,⟨(R u93 Z1489 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z5971 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3424,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R Z7734 u44 44),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R (R Z4732 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R Z5436 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R u88 Z1178 88),(R (R Z4869 u72 72) u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1951,Z5593,Z1951,Z1951⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7057,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4186 u63 63) u127 127),Z475,Z475⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨Z2233,Z5745,Z2233,Z2233⟩,⟨Z3158,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z601,(R Z4522 u103 103),Z601,Z601⟩,⟨(R u29 Z1506 29),(R Z5215 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3464,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R (R Z7769 u40 40) u44 44),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z4766 u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u60 Z2633 60),(R Z6840 u40 40),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z293,(R (R (R Z4047 u63 63) u72 72) u127 127),Z293,Z293⟩,⟨(R u29 Z1267 29),Z4904,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R (R Z5634 u106 106) u120 120),Z1975,Z1975⟩,⟨(R u60 Z2947 60),Z7096,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4249 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1425,Z5109,Z1425,Z1425⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5797 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7378 u44 44),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4583,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5240 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2473,Z2473⟩,⟨Z3530,(R (R Z7480 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R (R Z7799 u40 40) u44 44),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z4804 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5523,Z1853,Z1853⟩,⟨Z2736,(R Z6866 u44 44),Z2736,Z2736⟩⟩,⟨⟨Z323,(R Z4094 u106 106),Z323,Z323⟩,⟨Z1329,Z4977,Z1329,Z1329⟩,⟨(R u45 Z2089 45),(R Z5682 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7150 u40 40),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z545,(R (R Z4366 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1469 29),(R Z5141 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4624 u103 103) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5276 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3579,(R Z7597 u40 40),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7710 u40 40),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R (R Z4690 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6741 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3857,(R (R Z7831 u44 44) u64 64),(R u84 Z183 84)⟩,⟨(R u88 Z1137 88),(R (R Z4842 u72 72) u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),(R (R Z5562 u103 103) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),(R (R Z6942 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4158 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1365,(R Z5034 u103 103),Z1365,Z1365⟩,⟨Z2218,(R Z5727 u103 103),Z2218,Z2218⟩,⟨(R u60 Z3061 60),Z7245,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,Z4464,Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3433,(R (R Z7450 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7744 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R Z4737 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1787,(R Z5447 u106 106),Z1787,Z1787⟩,⟨Z2600,(R (R Z6791 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z259,(R Z3992 u72 72),Z259,Z259⟩,⟨(R u88 Z1183 88),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,Z5606,Z1957,Z1957⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7067 u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z486,Z4198,Z486,Z486⟩,⟨Z1408,(R Z5069 u120 120),Z1408,Z1408⟩,⟨Z2237,(R (R Z5760 u63 63) u127 127),Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R (R Z7303 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z611,Z4536,Z611,Z611⟩,⟨(R u29 Z1510 29),Z5223,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6307 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3489,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R Z7774 u40 40),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4771 u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1834,(R Z5486 u103 103),Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R Z6848 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z297 u72 72),Z4052,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z4916,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z5645,Z1996,Z1996⟩,⟨Z2956,(R Z7121 u44 44),Z2956,Z2956⟩⟩,⟨⟨Z518,Z4318,Z518,Z518⟩,⟨Z1440,(R (R Z5114 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2300 45),(R Z5807 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7394 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4591 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),(R (R Z6332 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3536,(R (R Z7484 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7803 u40 40),(R u65 Z129 65)⟩,⟨Z1095,(R Z4811 u72 72),Z1095,Z1095⟩,⟨Z1858,(R Z5528 u120 120),Z1858,Z1858⟩,⟨Z2746,Z6875,Z2746,Z2746⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4107 u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1337,Z4986,Z1337,Z1337⟩,⟨(R Z2133 u106 106),(R Z5691 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3002 60),(R Z7154 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z550,Z4374,Z550,Z550⟩,⟨(R u29 Z1473 29),Z5146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z750,(R Z4643 u103 103),Z750,Z750⟩,⟨(R u88 Z1637 88),(R (R Z5284 u63 63) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2515 113),(R (R Z6602 u40 40) u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R Z7609 u40 40),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7714 u44 44),(R u65 Z27 65)⟩,⟨Z926,(R (R Z4706 u63 63) u127 127),Z926,Z926⟩,⟨Z1736,(R Z5423 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6774,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨Z1161,(R (R Z4851 u72 72) u103 103),Z1161,Z1161⟩,⟨Z1924,(R Z5570 u106 106),Z1924,Z1924⟩,⟨Z2793,Z6987,Z2793,Z2793⟩⟩,⟨⟨Z460,(R Z4163 u106 106),Z460,Z460⟩,⟨Z1374,(R (R Z5046 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2222,(R Z5732 u106 106),Z2222,Z2222⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7273 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4482 u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R Z5188 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3452,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7748 u44 44),(R u1 Z45 1)⟩,⟨Z988,(R (R Z4744 u72 72) u106 106),Z988,Z988⟩,⟨Z1799,(R Z5457 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z264,(R (R Z4022 u72 72) u106 106),Z264,Z264⟩,⟨(R u88 Z1229 88),(R (R Z4887 u72 72) u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1966,(R Z5621 u120 120),Z1966,Z1966⟩,⟨(R u113 Z2921 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4215,Z497,Z497⟩,⟨Z1412,(R Z5095 u106 106),Z1412,Z1412⟩,⟨Z2241,(R (R Z5778 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3198,(R Z7345 u40 40),Z3198,Z3198⟩⟩,⟨⟨Z615,(R (R Z4550 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1530 93),Z5229,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6312 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3498,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R Z7778 u44 44),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4777 u72 72) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5498 u63 63) u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R Z6858 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z302,Z4070,Z302,Z302⟩,⟨Z1307,(R (R Z4936 u63 63) u127 127),Z1307,Z1307⟩,⟨(R Z2001 u40 40),(R (R Z5652 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z2962 60),(R Z7136 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨Z1445,(R Z5120 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2304 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3320,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z715,(R Z4596 u106 106),Z715,Z715⟩,⟨(R u93 Z1582 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2487 u80 80),(R (R Z6340 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3563,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z146,Z3818,(R (R Z7816 u40 40) u64 64),Z146⟩,⟨(R Z1116 u24 24),(R Z4821 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,(R Z5535 u106 106),Z1862,Z1862⟩,⟨Z2750,(R (R Z6886 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4118 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,Z4997,Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5700,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3019,(R Z7166 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z556,(R (R Z4417 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1477 29),(R Z5158 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1650 88),(R (R Z5288 u103 103) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2519 113),(R Z6620 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R Z7613 u44 44),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7722 u64 64),(R u65 Z31 65)⟩,⟨Z954,(R (R (R Z4719 u63 63) u120 120) u127 127),Z954,Z954⟩,⟨(R Z1760 u106 106),(R (R Z5430 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7852 u64 64),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R Z4857 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1946 u40 40),(R Z5582 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7022,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z466,(R Z4175 u120 120),Z466,Z466⟩,⟨Z1381,Z5058,Z1381,Z1381⟩,⟨Z2229,(R (R (R Z5737 u63 63) u106 106) u127 127),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7278,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z594,(R (R Z4511 u63 63) u127 127),Z594,Z594⟩,⟨(R u29 Z1502 29),Z5211,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R Z6230 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3458,(R (R Z7459 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z4755 u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1813 u103 103),(R (R Z5472 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6817 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,(R (R Z4036 u72 72) u120 120),Z283,Z283⟩,⟨Z1254,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1254,Z1254⟩,⟨Z1971,(R Z5627 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2934 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4226 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1417 60),(R (R Z5101 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,(R (R Z5788 u63 63) u127 127),Z2286,Z2286⟩,⟨Z3208,(R Z7362 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4559 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2466,Z2466⟩,⟨Z3506,(R (R Z7476 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7793 u64 64),(R u1 Z104 1)⟩,⟨Z1065,(R Z4799 u72 72),Z1065,Z1065⟩,⟨Z1849,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2719 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4086,Z308,Z308⟩,⟨Z1322,(R Z4971 u103 103),Z1322,Z1322⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5662 u63 63) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R (R Z7145 u40 40) u44 44),Z2990,Z2990⟩⟩,⟨⟨Z541,(R Z4356 u120 120),Z541,Z541⟩,⟨(R u84 Z1453 84),Z5133,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4618 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u127 127),Z5266,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z7820 u44 44),(R Z162 u20 20)⟩,⟨(R Z1121 u24 24),(R Z4829 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1866,(R (R Z5550 u63 63) u127 127),Z1866,Z1866⟩,⟨Z2769,(R (R Z6932 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4130,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1353,Z5007,Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R (R Z5716 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R Z5165 u103 103) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,(R (R Z7441 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4666 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5294 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6632 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R Z7696 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32768 ok32768)
