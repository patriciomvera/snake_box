import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s30137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 117660831105102) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 7896161321232462676012) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130534363923857512) (lf 1990885) (lf 1990885))) (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 7822203192758487072784) (lf 1417261) (lf 1417261)) (node (lf 15637995657) (lf 954862084565925940) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 92369916723224) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 774702706307989528) (lf 7717953587) (lf 7717953587)) (node (lf 51133264076869) (lf 963886874261880910) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 9076680872263355498518) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 864786790463569966) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1135002774884286510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1130494776001740822) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 8781623057767711047736) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 123152819290147) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 819750797209681966) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846771849111306380) (lf 819734302253563920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214667) (lf 7822338321638029361206) (lf 5302214667) (lf 5302214667)) (node (lf 139104127393965) (lf 9076897039547911536652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570224147) (lf 954870333587488792) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 810731503327019032) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 1153051257985663012) (lf 974903) (lf 974903))) (node (node (lf 1677893641) (lf 1008905283517022260) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 105564391473216) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 1130522264866586662) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 9002983994349209714758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 7822104113566684741648) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1071931485487235080) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 878285499884830736) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 918813496337596432) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1153011674492731412) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704687637) (lf 98967322124340) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 7822338305145354944536) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 1044936275599491120) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007061) (lf 918839882200645667) (lf 119309428007061) (lf 119309428007061)) (node (lf 516157) (lf 138549740404848) (lf 516157) (lf 516157)) (node (lf 761933) (lf 17181925424) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 9076861061328427384936) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 6420241635954756255760) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 8707529812508821061644) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401540) (lf 107212048023568) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 774711505085366296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843345) (lf 9298113881832055013440) (lf 1843345) (lf 1843345)) (node (lf 13651122103080490516530) (lf 9003074038853966594068) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 9298167903037351002136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1130531059349127182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088509751603462204) (lf 1071984262045827120) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14899724430) (lf 107215269527616) (lf 14899724430) (lf 14899724430)) (node (lf 2056363) (lf 7084369473998944649260) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1130538759554515012) (lf 1843423) (lf 1843423)) (lf 3375405)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 7516831811) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 1008900882047959084) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130534364192292972) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416805) (lf 9297942718657935556624) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143173) (lf 9298122882434240004148) (lf 15638143173) (lf 15638143173)) (node (lf 68726792478765) (lf 8781532961585907662860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140957193) (lf 783715955561054232) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 7527055291976643887128) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1135024762163740750) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 9076861016248450646038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026202252887867526) (lf 1008901980485607470) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 954862088324022324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 1130531059885998102) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1135030262339436640) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575921) (lf 7896071250339426730030) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 5534689829625983565832) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 819734304535265296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 954863182198456374) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930401964) (lf 1071934784022118414) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 1008889885857439768) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7896026202248525037592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1130494775062216712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259798) (lf 972868784883105830) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 1135006073083625524) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 117659019165774) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 9076843038133824847960) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 9297843639466133225488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 7969822176946659196936) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 783715955024183312) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 1008885487811280912) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028197556239) (lf 7896125303430559924288) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040935598) (lf 1062930883168043028) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136283283) (lf 112163273637964) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 9298077831044803428376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1130504670935449612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862825560) (lf 1107986671322202160) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 972878684850667668) (lf 105564055650368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1130531062167699512) (lf 16980386013) (lf 16980386013)) (node (lf 3244321) (lf 1153055660595642472) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 7527046280379342618640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 963877532305375248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 918826693161484312) (lf 35737416622097) (lf 35737416622097)) (node (lf 7718215763) (lf 1008911877164236864) (lf 7718215763) (lf 7718215763)) (node (lf 16577880275) (lf 9076897043945958047764) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777027746147745798) (lf 918841537910636588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407757334) (lf 963864889532268588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 1130494775867523092) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 1108015258624950320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794649) (lf 112155421147203) (lf 794649) (lf 794649)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130533262130511942) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 138551552344142) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 810743595673223214) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130538762373087342) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 810727102998806544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777801) (lf 7527136373262611120182) (lf 1777801) (lf 1777801)) (node (lf 68727060930605) (lf 9076770938758344933388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 819738699561877528) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 783709905562746904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 9298122900026426048596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 1044925280483147812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301653) (lf 1135002774548742190) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 918834390816620598) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1130522264732368932) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 9076861034940148318264) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 756688309945827344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 918829986730311726) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 7969669054559328321544) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 7822284257551779889168) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285601153092) (lf 1135007169977630774) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856929839) (lf 9076626824669780443150) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 945853788350218387) (lf 89620399128600) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025331) (lf 7527136356769936703512) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 9076861025044543668262) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48932092846089) (lf 963870386754863158) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703145) (lf 1008922876038611028) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 138001863180336) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 9076861052532334362712) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 864783497096069136) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1153040260990173192) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 864770297587589136) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971431) (lf 954842293356625936) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339946054) (lf 954868679756595264) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946225) (lf 140747420860436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 123156577935456) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 83570400542744) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1130531059214909452) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693417238545760312) (lf 1044943972181000240) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 761877) (lf 954870336271843392) (lf 761877) (lf 761877)) (node (lf 1548467) (lf 6715425585324827770924) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130538758749208632) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 9076897092324469669996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 3020251147) (lf 8264916043329066860560) (lf 3020251147) (lf 3020251147)) (node (lf 1630405) (lf 8265060178308352278580) (lf 1630405) (lf 1630405)) (node (lf 15638257833) (lf 828739301008605196) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956871) (lf 89619862257680) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 1008898685709058072) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 963882476215320652) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 972859988790083606) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 1008913530458210348) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 810743601713020974) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130512368053829652) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652350) (lf 1108019656671526960) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6510092305) (lf 112161125695564) (lf 6510092305) (lf 6510092305)) (node (lf 499765) (lf 864785693971841068) (lf 499765) (lf 499765)) (node (lf 141302345474265) (lf 140754334302278) (lf 141302345474265) (lf 141302345474265)) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 1135023665269669972) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 140754334695542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125901) (lf 810727105280507920) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 9003074034455920082956) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79724123619464) (lf 918841536568459288) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864371) (lf 810731501045317656) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510599237781) (lf 1008923971792142422) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 8781541981979301953572) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972893719) (lf 98966985883700) (lf 5972893719) (lf 5972893719)) (node (lf 3825655833) (lf 918839888374759488) (lf 3825655833) (lf 3825655833)) (node (lf 1558297154291384394) (lf 137999849750566) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3482023) (lf 1153055657374416952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 6715299469142098378768) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 954858784151945262) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 8781397851398063046664) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020005387) (lf 3506559) (lf 3020005387) (lf 3020005387)) (node (lf 34637904994319) (lf 9298023783451228373008) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601103884) (lf 8265105215404137693238) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 1153056754067488782) (lf 7584210991) (lf 7584210991))) (node (node (lf 3556974613) (lf 94569275613228) (lf 3556974613) (lf 3556974613)) (node (lf 134702859493557) (lf 8265006119719660945432) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 9076897053841562697766) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462601) (lf 1008906378532118582) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992488) (lf 117659019378774) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820749) (lf 138004547862576) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 9076897081329353392216) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 963862688898400272) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295867589) (lf 8264961099116549947444) (lf 14295867589) (lf 14295867589)) (node (lf 15638257831) (lf 9076870015751124008968) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 918813493921603600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664260774) (lf 9298122862643030704144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 1135012667535769664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171696) (lf 9002839851673342902292) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7822230218758660702340) (lf 13087604848) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 8265105198911463276568) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 1130494775464869902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1062968266563715120) (lf 2072701) (lf 2072701))) (node (node (lf 12819030159) (lf 1008911876090257472) (lf 12819030159) (lf 12819030159)) (node (lf 1564843) (lf 7896017206044386557996) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 1130531062973005892) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 1153055660998295662) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 6715398548333900709904) (lf 11611234443) (lf 11611234443)) (node (lf 1908935) (lf 98963563331636) (lf 1908935) (lf 1908935)) (node (lf 13355938164705535279146) (lf 1071933684510490636) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 783705509597364358) (lf 1134996725959720976) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 7527046284777389129752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 963882477960216652) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 7305739397988488773654) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834823) (lf 810743601377476654) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 95668786544686) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 1130534358286712852) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224555201) (lf 7969885253729721565240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 352291) (lf 1135019264605519939) (lf 352291) (lf 352291)) (node (lf 1024061) (lf 9298077842039919706156) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 1130537661385048152) (lf 843877) (lf 843877)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 123151745400899) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 8265105209906579554348) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130537662458789992) (lf 1876163) (lf 1876163))) (node (node (lf 1188963496369373188) (lf 3375473) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131685) (lf 7895990169053459496976) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777861) (lf 9298113875234985246772) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 8707691942095406694412) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 92369177829400) (lf 1140973577) (lf 1140973577)) (node (lf 3691405331) (lf 6641611576436974796824) (lf 3691405331) (lf 3691405331)) (node (lf 64327403610181) (lf 116555749425230) (lf 64327403610181) (lf 64327403610181)) (node (lf 64328208916533) (lf 8781623039076013375510) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12282159239) (lf 95668451000366) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 864790095776448564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 137998776008726) (lf 14564384921) (lf 14564384921)) (node (lf 17248813248) (lf 9002983986652628320312) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 123156241973344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 9002641686692668473352) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 7822239221555506102288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99740291179273090748661770) (lf 7896125297933001785398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413930598604) (lf 1153055654421626892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10109185075051545919507) (lf 963859940656201752) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1153052357497307172) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1008905279020490804) (lf 3825410069) (lf 3825410069)) (node (lf 11511056563710617616408) (lf 963882481718313036) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 9076861042636729712710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 7895891089861657165840) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 954858786031042606) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1098953083654111240) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020005381) (lf 92369916657680) (lf 3020005381) (lf 3020005381)) (node (lf 61026049777679) (lf 9298077826646756917264) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 1135007169977909302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935654) (lf 8781397857995132813332) (lf 16040935654) (lf 16040935654))) (node (node (lf 83418980840614172431630340) (lf 100066833752118) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7896125281440327368728) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1130485979237498892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 1062950674377408560) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007049) (lf 918839888039215168) (lf 119309428007049) (lf 119309428007049)) (node (lf 499763) (lf 6641611587432091074604) (lf 499763) (lf 499763)) (node (lf 1024093) (lf 1130511270958104632) (lf 1024093) (lf 1024093)) (node (lf 3490077) (lf 1153051262549065832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 6641602564839673528336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9002677717688710758412) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 954852740864573456) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 783718704340123672) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034056848) (lf 8265105220901695832128) (lf 15034056848) (lf 15034056848)) (node (lf 16577896691) (lf 9076861015148939018260) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 819749701120606252) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 1134990677303492632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 1108013059601662000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122058542596238) (lf 1135012670153392192) (lf 122058542596238) (lf 122058542596238)) (node (lf 1126004373065187498) (lf 819749695416352812) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827031) (lf 140754334285892) (lf 1827031) (lf 1827031)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 13087146062) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130537662727225452) (lf 1892547) (lf 1892547))) (node (node (lf 10268778631) (lf 3506545) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 6715425569931664982032) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564237449) (lf 1008905280094470196) (lf 14564237449) (lf 14564237449)) (node (lf 62129722662989) (lf 8560262104693537964044) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175837705) (lf 878297595049787416) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308936883) (lf 783709903281045528) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 123152819290190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706483601589) (lf 1153052356557783062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 963869287578779700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1130534358420930582) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 9076843020541638803512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1135030264486920288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 8265006131814288850990) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 9297978747454954586128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 963870381587415094) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1098956382188994574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 1008895936929988632) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 8264961083723387158552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 137997836484616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 140748628820006) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410057) (lf 864791194952532022) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719529) (lf 123156577386574) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 1153049062452035672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 774711504548495376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1008901981559586862) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 9076626821371245559816) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 810737552788455440) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 79172354031632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61029271330887) (lf 8265060184905422045248) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040902830) (lf 1071938082557001748) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516071190661) (lf 11275624526) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 954846689524039704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1130511268005314572) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825528) (lf 1044942872669356080) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972878684850667656) (lf 105558351306816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130533261190987832) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 1153056760107286632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 774698305979777040) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 918833285265195060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 8707601870102859120652) (lf 7584161895) (lf 7584161895))) (node (node (lf 9961593089371192508422) (lf 1008895936393117712) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446959) (lf 92369177919512) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 9298167925027583557696) (lf 5704933395) (lf 5704933395)) (node (lf 16577880243) (lf 1153055654958497812) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 94568939372588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1008900885806055468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 137998641790996) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513899808129212) (lf 140753326932016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 532497) (lf 112163272900684) (lf 532497) (lf 532497)) (node (lf 532541) (lf 864785691690139692) (lf 532541) (lf 532541)) (node (lf 15101321433) (lf 1130534361642156102) (lf 15101321433) (lf 15101321433)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 125905424130181) (lf 963886881576763476) (lf 125905424130181) (lf 125905424130181)) (node (lf 516151) (lf 7896017207143898185774) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 140754334629998) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238059478307651596) (lf 7822230214356251344912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1908873) (lf 864791189248278582) (lf 1908873) (lf 1908873)) (node (lf 62129722466349) (lf 8707908114877520871436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956877) (lf 864780748853870616) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 9297942723055982067736) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1008922872280514644) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 1098968476816900132) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945346069) (lf 819754099167117364) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 963870387090407478) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1130533259848810532) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 9076870042139403075640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 6346364587667236257808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 7822338317239982850094) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 9076473698983914684424) (lf 15638241445) (lf 15638241445))) (node (node (lf 909820592747806859) (lf 3408255) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 34637904994343) (lf 7896071233846752313360) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249052438445024641036) (lf 7896161326730020814902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211047) (lf 9076861011850404134926) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 107212585173016) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 864774696573861912) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 1130522262853320712) (lf 48934106587207) (lf 48934106587207)) (node (lf 1112522164304265398) (lf 1153051258119880742) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 963870381587324982) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 116559507750996) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 138001997414448) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 9003083083436616695896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 918826692624613392) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953868503918561476612) (lf 7527091336166825705524) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 9076861008551869251592) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 864780748316999696) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458746023) (lf 9298113855443775946768) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322848423038629232654) (lf 963875879145553984) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856913457) (lf 7969822183543728963604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810731505810817156) (lf 123156577386563) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1134990677303214104) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1130534357749841932) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072827) (lf 1071965570347876400) (lf 2072827) (lf 2072827))) (node (node (lf 499725) (lf 963875879145463872) (lf 499725) (lf 499725)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 140754334187576) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 1153055660864077932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 3154468875) (lf 774698308261478416) (lf 3154468875) (lf 3154468875)) (node (lf 14564253893) (lf 918833287546896436) (lf 14564253893) (lf 14564253893)) (node (lf 15638241449) (lf 972854491231944716) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745239183) (lf 79172353941520) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672337) (lf 92369178198040) (lf 62125695672337) (lf 62125695672337)) (node (lf 16309215443) (lf 1008918473160114252) (lf 16309215443) (lf 16309215443)) (node (lf 7852679253) (lf 1071939182068629526) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893319) (lf 94568939651116) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 819750800967778350) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1130522263658627092) (lf 5973385241) (lf 5973385241)) (node (lf 210014640521278) (lf 140753863868464) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1297089473536000016) (lf 112157702848579) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 1130531064315183192) (lf 17248821469) (lf 17248821469)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1008923970718318659) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 819750794927980590) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 103915460010125) (lf 9297969740255699828752) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 864791191529979958) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 9076861010750892507148) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 89620398850072) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 7822230218754297856024) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 9298167937122211463254) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 8707836070477622345764) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301641) (lf 954862087988478004) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 105564391194688) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1153056756886061112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 7084234350616960499728) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922744) (lf 963865983540903982) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 972852292208689160) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489035) (lf 3539327) (lf 5167489035) (lf 5167489035)) (node (lf 61026184060943) (lf 918813494055895056) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 963870383332311094) (lf 15906480325) (lf 15906480325)) (node (lf 62129856700463) (lf 7969669061156398088212) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704458261) (lf 107213927809068) (lf 5704458261) (lf 5704458261)) (node (lf 101716973625493) (lf 864774698855563288) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 1130537656016338952) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986815065) (lf 882806686598234160) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307280507017) (lf 1008913531129298998) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 1135024765116842070) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 138004682096688) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1153055659521900632) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 1008898685172187152) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295801989) (lf 819754095744565300) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 1153052355618258952) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 918841536031588368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 1008885488885170192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843405) (lf 7896161332227578953792) (lf 1843405) (lf 1843405)) (node (lf 1657386792662138928) (lf 1153022669609173012) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087049461892) (lf 138549740724348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633258023) (lf 963853890657894424) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 137998239137806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037500) (lf 1071975465952673840) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12751913102) (lf 1008913531800387648) (lf 12751913102) (lf 12751913102)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1130533261996294212) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 1153056760509939822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 7084333429808762830864) (lf 15772000427) (lf 15772000427)) (node (lf 1630345) (lf 1135006070466002996) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 1098955282677366796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 1134986279256612880) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 774702704026288152) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 9298122895628379537484) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566517) (lf 7969822184643240591382) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 819750800632234030) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 963865989043896366) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384981) (lf 1130537656821645332) (lf 14564384981) (lf 14564384981)) (node (lf 17249042656) (lf 9076689898154307928120) (lf 17249042656) (lf 17249042656))) (node (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 954857684640317484) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130538760896692312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 123158389325902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 963864885774172204) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1130538761970434152) (lf 1876131) (lf 1876131))) (node (node (lf 1188963496839159814) (lf 3408241) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59926403964965) (lf 8264925050528321617936) (lf 59926403964965) (lf 59926403964965)) (node (lf 1908933) (lf 8265105214304626065460) (lf 1908933) (lf 1908933)) (node (lf 62129722712141) (lf 9002839847275296391180) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 26939175854089) (lf 774708756306296856) (lf 26939175854089) (lf 26939175854089)) (node (lf 7717969971) (lf 6715398552731947221016) (lf 7717969971) (lf 7717969971)) (node (lf 48933972254741) (lf 1008923970718318670) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676543674628493180980) (lf 9002983967960930648086) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 963865983540813870) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 918833291304992820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 1130504671606538262) (lf 15101272277) (lf 15101272277)) (node (lf 141304157438144) (lf 9076770962947600744504) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 123152819290179) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 864786791201767470) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 9076428662987640897544) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7896026197850478526480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 8265060179407863906358) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 1153012773601722382) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7527091320773662916632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 1130485978969063432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 1153055656032239652) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1008913530995081268) (lf 5972893717) (lf 5972893717)) (node (lf 106115288719541) (lf 1008918477992099916) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 1153052359779008582) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 8264825971336519286800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1107960283043069960) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167751181) (lf 107213659176976) (lf 5167751181) (lf 5167751181)) (node (lf 91276186993368266130636814) (lf 954842291477528592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556295) (lf 918839882334961728) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877742) (lf 828743699055116308) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 105564391891008) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 8265060162915189489688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130494775330652172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852466233) (lf 1071957873766367280) (lf 7852466233) (lf 7852466233))) (node (node (lf 828746454143238280) (lf 918839882200670272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 6715398563727063498796) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 1130512370469748792) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 1153052362060709992) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 6715389541134645952528) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 56630687948871) (lf 8265006135112823734324) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 9076464693983683182604) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 963859940119330832) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365777) (lf 810740302104395800) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 963875880890449984) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9076870022348193775636) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984199) (lf 864785697394393132) (lf 47832446984199) (lf 47832446984199)) (node (lf 93696104730989123407855638) (lf 864785697729937452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1130538755930636302) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 140753058463792) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 204817) (lf 1135012667535679552) (lf 204817) (lf 204817)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 138549404860494) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 1135001672419770412) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130538762238869612) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3424627) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 7084360451406527102992) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637979273) (lf 9298167918430513791028) (lf 15637979273) (lf 15637979273)) (node (lf 62129722662957) (lf 8707836057283482812428) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3288473613) (lf 810737553325326360) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 7895990173451506008088) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1135030259721961550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 828752495148138532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910037) (lf 95668451278894) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1008905283852566580) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 1130537656955863062) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3219847) (lf 8781713129760258621496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 138549404860528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 864786793483468846) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 7969660047360073564168) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7527136352371890192400) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 1008906378532208694) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413527748780) (lf 1107963581577953294) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 1008889885857701912) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 819738702581776408) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130504670667014152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928128694) (lf 9076680881059448520742) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5972893705) (lf 864791188510081078) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719513) (lf 11275206734) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967398977738) (lf 140754334040102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3391755) (lf 8781713147352444665944) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 783718703803252752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 9298167915131978907694) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1153030365385375752) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 878300893047848976) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 1134986279256702992) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 918839884616663104) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407344877742) (lf 1098959680723877908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 116559508168788) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 963853888912998424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130512367516958732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862694456) (lf 1071964470836232240) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850651272) (lf 107215269249088) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1414164371881738282) (lf 783720900679024684) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353237) (lf 1130534360702631992) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 9076870070726705397868) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 7822338320538517733428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 9002749775282748817420) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731956875) (lf 1008885487811190800) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688721) (lf 954855490180513816) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150867) (lf 1135012667536048192) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 1153056754470141972) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 107213927071788) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 94569275195436) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1130504671472320532) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 1108016358136594480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794641) (lf 1008918473160097859) (lf 794641) (lf 794641)) (node (lf 8389140541) (lf 7896071249239915102252) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 1130537660177088582) (lf 17248821471) (lf 17248821471)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1008922871206674499) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1130538762775740532) (lf 1990851) (lf 1990851))) (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 7896017190651223769104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143113) (lf 7822284278442500816950) (lf 15638143113) (lf 15638143113)) (node (lf 68726792429613) (lf 9003056020057410568204) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956873) (lf 864774695835664408) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 7084360455804573614104) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 9298167936022699835476) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980596) (lf 140748494602276) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910025) (lf 864790095440904244) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558553) (lf 1008906383364194358) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 1130538757407031332) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1153052358839484472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 6420151563962208682000) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 7896125293534955274286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 8781388844198808289288) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 8265006115321614434320) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 8265096208204882935862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856897071) (lf 9076870019049658892302) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556941843) (lf 1134996726496591896) (lf 3556941843) (lf 3556941843)) (node (lf 103916265447589) (lf 7822284261949826400280) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 1130531058946473992) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 9076870032243798425638) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 1135023665605214292) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 138003205521456) (lf 8389402717) (lf 8389402717)) (node (lf 3490067) (lf 9076870059731589120088) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 92368641048592) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512599404548) (lf 819754093462863924) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 864770297789153296) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 8265105194513416765456) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339945998) (lf 1008911876090347584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 8707691946493453205524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954846693886673028) (lf 123158389915744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772698647) (lf 7896161310237346398232) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1130537656284774412) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 1107994367903711280) (lf 2056435) (lf 2056435))) (node (node (lf 761869) (lf 963877535526600768) (lf 761869) (lf 761869)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 1130512371275055172) (lf 6510338127) (lf 6510338127)) (node (lf 3162407) (lf 1153056760375722092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 9297933711458680799248) (lf 7181033515) (lf 7181033515)) (node (lf 15637995717) (lf 9298077846437966217268) (lf 15637995717) (lf 15637995717)) (node (lf 128108541542568) (lf 1044912086343614476) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745222795) (lf 107212048302096) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 6420241640352802766872) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 7896161338824648720460) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 1107967979624464406) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282175639) (lf 107213927350316) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 864786797241565230) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 1130531059751780372) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 140753998102576) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 303139) (lf 112163273179212) (lf 303139) (lf 303139)) (node (lf 499757) (lf 7896125292435443646508) (lf 499757) (lf 499757)) (node (lf 17248821465) (lf 1130533263338471512) (lf 17248821465) (lf 17248821465)) (lf 3375413)))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1008923977362178134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 7969624018563054534664) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 130304812884133) (lf 7084369458605781860368) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 9298023804341949300790) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 9076870017950147264524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 107212584894488) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 7896017195049270280216) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1135024762163953750) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 9003074047650059616292) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 954870335466537012) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543157) (lf 954868685393788992) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130511269750145062) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 9076770969544670511172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 7526956208386795044880) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441906360) (lf 1008901980485697582) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 1044909887320358920) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020038157) (lf 123158389325859) (lf 3020038157) (lf 3020038157)) (node (lf 25841409253391) (lf 7822338300747308433424) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758931085) (lf 9298122883533751631926) (lf 13758931085) (lf 13758931085)) (node (lf 7449927759) (lf 8707601874500905631764) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 95668787241006) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 9298023787849274884120) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 1130538755527983112) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 891813885987192880) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007063) (lf 107214598438966) (lf 119309428007063) (lf 119309428007063)) (node (lf 833265998702641304) (lf 123156577517664) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761941) (lf 138005084799024) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 1153056759033544792) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 92368641327120) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369543813) (lf 7527136372163099492404) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 9076897037348888281096) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 89619861979152) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071961176664260750) (lf 9298167898639304491024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679505) (lf 8265096213702441074752) (lf 1679505) (lf 1679505)) (node (lf 1657386792527921200) (lf 8707836061681529323540) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 954862087250813060) (lf 138551552704636) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65425170161703) (lf 9298122867041077215256) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 1130511268139532302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585662906428) (lf 1108004263508508720) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14899396750) (lf 105564055928896) (lf 14899396750) (lf 14899396750)) (node (lf 1466539) (lf 810742498443296812) (lf 1466539) (lf 1466539)) (node (lf 778319) (lf 1130534361507938372) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 1153056760912593012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 7527055287578597376016) (lf 11745452171) (lf 11745452171)) (node (lf 15638143175) (lf 7896161325630509187124) (lf 15638143175) (lf 15638143175)) (node (lf 15906726091) (lf 1107962482066325516) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 7895981166252251250712) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158341) (lf 1008918474234003532) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852564533) (lf 8781478923887937257494) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 1008901985317683246) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764505) (lf 1130538756333289492) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042624) (lf 8560262128882793775160) (lf 17249042624) (lf 17249042624))) (node (node (lf 1368227) (lf 117658683621454) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 963864884029276204) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 140754334449752) (lf 1892581) (lf 1892581)) (lf 3408183))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 10939662414) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1135012671898681516) (lf 9298122878036193493036) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 140754334580840) (lf 1925351) (lf 1925351))) (node (node (lf 1188963496839159812) (lf 3457393) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 26941055082509) (lf 783705507516235792) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613961) (lf 963869283820683316) (lf 1613961) (lf 1613961)) (node (lf 62129722712109) (lf 9076626823570268815372) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3288473615) (lf 878296495538143256) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 7084333434206809341976) (lf 12282405043) (lf 12282405043)) (node (lf 51132995510293) (lf 117655261069390) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 9076770944255903072278) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 98967321428020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493337) (lf 1130511268676403222) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 1153040264211398712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 123158389456992) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592305) (lf 7822284274044454305838) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 9002650693891923230728) (lf 7852564549) (lf 7852564549))) (node (node (lf 9814001136676590682123) (lf 3441021) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1062952877763674252) (lf 8264961079325340647440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 918834387058524214) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 828740400520232974) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 819738700300075032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 1130493675550572552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 828753594659766310) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 98966986162228) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 1135019267558703180) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 3260681) (lf 9003056061838852423768) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 684626315713904656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 963865985285799982) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 140746615554056) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 963849490866487312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 7822338327135587500096) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 1044916484390125588) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 112161461657676) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 918817894384107544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 137998104920076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7047159865) (lf 1098979471933243440) (lf 7047159865) (lf 7047159865))) (node (node (lf 972861642219094152) (lf 918841539252813888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130522266074546232) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 9076897090125446414440) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7084324422609508073488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 47834057990151) (lf 864790092018352180) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 6789140486433576091660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536651) (lf 963849490866397200) (lf 43433863536651) (lf 43433863536651)) (node (lf 62125695688749) (lf 864783497632940056) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 9298122889031309770816) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1153052356423565332) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256632912558071889926) (lf 918828892922937388) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104703966975552176150) (lf 918828893258481708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 1130485979774369812) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224653533) (lf 1099008059235991600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 532505) (lf 1135014321366990912) (lf 532505) (lf 532505)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 6510338137) (lf 1130531063107223622) (lf 6510338137) (lf 6510338137)) (lf 3506477)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 138546787237955) (lf 99517145063557) (lf 99517145063557)) (node (lf 532543) (lf 7084360467899201519662) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1130537662861443182) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3277173) (lf 92918464454789) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 7527082309176361648144) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1908953) (lf 1135006070466281524) (lf 1908953) (lf 1908953)) (node (lf 68727060930637) (lf 9002983962463372509196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288473609) (lf 819744752580083736) (lf 3288473609) (lf 3288473609)) (node (lf 16308953267) (lf 8264925054926368129048) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 963886876006727764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 972867685371478052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13745439023113) (lf 107214061568046) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 1135006073419169844) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 137999715532836) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 9003074058645175894072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 138551552344176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744825) (lf 9298023799943902789678) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 8781316786604770230280) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 864770298527350800) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 100063074959414) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 140747018207246) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 1008913529116033048) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 9297978751853001097240) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1130511267736879112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 8781623047872106397734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5973155865) (lf 100060793167926) (lf 5973155865) (lf 5973155865)) (node (lf 101717107875993) (lf 963886879764824148) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 138001057775664) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 9003074076237361938520) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 819747500822282256) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 1135002771931398190) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 9076770936559321677832) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 819744752043212816) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 8265096187314162008080) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 9298077853035035983936) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 1107966880112836628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 117659019796566) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 1008889885857792024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1130522263121756172) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 972886377069330480) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 172045) (lf 954868685058244672) (lf 172045) (lf 172045)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130537659237564472) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 1153052362329145452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 7895981161854204739600) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 7896125296833490157620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 9076545758776975998988) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96216999387275) (lf 1008913528579162128) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 963862689435271192) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 954875276826361932) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 891795194289455126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834835) (lf 1008900885470511148) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1135001675372658732) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 1130511268542185492) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652382) (lf 140753461166128) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 794689) (lf 1008918479804039244) (lf 794689) (lf 794689)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 1130538759688732742) (lf 15101305049) (lf 15101305049)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1008922877850550356) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 810743597954924590) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 140754334679156) (lf 1990819) (lf 1990819))) (node (node (lf 11342520453) (lf 3424633) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 8264952072126085890064) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874094915720) (lf 7896071254737473241142) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68726792233005) (lf 9076842996352382992396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731940489) (lf 878307490654584856) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 7527082313574408159256) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 1135023662652325972) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513849524) (lf 8707691955289546227748) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825410071) (lf 918833290969448500) (lf 3825410071) (lf 3825410071)) (node (lf 4362543159) (lf 100066833334326) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 140754334023716) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 9076897063737167347768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 6641512492847125954576) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 8265060175009817395246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153011673687425032) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 3473791) (lf 42332338626571) (lf 42332338626571)) (node (lf 61026184060967) (lf 864770300809052176) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153036) (lf 954863184077553718) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 1153052356020912142) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704425491) (lf 1135014318682636312) (lf 5704425491) (lf 5704425491)) (node (lf 103916265447573) (lf 7896071238244798824472) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 1153052357631524902) (lf 7986913369) (lf 7986913369))) (node (node (lf 119307280507029) (lf 1008906383028650038) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288604825) (lf 1008923975550238806) (lf 106115288604825) (lf 106115288604825)) (node (lf 794717) (lf 138004279394352) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 1153052360986968152) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 954855489643642896) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940565910645915652) (lf 7896026217641687826484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 9003083039456151584776) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 963849492611383312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879339913230) (lf 105560633098304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 8781478922788425629716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 954862087250813074) (lf 11275624560) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424767508519) (lf 8265096191712208519192) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130538755796418572) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1044953867785797680) (lf 2056427) (lf 2056427))) (node (node (lf 1279072875734794252) (lf 1008911880586788928) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564851) (lf 810742496161595436) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 1130522266879852612) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 9076897093423981297774) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 6641611572038928285712) (lf 11745468587) (lf 11745468587)) (node (lf 1777863) (lf 1008905279020580916) (lf 1777863) (lf 1777863)) (node (lf 7449976939) (lf 1062926485121531916) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 1134986279256350736) (lf 11745222791) (lf 11745222791)) (node (lf 11215908654132681342992) (lf 7084324427007554584600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 8265105227498765598796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 64329148440629) (lf 140747555078166) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429659287) (lf 1135001675037114412) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669463) (lf 918829992770109486) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 1130533258775068692) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1720439936224313406) (lf 9076680890955053170744) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 319523) (lf 1135019267223158860) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 8265060173910305767468) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 1130534362850115672) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1135024764781297750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 7527091316375616405520) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181295691) (lf 918834384776822838) (lf 7181295691) (lf 7181295691)) (node (lf 139104127590573) (lf 1153052355886694412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422740499) (lf 954852741401444376) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 1135030259722092640) (lf 134704738771093) (lf 134704738771093)) (node (lf 974935) (lf 9076861023945032040484) (lf 974935) (lf 974935))) (node (node (lf 48932092846103) (lf 963877534721294388) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639449) (lf 1008911880922333248) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 9076861041537218084932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 684626313432203280) (lf 127004935774343) (lf 127004935774343)) (node (lf 1597507) (lf 95665028448302) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1062924286098276360) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167521805) (lf 734170311808974864) (lf 5167521805) (lf 5167521805)) (node (lf 61026049810471) (lf 8265060158517142978576) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480269) (lf 1008906379606097974) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 9002749779680795328532) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941829) (lf 107214062026798) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025301) (lf 918817892102406168) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 140754333794312) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986683961) (lf 972878680487821360) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094446217) (lf 1135007172595253302) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845361676440) (lf 1135030262674980960) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369933) (lf 138005219033136) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 8781713156148537688168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 1134999474738790416) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 864790089736650804) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1153056753664835592) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 79170072240144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664227982) (lf 1134986279256981520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101173905) (lf 954868681635692608) (lf 15101173905) (lf 15101173905)) (node (lf 7986913395) (lf 9076770943156391444500) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1008889886931681304) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1130512367651176462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585126035516) (lf 1062977062656868400) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14899724438) (lf 105560633008192) (lf 14899724438) (lf 14899724438)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 783705505234534416) (lf 15772016811) (lf 15772016811)) (node (lf 14564253833) (lf 8265096207105371308084) (lf 14564253833) (lf 14564253833)) (node (lf 15906726059) (lf 7969822179145682452492) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 92369177567256) (lf 1140973581) (lf 1140973581)) (node (lf 3557187603) (lf 8264916047727113371672) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 9298167931624653324364) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 9076626829067826954262) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 864786796906020910) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 95668786823214) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 140754333892628) (lf 15101272279) (lf 15101272279)) (node (lf 141304157438144) (lf 8707836081472738623544) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1400995) (lf 117653516173379) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 1008900880974069804) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p30137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427632c909ca19b07dc0cd8355219a0212898c2b5045d44be4139123045d44b6221864d0a6a11aa895c5310e5944a640f819b113a1e840415127a0ce2082892c33f02b1448e42e87dca23f196c88f9040a243196c399911f8c1e1b3288ec2b7045d446e30787128ac31104313850308ad157e2af85a10ac144662be84ed0ab9445e2828456904b0d7c3dd434f888611ac0b4834f10491ea6326854108d50e2642e87a8870f0e1c1eb8388a0cb016c0b4403583ea00d23ddc1f70f751f660fb82b5045e03a43ec88910f6522060fb822f2196020a3ddc64700c208c21a7c8810f750d2e1a783d106952f7e03c906497a72f7c63483f717a52f7e1f683e707d22f7a38dc1fb008a086a38bc12502a51ab638d86010e2d1aa635685ff0d5144562df80c109721a5c149911391521f9644487e499c31bec37f8ce0a22309bc165510f8c7e088a886c5150b59442e35b82f30f29442635b8794a20702a406b4e958dc61c52745c3cf1d0b17840f0424d883e10841264e81883a0e0273fce8b1cfe3a147404e8f905e229441b4877901621da3f1d1030fc53a2e74a8e8f0e863a2a74ac7470e8a3a52742c7411d09441e092815881b702a406d5105824a02a401247318ea61dfa396c72d0c121cc2881c8a5116544060f281ed16bd43fe331824ca1fb106483c50fb81f209e405482a8a1f311242e285c708c143de20d8438a1eb22ec404c3cd10262022879c36521e322d43ffc8990ffd43be2fe86c4a1db1cac394837f0ab543ae1bb855a8f1707b43c5509f81520362377c4ef0ddd3d5e84f8f56a1d307fc13c8024a17b016485e50e79fce0edc0a950e586ae08c2871c2b514f5438620c8432a1bf0ab436350dd8ca2436e2218468a1b343643a187411f0943667cb87471f71435e32e86c2a1ab110c032846a911f22044474f7d8e721cdc7be50d380960552868c1fd0cbe1862867c1f7032a0d7c03e90cd8462432e36587a0a193096c15050c7855a1b22862d0c515361be454950c58df61bfc56950c381021f363e690c1913e1e8a3f9c8910fe542fe337822f0d9621ba85ec44308d242ee040881f113a1e82457c8af116220fa85cc27705ad210e44c88428dd318643aa86e90b5942de3298674a16b10342164897914e1d343cbc797112d42ce2208454a163227440f420583ea0812857c1e7156d42b651883a114a11b963aa86e50b5900d618e8623006a081a855c7110ed142a60928154a14f077c21086c8a14b126c2d984b28fab05dc070c5e303c5037606e800b01c11c3620f87d48e0f1c3438386188b271c7c3b744b987ee1a5c3af44b5896a164c25c50a38b7e1a3c7fa478d8b3607823c5c1e503d62ce23b5c5cf0ed505763a987690ed61b8c31a861882af055c006815c887b07ec01f863d067a096c110443b887a0f3c21d446f800e1e343c5407780ee11ba850cfef10bd11be22585570cc211ba7abcf571e821cfc7b1509fa13e3cfc39e8f5ca13f1d1c39d8f48a13b07f41b982570495426e3118204a1130dfc84450998c5e19d284bc6e306ee1cba187c30f07c542561838382a127012c2918158a12304940c4480191022002847c44903f60134012508d89da16b240dc85d1035422e44f87cca1131b8c3975087824a1f4e024834302b11e4e3c987d2a10b197433282d8a01708340124839a01620e2841c67b0d854206331824aa0ff07f4126507d828e0534012507b8c1e1c5283cc27705b941de2e58526a0eb112c237507388961994237507183fa199412647af91221eba837c3ff087120d645888348f6f22043db487b912221ea836c6e30e2541ae82a8576a0d31d4c3b55067913e205a832c6650495211e4588846a0c71efc43047998f3220e2830c8a50fc5417e7f88860a0bb211c45888a0909b2194426505b8f2e212a82cc81b10ba1f4282bc3fd2051415640b889f109d414e37d83f30eb940ee81d86d8a0a31fe444c88a6a09f196c361504d84ee0b62825c5fd0e55412630490478c1e1b0a822c5fd0bfe1b0a800c5dd2001410e3cd88aaa083196c395503f8d6e40cc81ec6db207722bc4588882a073054422f852e910f1e64443501787ea405a809c393202540de3b990359fde2282819c5dd0d6e1dba818c3fd086540961f89024a05f0edc219502d87663f92815c1ff04020f8a814c277054d409e3a984050d421db23cfc79f0ff60d92812c5c30df61d72811c40b20251efe45287be9147228c216502184161004150501f81ee07823fbc8a50fed4076226844f0b59406e17e8328a03315a4273850c9fe7139c2a246dd9fe61b7280bc5c30d221d7a80ac3071fd309dc20083e291473fc4407479587ee1a4436c8883110a1e7c3ca883511461d7c2c78fe8a0270bf41b250118b861d72807c14f03991f560ba81de8d9722743ea46c98d92181c3654811917610b43cec79d10211fc63ce87f0a01b1ae4390877090cf1adc2ee87210edd1e263c488670bf5402e44488b6a0130fac21650078eea40161659003916e1fb644487eca0031adc3ba4fff829e07227fec6bb04de1b647fdc2cb11061fa645887e89ff304940124ff789da14a27fac6d90ebe3fce4428ff1914a228a7f7c8b1115d3fb61e883829fd722bc45b879f0f32228441c875f1fd3164c26a4fe787623f961fd84329fc710041514fe1915e22c4406479b8f361f0a7efc09f0399) (ReplayFast.packedGroup 6 0x3ec42408f3104aa09648ce44818fb2018405480670a6e1944235882909fe4512080c62b040a41648b8406d8fb23ec4784806d0202118c29b855f14b104060868f6880db01b47598fb11ed2043404f80671e123da40808f3109023e4412d82611e3e3f04018828710ba1f2c8c787d988f63e8a240c38d033e0d541c38a38820302d43ec8f6880db02d47848fb11ed2029408091af00da438c04f84811e621f6612a82511f223c7c152819f050e28ca240cf690fb219443238fa309023f02871c03d21c60282036c05b1ed201b40358fa31e6214dc32882b50f671ecc23550e381c63da404581bf225e076c7c8842b1e62108420d90e2a35f073c77151ad8cb218cc12582490442205c10f51ab8c7e08828d4c3fd0866469e1ec82a6a34b43d43b851a38c7e087a8d0c069037202828cfc7431f2146768ca8fc0a33717d47ea51998e863f428cbc7471f6146563a38f908a0f00e48b8820709f2141a8c9c7411fa1464602b916ea2c31b2c8c69125003645828c7c65100ca07dc22186cb21624634892846b0146058c003518d8ca201943659145a28a08ba44ec2d50cbe41fa28cc2d51139144e28c8512832304740c88166a2db018c8b650898cc642228c5c3ad086510d620b8434a31309fc30c51878e3e2d323b2c7650d5946162918460a307181c35151818aea15b45ad517fa08a42da8bec65322f718b433a517983a607543ef433780c20cda8bbc5c50a4d45a62ba856d148545861a88188a2b3052409844698dc611a28abc62722e1448e118912308d544be0ed841f08420912893c41b03b5445632a9134a1db449c23550cf8bc20772855d01f0c4200dc438906722e1426e32290daa07301748b450238c8e08ba80fc6210cdd3ff68919124914b229486e4f7da09211a2458c6532105229641484ff045d227632f82488dcb407437248998cc643b2448c055219d22361738ffc869f018c1a747d980ba1f62440c0571101115e3238456911318748b048798c9244ba436c3f7222921ae02991688d331b4434c486980ae44c21afc06506bd1ea622187a890cb01948ab48638e6a3df242ec1f52135216e3a990aa8b27176c2c948598b9640e2104c1f50411081e0fa820688a711042294857871e408a119c1f7046508ae0fb822a88d7110c235422f83ee08ba116c1f70459204e210901e88db110c23647c590261f12402c8651009048e432812290772194431483390ca20ea405c86510651e4640587908f57202c3d544a390ba128a3c7c85d0f1d209e42e88269063222441846e191321b823fcc8990ff119e645286788f6b22943da4787914a1e1a417c8a5105d201e45888068ff722c43fd47c991221f22003c89d000d1b8644686e08cf321e433c45fb90da17ea429c86b0bf5214643485fa8b33216c2cc482b90ae1662403c8510b31201642c85988f6b214c2cc44a39056128a1e6c80707991e1e40283cc82471ed409140078f0e001a3c7c78f000d1e463c88006a267017c8ac512580ca44ca126c1fd0499443e0fd910e8ddf1d5437750dd80ca43723b5c7530ed542fe20c9030849307f4124424783fa091a254c44d0951088e0fd8222844307ec110421d83f6087210fc1fb043d09160fe824488c3112423047698ea61da2188c201062113de22784f6843707ec10d476d8ea61db2808c3f92021420603a9080a13b01d484e507180f241c2813c5cf204d40561ee83d90705227e2768558909705b401242ab824a4492152c2a507a60aaa3efc599079a1f7c42c481f806e445a40bc41d20291f0e3e183cd0fbf219440345078626056227fc80b0fbd11a632d872888af07dc15b86d3217d115601b844310e221bc44f889d102e207c22a845708d611a428384ff0bb2126c2cc884b0a8945d600580f8a10307f41bf9080a2e707f412681da9083229442051178882188488b516d888645b2372c6e50b5a04b427b510d80f241ca290c521221945c62208456846307dc118433783ee191c19b512f83ee4564161912e81fb03f404050ff80ea07f41bf90fea2d707f48b5516f805606a4041516d8a6e11aa88ec1f722392f7e0fe837517bd21562cc884b9096226442a516b86e62f7a8b4c6472261459e0399074a2cb188432186d30cdd1eb60858080814f13540538837114a1eb28b1c6630e5119f633e85ac90ef1eac43b866ea2c31b543374555a182020a2a8c5550aa1144e28985aca2bf172c29447b1913a1ec234cc28b0c4a12bc34c5151800a059a401c8b110060f320c9c19922a1050e08e81930a0a00dc0a1515d88020d32898c1f72261456e0878084a2b3192426790daa2af0d5489951558956427a297c1fd17bd14ae295859d0a5d44b6032912c90470ff415047b38f66208a8a9c62f216d454602f84430a6e11ac1a78823000a1ece44887b301d1453e32a8674a29b05ec394514b882e0e041e88432a29320543dcc89d0f710cde1aa8230865f0cdc19783e2a25b44b489190e583ee439234cc6770d31451e05480fb01f10dbe1b783e2a28b0ab407c435f88860d7c3d491332247448c41345518aa216b28a1c059225945060d68084849707f4125513f8036037a89ec1f700ae439632790e4810f19ec3534085810a0004043513b888200bc22b5091836a424288dd11b0d4544e613f83e2a183430440b5137805e158289ac6e30e5144ce0fb86510461)) (q (ReplayFast.packedGroup 6 0x183c2ff871882033f348da8fc102d23a6c43b8f1f1ed2188c32186d302020ac207ec02900a603f243bcfcd236a3f048e091b91f6241cc1c4887510ed46e683987a10d963f340368e5323723cc402b911d1ed146e68df9073071221d47e691b51f82190c80f866f1f3e186c30f8747009a3f447c8833d049e08828cdc24f22d541ce0b48e9b00da394c8cd810900b241cc042519b80da394c0b48e9b0052042404048779f9a46d47e08643203e471222ac877010105a67e691b51f82190c0368e5302d23c7c31184551ed21b4c33788750712456a22ac45520e73e8c0368e53035a132e23b8fb082d346e40368e5302d23acc02984cb02060202265c4551f463f348da8fc10c860e2443a8f690da6407c2654169a3923b8c02281fb237211547d1844b236a3f040368e53015201cc012811b0226473c83980830f421b2c3dc919b0a6205fc0b48f08a0e701b4729805500ae3c24798817f20e5473e03681a11ca547361278f90a3934724759811300da394c02284551f46112c0fd91c91d6601cc0548025024a3c2402a91b9237602043d087b90d96046c8da8fc101f2466c156853102d2408c0b5819b1e620d447c8824f0a5d466e03980f920ea0ab4332919aa37701b48dd8e52a39301148dc8f6900da394c0298fcd236a3f0432186d30576041404087a507121fcc43a82f9203e19bc1408f9f0c3e443c1a18fd0899711c47cf44559f9a46d47e0864300da394c22a80fb099642f48dcc0272371132e26781131d6511560368e5300b23f348da8fc10c86132c013804700863e7c7718621237e19bc85588750a0a0e2422a818f010546fe8da8fc123823f328cdd0231e61132e0368e531f9a46d47e0864309963acc26791b9020642f2265c06d1ca6132c01791c889973f340368e5300b246d47e08643237e436c26584c508d602d48cd8ee30342020c3d19067239647267cf91c3897a427a8cdcfcd236a3f04321806d1ca601648df846b0a62436c26584c5015202d48e191c91f62147c2418f9f239620743d580830316466c2c651cb8c4246ca8e4c06d1ca601647e691b51f82190c0d6916d01063c243d0838900de049443a918d1e6207f40128f6908921b4c80f8f9ea3873f340368e5300b246d47e08643237e436c26584c508d63f448e191c78e823ec28e1d1b51f823f4430f80b5238621c483391b3238b120c7cf51c3a36a3f047e8861f1f9a190c33791c18da63da28dfc06d1ca6016441487ab237246f604091bb821e3da28dcd1b51f8201b4729802d005e00ac78f8f9f1dc618fc25e8461018f120c29180c6a36b01b47298f69021e46d206dc62b21660814255828101b546d68da91b7890a3e7a8dacfcd08f23e8c324806d1ca601647b4802f217a020426284cb0f461e84833908b0d9642c488e846b1e6246c478f862b056246ce8b890b30b72139c25b8831105546c632c8253235f18cc33a51ad9e3e01148cec25323594476325911ca32b01b47298027005a00ac78f8ee323270974319918f867608828a8c31f22a1455603680811ca545463148206a28b06b4041512f860e0e12871c4791f452b860368e53004e00b410f8f1e8f9f0204865822e835301b472981a908fa3ec23d7c06d1ca6066c0c78f9106763b8a2f3c6650491123603681951ca50ae632c867480db124403642b180620a1c102425580c20d54118419f8c7a0882036c47b00d905c60a78ff6824305c4098411f88323f9a063d1931f6101b67d180c71e3e00fc0368fb1013a026c08f811709263f04090821f0c7a464a090c6451f3e3a6c01980c71e3e00fc7d88121044218f47e88561102a42c48b68f09039e1c5c77141219d36031c78f8fb108020a9c1ec8121067646ba090cf691f2210cc0d7842b15cd047e2468fc1018e3c7c7d887411fa21d1c21e8f908203422c075c8710cdd031e24380c680b7016c3d887b922a203a2063cf9f1f62031c771850500da00e47b48101050e438a063c0eb037e031a075c2551e12080c0368fb11ed2045c74d82a5050e066404e8ae0818f09547848f9f007218ac22081f500da03ec7d88f691f22067c08a81171d663a6c02d80a5050e10ac10287cb0f9e1ec400387af0f9203ac0748121023e031c0f9849b05720ac40ea81d30bce1f7a12acf9f00da0954871c1171d35416640e8793040d09567b48255007218ac7d88287040a1f4440d82ab22e23b8c27c8481836642a212ac20300da3ec47b4803d0076023c0468ee31d360a9414381a515c101b67d8806d08f63e8c240825509263f02432c0650ca24472155c50522e1095678f82ab04aa4652155cf69004e010401e803b1f3e3b8c74d8505050e040212ac1b90c8a3da48d082551e6201943a08fd120b21f6427c850505563b8a3ecc0390c4604048b8881520ce1b2c438822f05ce19ba240c06d1f6200fc2498fc10e8e3e4412d91a080db1f640368fb11e1214dc759805b1ed2124c7e0864508d620a427f848122623cc2240c4931f8201ac8978255232901b60368e9b00763c247d88067090202840c590e31e62018423d8fa30a6e1944235882909fe21947c881bf1dc604741a750e38fb2019c24085191f9a01b474d803b1e123ec470680630a6e19242358821104e419c43a90e31f8212348d68f9f1e3e18ac01c91552165438e7e68f690da6407c82cc4871f3d12060368e9b1e12) (ReplayFast.packedGroup 6 0x1e8483386cb226217e43288fa308fa3ec423a82ab1f3d00160368e531d66014c0808f69020a00147e080271f22465484e82570a463c247e880351dc6063c0fa86e71e3d07d6314832300fa1f341034035800a3f040138f91023a00d478f411d8092464a01ac0051f82009c7c8919500da394c7598f69020a014c861803480b70e240404035820200147e080271f22148c7e88629213a3c248ca806d1ca608140ca80051f82009c7c88257006a3da40808af305ce2b8c16980051f82009c7c8909d03b5009e01a80051f8201b47298eb31ed2041402980271e3e00b48aa87a320ce016c784819b090a04747cf8313063a18ac77182d102ad016e0368e53035600147e0806d1ca63da40138f1f005a3acc029810522aa1e8c84591511fa2419c01a811d06260c74771812503ea3a6c02d82b083eb07d40218f9f0c56141a263c5e303c1009e0028fc1004e040201ac0051f8246dc0c580051f8201b47298eb31ed204140298101005e131c7e88627006a3e443b28f1f00fa1e8c833908b040e0c8c77181c10ac23ec23b2c2570dcf18cc85b403580da394c017810122aa1e8c84591510069131e0c580051f823acc7b486e704a63c7c08e806d1ca600bc75980531ed204140c58101000a3f0403f87a320ce422c37382531e3e18ac85984ab0a463e441588e9b040a0a0418e8ee3098e010c00980de8dcf454c08045238c5e095c85b44c7800a3f0470684c70c5646b2263c31300da394c0178eb300a63da4082818b000a3f0403f87a32116419c7069171216613e425584c71f620aac7718043233a3c7c1028281227e056a263c00506f3123c7e042d180da394c01784f922e10a6e373831083eb010c291815a823b01b4729802d020a014c03e87a32116081c02dc62b236d00d678f80278c66094c85b400580da394c7598f69020a040432f8e0d000a00d40c580850f461e843d39067100207d4124824b055a0b4c1688351004e04747cf862122e213e402d8f0920ca0de47c883e308560e8c18986ff1faa1d947e841938086056a08ec1010cbe0924156806d1ca60414080865f08e23e8c24186451f621d1c0c98f9120ca3c22013c1010cbe01b47298e0d004e00b40178f1f1f3e18fc570811d044107d60368e531ed23acc0828035031602143d090b100f201d47d18f090c8a45b47d881f5005e47120faceb300f23e8c322806d1ca6014c7b48105006a062c04287a12162436c263846b0bb201d4784916d1f621e8c83384831f3e18848df90b2823b092440b824a806b00140368e530202197c70687af1dc600d478f811d00ea4194124824b1f220b4c1688379034e0f8c0368e531d663da40828a31023210ac022829b15ce0fec10d411d80da394c75980531ed204143d78ee3005602043d1800502023c240c7811d11fe240c2378aeb01ce2b8c16981da806b01b47298eb300a63da408287af1dc600ac04087a321160014080865f0c4600d4103885d1f220c4c8328f09031e2bcc1738ae3077a09040fa506580ea0dcc12547af800a01b47298f691d660414080865f00a638343d78075024a092412582d305a20dcc1bc83e31f220d0478f802d0c46470404087a320ce422c2839151040e3e7c7e8831321250d0602483410e2d1ebe002806d1ca63acc7b4810500a63c248e487af20ca009c016802f1e3e46ac7cf506580da394c75980531ed2041478491c90f5e419478f91c103ea00540a9506580da394c75980531ed2041404087a320ce001478491c90f5e3f4430f8049044218fc7cf917109f241940ac47af9fa2187c18987af0f46422c8e58207233d472e7e8806d1ca600b48cfcf1f0676467a3d7c06d1ca60204042802d0f5e3c7a8e4cf09000a01b47298f691d66041402991971e3e00b431191c906260cfc1038f910fa2066c1c4807ca3933acc7b48005232e3c7c8e090650cd201b40ac81f50a46147c03c8496a38301b472980431d3646e43e8838901f9465e024863d06860882832c01503eb040432f9172800b01b47298f691d660414080865f00a607d47d18079232e3e7c01780810f461e84833908b0f7241d429884771f62445c2b08ee31fa200148e0811b024a3c240ce9064a38318840368e53005e45c427c87d31e3e46e428380431d3500168cb8f9f0c42040432f81f51f4601e40368e53005e3acc0298f69020a02043d1906722e211dc7d890750a62445c77187a10f621ee40028571031601b47298053020a02043d287c90f46422c3a38f91049e3c7c42e82f103e50016080865f00da394c02985730e8e15c47c891c1036a0ebc784907f20ca0ab400251c1948e13845af519783ea11c47d144cd9f2211cc8cb41f583ea3ec48e281f51f6219140368e531ed23acc0828053005e188404090bd0f461e8426384cd20ce42c4859846b237f12ac8e580b51faa17d408c84e283eb19140368e531ed23acc0828053237e1e8c3d09067216211ac0fa8f9f005e18842b4917083eb01b472986451d66014c7b48105237e1e84858916d1e1201d43d887a32116110c080865f0e8e3e4412783731e3e41fc0fa802d10ba46e415682811d36011c25e91c1000b001407451c188de028c06f51bf80da394c0408085005a06c48e68f1ea373188c15851b58c7e01342305073a0ea15348cb4fcd8c8a00b4311845490ef00bc041416982021d1c7d886c70a3e))) (q (q (ReplayFast.packedGroup 6 0x1c444e824f06a23da47c8874308563f441d183130322059c771811b0092147c0ad40a79f82191416087a1216211ac07e853d0d96436c2ec8443000a038c08086af03ee4494208835902c6001c250827322f2128405340fd800a3f04322806d1ca6063c78f82c10f4242c423585311e121b2c07e8f31224a0d4403783411f22424477181cf1d360de40548189211e06f41a7cf9f069e3ec21bcce9b1e120014037801b06e3044c8c6434180da000c0b4c38d04d103f6002810105aa03f4771800500de073c1a08e9a81fb063c78f8fc10006093c7c887431fa2040400282d50cbe0d0c0b4405b8a62063c78f800300da394c1b883791e12016c12780fc80b701b40018f3104d244941a8909100b50de6001806d1ca6066c0b08f91224a093c7984371800a01c40378f311e12058489242c180da46f4729418f800600140368203031e01c4133418f9f82063c7d182c11d3601b472980591ed200b408590c323710b0603682030006001408080a904ce0b54160418f8406000c002810100da1974039907504d6099c44e818f06e206a62f181de806b001403981010cba41d40368e53006a3c242a68fb101b6015c798818f830e227206dc06d228a394a01ac06d1ca60154041819d0995009e084808480073da40368e53020200140138f3100ae000c78f802d01b602043d1908b006a06a474d82b1237218ac0c78fc0835306a4002803500e60d0605482c1822603e20d4c06d1ca6040400280271e62015c0018f1f005a036c04087a10d961e8c8459067006a0ab4811822f1ed23f042fc82b108fa11d41028e9b1f623e7c14080a9035242cc77184ab0086037a06dc101000a00d40368e5300063c7c01680271e62015c07d847908e211dc7e08f9f1f620d3c77182c1055a408c7b487d70216419c8458e9b0086036a160c005006a03ec039806d1ca603e405481091d3500d67d1834100da394c0018f1f005a0b043e5820510de0de42398101000a009c7988651091e00d47e042c19f46040400280271e6219440368e5300ae0b021bcc4731f460d040808005004e3cc4328806d1ca6000c78f802d00ae038c35780810f461e8484586cb040a081c892822f07de0bf4208826f0f0e1fac16582e71f9a0de2239cfb11f46040400280271e6219440368e5300063c7c016805701c611cc7e091bb217a02047e687a30f42422c365885d224a408c208888c806b00d43374473820200141a0806d1ca6000c78f80271e6212147cf91bb0ca200b402b90bd01021e8c3d0906721161b2c85890b322e208141039125045e11ac24d84e70a020fbc17e841104de17643ef434180063c7c3118fc10202186c85b403585e63da2001c00300da394c0808005004e3cc402b80351f46197483a83411dc6465c7e884731f8212242c1857b00da394c2a68f090c8e015c8dd90cd1f220cec0ab448986823b8c8cb8fd100da394c0808005004e3cc402b80351f4611cc8e38fc088e701240368e5308ea11f48c98f9f1f623e4401781b10aaa15821a0c0351f46040432e83411f3e11cc8d78fc088e701b47298101000a009c798805709960d3e015916f2182445a1a0c0351f46013431f847508e608847e08fb10e823f4419e84cc806b040401a86e71f8107d62849156820b14c41a89122806b01b47298101000a009c7988057006a04140fa8ee30092465c19d8fd10442187c31f8f9f005e020c3d1874120ce3ec48b881c10dfe2b920fac035020200140138f310ca201b40fa8e5285831b2c863822e820b040400280271e6219447c8806d1ca600d40828ee303eb00ac8638880820b465c8cc403580da394c01a80fd83563e4201ac06d1ca600d419d81a11dc500d60c5848d1e1200d402dd1cf1dc500d600181fb000a012409283410442086c301802521d202a4153400380da394c002806f1e1206540368e53000a01cc7d180351f8204040138f310ca2110c0378f0900ae038c357805b0fba449400180850f461e8485890dd22da11ac7d8853f0a7a058c8e2906700ae07dc017862108de45c485984a10b72135405bc7991055000e0808005004e3cc40398fa30ca201b4729805700de3c2401a8fc100b61f7489280b7000600bc1a78f9f0a6e120c7d840b780da394c328844300ae07dc04187a30f42419c85890dd22da11ac7d8853f02c6120c2378f9f094218848d980b72165016e0368e530712209c041916d005e47147d840358c6642dc080402780e21462002c06d1ca63acc02980271f3e00bc08280810f421b2c0028f31006a001479886510c8e3e8c23c8fc0804f0014798806d1ca63acc02980fd03ea3ec42448fc1004e3c7c01682c100b60202160c623005a191c02987a30f42422c365885d040e21ac811823105fa0fbc15e82c105a7200c3f08292804f009c0fa8fb10a3a03f474d82d1897a46d20fac06d1ca63acc08181f500da450472941f5800a3cc40368e531d661e8436584851f8221ac7b440fd800a3cc40368e53090a3f043238eb301fa1e8436588691ed106a601582aa806b44c47b440279dc6009c7e080351ed1041602d8eb2806b0014798806d1ca600ac7598053020a00d481c418f88ea3e7a013c0271ed1016e03681031ca5009e0368e53005600147988eb300a6041401381a91f461944434803580b61f72013ceb3000a3cc40368e53020a00ac029807d0f46) (ReplayFast.packedGroup 6 0x9bc14982d30fc23fbc3f491fd8eee0d6c163485b8b9a100c42d421d867a08728fdc6370c6a14928fcc17f030a00928fbc5d70b6e1ed28fac4ed0af6149a8f9c34305bd1c3e2d991448e131c243878618a3cf09bc07291e6a3e3107c2f191ef830e077a8f6c41f02ea076a8f5c5e302ee07728f4c5e302ee077a8f3c2e523cb10543609006a3c7107c0c181daa3c3106c3c151df83da234a8eec3e905c6477216fc63d04450b6e16f83d905b512e62d987d3097147761378292a3b708d41c351d98c66088a435c77308fa0e7443551d78e3e44fa8eac71f09ce126c2dc83cd0ee5474e36082caa37317248dc50058d8240143bb51d188320b62436c26f05ca21b28e7c7010651473620c902ea3970ffc3bc8438a3930fec1d98436a38f01c412251c585ce09bc34980c50525433686688a6a3830b647be8382a37f1dec21d51bd8d6e3fac80041918596064426a51bb883240b28dcc77920d146de2df875ea3671c8417e90f50ee51fae17387eaa35f0fec21b51ad87f60de28cfc71f233b225c80851998e9a11f43b9519580ea09123fec63904390d863c387fd06c1455618d81d6a087455482181d6848f17141235193896e16542f4518b85fa0e4c19351798cb61b128b7c5b10ae217a28abc26f05ce0a4a8aac6970b7e1d828a9cfef200145462df84b8a28b126c25b51418ad21be43a6513f89ce15a42a2512385e21a4c88bc40f21e31adc871c5dd0f4d4336421850ca187090474050c18f1e214a85ec40f085942de2078ee38bb63b8a849c40f0ee5423e20b918aa0e7048c2a247658f4e1b642ca8765110941961d58432a0a30bf41c98e52a08f082c1848344a0773fbc81bc5d705ed3fe6390874c915f139c2b4871f0a1a22bc3b94fd1819e3f427f2c20b06893f5635c87749fa303240124fcd8416098a7e0c72310ad228e451875c9f631c04729418f8b761d340c7875c9f471adc3d34f9f820212c27c8d0f10ee53da624d84b09e630bf4729c3f31ca53c7e27881309e13045c15348458f8a2112771c71f0ee53ace45090529d370a8431c82209ca70ca43fc8e0d914e1d725d6c3f90b862b96341875e95c3082c47f89038ec60a8a47fc20b068d22761fe8378911b13b42ad486b8dfe1d3242ec5df0b0217da426c49b09a920f62df868f10570fe43af4801829e0d223f8c07100491fae35c87a68fbf0abc1b147d3915620ec2f447cd89120bda3dcc57309111ebe2dd90528f4f40ec3ba4765905e12da373c5e10e191b96348901722260a421d1c72705fa0e8a158c4210561188e41c84d08c3717742fcc49b0a31153634184b68a7f1b043ba44cb8996134229ed0510651148e4598ff120a514765d686c116fd14663ba883909a9145e1ee82a28a0f02d40eb45018b761be43ae405189360142266c6f92021132e41c8776891b1c847ed44898e9a11f63cb88b488eb202c45c447389ce1ddc1e6c80511710e8e87a877686f3106421c4371850a1e1a1acc7270ee50d3e390816106c9016e1fb86970b7e126c37d805b0ec10d062ee82f788261c843b942478bbe091a168c3ef0b720314160c14103ad0ac60798e8484e70edc21d4167896e059c0eb42478af217da10dc5dd08261c8481b905283a703cc16e419d8cb2091a0c8c7f11079063e3cb88a682cf20c43e0416381320462091c84d1171040640588aa81fb12a42d640db8c6a1c5430786a2818f105c1d28fe4814f012410d406d846a0b5a02dc8a91062014606284b6806b167428b86e4800f01bc7fc4003806a121400140058ca208ba001cf6900da394c7cf802f006a001402d8fa3000601c40378f311e12194402887a1216245b4003405180a200d40368e5301060674003c48f1f61000e0368e5300a23e7c01780031e3e18ac05380071d35029e158810b2185001e7cf805b1f4601b4729802f00a2001408080a9000e3ec406d81130f42463407c82d51e61001e247803480073e7c02d8fa300da394c0178035000601440808653000a094c1608f310f42194436590b1045e11ac15682af05661b1c30880071d3602a41b840078a6200d400182531e6209747c886cb00a21944118835306a2095478481f703f601b4729802f0882073c0e98ee3079a01240928189004a06dc0518fb1000e14cc091405b88f200d2028c03500da394c02c90e2806b04040368e531f82063c78f803500a2015402b80591e123cc47d1919b0cbe41cc7c8403580b63e8c7e080351dc601b4729847108ee0d3a01ac0a7031e3c7c002805b1f4601cc080865d20ea3f0401a8f910e8e1d0c7d88fd10af60d0c0ab403580b63e8c0368e53018e0e242388f9f005e00d2063cfc10006063c78f824f1e621f7481182ad0d920402053cfc100b63e8c080865d000a01cc83a818f1e3e01b4729818b0b063ec42388f9f005e188404187a320ce15848b88fd109f218f41a190470e31016e0c78f1f1f8201b4729805b005e00ac0148f9f1dc63a6c06382d080b701b47298fc10c8a063c78f8003000a040416087a10f4a1b2c85887b90fe611ac02d80fd02be45b47d880a720463cc412782731ed23e441a887431fa218f40b181c500920d0c087842b04460a0417b41638322059c771811b02c509ce038889c82c7147c3e940a7831e3c7c7e082c10f4242c432280fd22da3ec4365846b00b61e9c40087b90006001408080a71e62)) (q (ReplayFast.packedGroup 6 0x409481a8ee2a67318bc33a86090e29473e0a091ce9f63170c0a08fb0a66f00f40a953358bfa1c52999c86719a94cc60958310a35701348d5532f8c5e1c52996c00d002a0282729c5c31ca54cae15382a3265301140cf5327803a003c06c52db8e424b6a98bcc99262e33a2992c0bd17dd4c8e207900085230fa41485321a0c20a4a954c3b525514c760048154a57f100c38885cd0ed941de22f815120ed289e51386b714094a4698e9291257d4c7e3048674a63b4a4464c531b8d2e33f298cc5910a894c5e20990f119a9499e9338bef05e633a298ac45920ed444e0ff81fd05b13c367a18f0d051a39c214ad11305294c4e31c86a4a6231c9c3bb51398eae44e2987c4ed0af6172c22c85248307060c0be8024a61b4c1c03a82d6a5530c1c954530b9d0e1d0c74b52758eaa49d2984cb6b05e62ef2983c2dd05ae197c125508d8b964232982c00901f11b8e371904b0e254c0e276857b0a514c0609185428ad7176c39383590ad6139c0b09072a5ff107c1c14191882a039436085dd0936064292fc30724bd4bf62ee9004a5f700f40aa52dda5ba0d1a1adc4150fd20d6a956c14b255943060c392d8844f08a411390c0a5f322cc96a52af88223fbc3fd92af1005474e20a80e523a514462de8510a5ef1054165c6b90595144609d85730a214bd620d81e0a5e7178c0c381e2a5e3198439552ef883640b2038c07107094bb62d4859f0a4d4bae29f8d0aa5d3177466a5269a4d2077a973c78310b51d9617684150d721d92972c78320d1498e9318b9e8a33177428c50c382f2430a199c3dd06660a8a971cfef25ab1044806432d88020cb496a52e188c246d402382a08a2f100410a8516a5bf106c21b52dd87ae10da962c655258a1caa96dc71f1971454e2099152a5b30c1c1c052d7915a1d8296ac29707c54b4e0ef806f03c14b4645092cf9fde0d628d2c713068d0d4e1a991a4a59b0f7415042498b1a3ef2038c66300e20922965c6550e554b2627b85aca58f105477152c58c0219d2961c6c11a154b0680887430db546962088357057a469295bd2b7200614fa034c06903114afe1cc8b388a2f00ec1504217842e145a95ec41b086501ae035824aa577106c7f352b98bb63f527f4c4211fd13fce2b58ff2a56f1b0407282cca56b05843938366a5670fb43ae52b18e422f9a957c2bf0ee12b862018ae0a55b083c1a552ab81f6138a358c2750d620b2a954c235249914fe2ee853ea54f011c29352a580ce01bc0e352a3837a077a93fc20124fd4a863ab827b07c50d6e1ad82c6909705cc425529f82da3c7a15fc3cb057e0d8a94ecff10ebd4a6e1848fe8a50f03dc943418f8df215cc0c75261a2a204049305299842a427a94bc1e1015249ca94ac71306954a4e05f883122894a461d0839716554a3e1cb8b94a4c316fc34b9260a51b47e40ef528b85d20bd4625518987ba0f4c8c4528987ba0f4c1a3528781ea0092942c049043d4a0e5118a270c314a063488bf6a4ff0c24012527d85b249ec16e5189a05646241f15277881a49da93dc071049549e61058266a4ef102c60f527586160f8a939c1df03c201bc07c5271808e1182937c01b031149b625f84e2a4d701ac122526982be0d92933c2f505de3022932c32d07c5498e17a8bbca4c303048a2525f883e0f8a170c42105c11b7634786dd236f1a3c8db525d829e14aa3f5c2770545169e20a87ea806b169c01a46e587f21b92911c6472445481602b92049fab10547ea524f8ba6493a90cc2e92431479e2ee91e691ff100447f42ab806e0aaa898c05d2261128e22284a286b3104c1ac400580ca001210ec63d043907d601b81f4a113153c84447a980c61ea286cc41b1d093e0e86c87350e7a1cec7c142238c72088a8c2c63b2309468e02691a2a3730ffc8dc510f809a443a92dc41b23d149662f085870bed3e8e2eb8fa2a4af100c0a7871106913a0611a8e8086b3176c1ac52559a9e16b21adcfef0ee20d6c401525387b20f3c151525185d642d2927c5671fe501b620e806c8b33126c2dc8598a49b05d420f8380a4970f741e8820b05451fc616c82dd01521fc228bc4010a2e0d1a924c3ed0a01491e350876aa48b14ec3da5243841609aa111c045053e088a1b4c02f0c4219141b480830f461e8483390b122e215a490643698c8a00bc31085730ade43b48b8436786d20f1c1b3424d849a077a811c057204546160259184a48301a409281b3031148fe2a5872ca23718d488d523d8ec648ee2fa877aa4731adc60d5237808e125a91ac3b704c548ce06986a2914b0194452487980ca21e2452c651114948c60a0813b146d48be40e87ab010948b632f86c2a457188485952298cba1b1a913c77b09b61a8a912c0450c720a7c10f48918c9e2242911c61d0cdd20ae2e1882a8bcf01e42f352218c22180c26e86a6a43f294c0628a4aa43b0ed4131521b8356021290bd2172432299c1738ab6a4330b8c1758a72a42f298490b8a86a0f741ec352521785e229ea8f9c04923e542ee02c90bb228501f63d1807ca42b031458050838cb6420a909c67b0c6e12ec35352118cba420a907c04b0e2d483602c846aa41719ec86852098892112c24b520786ea1caa902c1b10105480e1a8912490fb181c355445580b21b5430e864508a91a6634c887d103642ca8ffc60b23fd480630686130d8547fe30886c285a7) (ReplayFast.packedGroup 6 0x4e9e1eb83cf068d4e7e0fd939ea53310041519299054d456627891588ddf0c2c37753a3889e1854305872b0ab14e8622786150c161cac2b1539f83fe0a8a090c4f502413e463178633068d0dae2098f9106d54e6e8da83468667100419952c986120f7c18592c8a1ff43fc2ac5383876a053c9c1527183f649c29cad39511920b8c463539585de0ba44af40d181a200928acc30922b121f630286130d55048618481208e1717f443e46ef8e161bba9c3c56d15dd4e160f781ed14a149c60fe82628c6f18dc938526586120d325aac5750ada15c45aa4335866a49929bac1ed15394d5e2f281ef0f1607a451d535587ba0f4c1a6524ba4964c961da88fea63315b42b88cdaa62f05dc2c1855aa6230b9461453098c1217f438951a583f608048d2521d841648728d2c6170c0a4692787ce73051a3c3a576c57115d94c162ba93049e533ca41aa8ef0a60b15c459a4afd8ada2bf2937c01324dd204620788111dc51c6630a86030e311f8e8ab87e31fa94bae98c9052a5833f5481a91b69ca71bec7294ea98d763aa295bc2fd27114aae35692631ee50db61f1836d05ad432e81190cb2321499e31e8714a4c7498c9ba8c8ca4c71bec9cd437b972a2e341c78b9e864f0dec19346fd8dfa4e14632510983d6275a3f7c1eb13b51dae01d909e8017002c98246f58372077a375c09f04c50c9e09586eb06210b2e0f586f519d20c9c1659247199610143c580bf0b821dac64c84130fde108466a91e90bba1adc24d8ce3262222cc41787b5096e139c3418cdd200b173483447ef8dea4aaa160c3f105811dae8f6870d01c6166c2e8906919aa1a0c35b914505a73a3c42642cb8dea499c193878b059610848f48ce305a64b02160c5bd05810b4e16983d126fe2e7a169c70d0b3610848f48769173e05d41d792a9046a476c88a82de85971bd45f783f5264a1e2c9338ce9064e30ac20a826f0fde3264165876b079e47a4671840327423192165c26f0d720b4c8ab85db0fc2338c3f491eb01c60b2a3b5c6830d261dac66547ef99d230ac35c841502ea47b48f8870d01c6338c2e882cb0d9233543f78ef3200a20cc2a084d6a1ef1c845ca46f5864e0ffc87b43878b9a1492193c6f5221207ac37a838719aa108419391af0f1647a42e192b724c60ebc1da8c9918ca148c43352b799c64adc960cc990e4e1cb47ba52b7875e2e7a1c3c6f5235e0e1c37a92ab98564d5c9ca4eb3a70e3aca8e4c42d25d62032193c6f5064e44260f58cea870f0bd49ca432783d61bd45cf83272212472437a8cd50d6e275c4ed9309084247a4955810f070e338c64c8727013e1cb472f438782ea4db411a8f7d070d4aae2e183f925563dbc7fa8683013e4d5472381031d5e03d416a884b04d2123c0e5432783d61bd495b8c2b26ae472464c86c9064e1ae496a88b3116e3fc444392c0a56f07ac37a930902ea1c342e8841f239230ac66a9357082a3f5495b88b3044a3fc496c90110df63192884c6f5239244240f59316a64320441ac5317a4ce2fbc3489316a2131bd49339309239247b407181eb17de442466a45f98bba1adc2fc53098dea1e2a8e4c6f5235f07ac67446f5a69a1bd223ec47d0e9d1e5680182c88deb46bc9cf841b23924c8421d83b7177e2dac98486910f2a316420986f48f2b4c243ca53a184de4d0a9ccd2d1202d4c868d783ad087546be8d793988f2b0fcc3488bab0d6e43c43ca86d9079203fc442d32111094e660f28af0a35f106c9cc93a1076246ba9d0c1e5163d4e66189939f27424e8c34882f30df64e629d2c8a1202d4e8e0f28afea74307945b0528d8bc64a329cfcbbd03ca09cc5af52eb9fde4baa9cec41326214e6e37c8c7ea7333dcc83d8f6aa72f0b0c795538588464e129cac6c925863dba9c9c15f10ad4e4663b838f19594e3e60a838f183d4e361f6875ea70f0fcc3c9453d8a7a4e1a374c6610dd14e2e38f8fbca71309bc1f78786a70f0fcc3b0531b8d92199a940d28119fe302c3498d1ea5034c6c3479280a6374c6c6045247880a491a9c2c6fd07422c7a9c1c5891fbd4e0620283e2a6ff08d41d7924c88b3172c22c84c2a6fb18e435146b58d6a19ac36d537b8036005407c537988be013a43fc4ff10fd04060809144a6ef0e441b253758dfe34529b9c04302a54dc637684f506214dbe20286a12656409a9a5d36f269631929b7c39d072632629b6c235083a41329b5c41326221c9c0b090f2a6d347a439653678842183430986c322254d9600d800d01b14d8e00d80d8a6c3176c2ee8d04a6bf1abc3b75065882e4192988c5db26211e4e17e8792a6bb0fcc8db535b83f607f413253598d923dba9abd28b05da33a29aac20d01aa0a92961d2c318964d4e35b8c3ca5871ae4961502f883640ba9a8c2fd204a1e4c450534f82c204fa9a6c41b07fa10e23c9c721255d08163c9820485bf099416f82688dfb0e741cf8b388deb43c463b45fb8dea1bf42fd46578cae1862166c6f105994d2e1cb8c58a5e7107c9795349882a104c60f534786360a3a9a2c3ab08754d0e20886b90bb60e8a16fc03f05bd1e461e58315051d04fe209872721e60d6209ac135027e1e4283dc63520f501c68f6817500e2493299ec2a10c724cf2949d29311514d0618683e2a67f09dc81482a3008a18cc110533d807e0882193c6b91f290b36101832685930b341e482c8a677)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c69e82d91a7243941ab82b70fba308424588270a621adc23645638cae34c469487570eaa18642b18d3d020b194403287550e52041439545639a5634a43ab83db07be1c741c1897d0ac5195e3ab87550896195a896c125036e0622892c1a710ed44863ab85ab0b4a167c6f08dd508961ba22aac5552275437e3a387431bf135960d881a71ae5146e31f87550ea6359223fc7530e6a11fc6e7851b261141b63ed8dd2a09f1d4c91d847e914b0adc45286b7131d25f61f083db0d5e0adc16c872112f9372e033866904d1361639c873f1c0637cc6b2c51b0e2526d63ab90d68ac71b0c69c433780ce09a4338833689171c7c60e433783f60f7c1ed838100ce09a431983370eae1d5430c844b07be0f6c1c0848b0fb636b42d285a90896158c70c8357111f1c7c4da47db87aa15ee1ed87530aaf10cc3be448b9b3636146e2835f1ba10cde3aa92ca84bf223c3ed425b9ba61cf470c4255a7c24f746e3422d8e8e3792033c25f045a019c23d8de680cf08b412f80670d96096c6e482511b4636dc12a8d89216201943288005224a435488e9131055a0d446b285312242380212ac75700c209541aa911d0c8208ac86f8e00845b0f6c11685a503bd08b6128822d08f64fa2116c25104b6019c19b86cb0eaa08b42bd9039045e08c415683511aca122c33085570e65122e85886cb223a08c41a8822f055a1cb43ab853108d6122a6b2c35100ce42c412d8d651ba211ec6e28da78e4e43526b2c0670d9642c42d283db21ca359423d8def21aa14c49208d7d1b4e026494b81cf1aad369e85890d50a6202748b0457b845a094412d8067066e42c423d8d9f08d614c46d393e70af5369e6cd83e107aa16941ed82d92266369c6ac86d30866045421592971a8a043455b457b84a2096c9f2422da0da01dc836800104a2096c03383371b9621c483386cb0eae15ec032904f045a0adc245d1791bd508b6032848b07aa0f6c1168351086610ac89681af034637946b8854f2481413e1f0875507b60ab416c822d0cb60d4480f87331baa153c31091711bca13e440f85611ae237b40d990868af7094412d906d00ce0cdc01f875707c20f6c2bd904f05b115ee2bd8d9f09160f541ed8433013a10ac8f885a507b64a5c6a2810d1566119c557457b89160f542d283db086610ac2bd809f013a28ec08692971a8944b604f8b06a0db094412d847b091641b49f1457b831606bc0d18da11ad249042bd90a8a0db01946c1c73d1bdd122e6e280651b3511fe39e873b1b8d0cde3658d991b5e0cdc6c1873d1b7e1d1c6da847f0a9e36cc901872c80cf096c12f8753102a019c6db8daf0e8636f431e873d1b7e1d1c6da848b1b6241b431084f922e2147c01b8d6a80cf21bc12d825104be0f6c1ef8dcb1b92368c23d8de700ca019c38e912d06be0d5c87283831be636243ee81bb104e435429892411aea37241ea83db086610ac0d18b2280cf097c128825b10de372c6d1847b1bce19440328e05247a08bc3ee882721aa14c403393e78cb64f9a033cda307c20f6c16c8e0110f23584033811501f202a46a88dc907aa0f6c219810d085629ea9f3c7550e514f7e2fe8728a47b097c70282511b461d5c15682b722f2380280fc7570eaa07ec224863f0c31372e3ab85ab0b4a167c0fd8dcb0896373431f86e927bd37363ab901f1b86459486b8dcca03f112c3ab85ab0eaa16942cf81fb203e1ba430c865d247a4f6e39e8de0a47b459439e8e10a44f38248b28ddaa03f18e431e901f0c8e1d0c6d4501f91121d0c7054dcb8eae4f6c9f393e90d920ab46e5901f209e4f8a80fc7431112407c6f48ded0e8e379491e8df0a03f00143ee882721aa14c43a188890e8e1cf47be80031bf6386491e8e149b974fa43ab87531b86407c36a90451ba6489c6e553e98c8a191c6cf53e78eae1d540fd84490c7e186432d93dea7cb366c9f1c73d1b554f7e9ef93e18e8e1cec6e853dfa7be122c6e353df89164f7639e8dfaa7b74f6c6e28deb22ca1d1c6ea848b1bc94f6e32293db1b9a22243a18e091c1e1d1c6fb923d1c254f6e32286d322ca19bc30e84870c3e370c6ed87471bae4f6691e8de2914b0adc4525133a1621b2c81c8da72266367a30fc6210c3e377a9ebc4db23694ef61ff93bca77f17149df4e69851239a29ead3d515be1a5c56053d58d261a4456153d38bc2106c0ef53d1805e18948b853cf89f2055a994c33d26514f361a886cb22491eb601487aca797015c04050d58ca2435234cc4af00661a62104c03904114f2615886c6a78f1adc5a953c5826614aa9e1c5df1119485690a8b46a63b005498e53c181a60a9296ec3fb25b92dbe3498b6ea77f14942d085f6a51b106c94653bd8ef21da27fbc5c50af23fda82fc5c30bd2417c808467da3f61a8c3ab867ca5670bf49a74801860e0ea44004897912e4aca9ddc3fd211d4ee6178842ca76f0e3c21653b5873a204287ac783248d433613790f51fa91c063d787012199151e38f854686d301641b453618bae4d82956c3b525594a7e0a3929e8a7f105429f52598b8a49623ecc6470fb1458603791608fe3444c3f848af8bb622ba1d1c413074546ce20991b290d7103c43553b38826306210bc62f042d2bf62ba8afca7630fdc3ae529d87da4a729d7c0130012037a090c14502414eb631d8460a757199430c4637898218da9d4c4030ed9) (ReplayFast.packedGroup 6 0x9c3ab8755009a190432686491c0a380439582350d9901360148253049e009c6e48059009a18f431f8e031bb21ce43a2802f1c0a37cc0c385310a9e48348948d88809b00a4129824f004e372402c84630eaa16942d4804d1bb200bc0d38e030e7238140c38531241a20a43d580831132153c0cd8d88834f00bc0148253049e37243ab87550ea6499c389820b068613e46ba81a701061e8c83393d108a637fc25586aa809b00a4129824f1b921d543a9901f0cc6361470240278052009c80f8663009a1d0c3a3873d1bf6146c70a404d8052009c80f8663049e11fc6e840278052093c836804d0052093c01382230fb6385a111c05900521d543a9863d04460d0c11588770f46419c38984f90de508ae1b481a7033635cc6b390890e7a35f2111c7550ea6499a013c04d1bbe009c0c581b1034e066c6eb8d6f1b0e147c8434027809a377c6d8864500b2009c115920c804f20a441387ab10ea020c01388890056352c6ed8d6f0686088a115c531005208ac6c393db0eaa198c1bf8732845714c43aa87a922c63782026c029049e01320c3c75522c501363a1906c8053019c0c3804d045634a40148d9d06ae367c1b48da10ea648ec6d6435786ae36844348da906be1cd46d5435f8eaa0d7a1abc44b0eae16ac2d2859f03f61cec6d586e90c7a1152014c22b030e01340148d9f0b4a11240fd863f0b3e1d5c2d586e91b5621a439a8da8805308ac02680671a52120c6d08357005200ac6a28d69097a461422ac7411b510d5e1158d9900ce34a4087822b030e01346cc80671a52120c6d0901f04ba1d543a984551b4a12ec3a0870b1b5249e4933422f8eaa4bc2115c22f10de1b2c0338187045634ac02688691a761cd43a08d3d1a660d5c1a883770f7634921abc755247e410469888651a7108be0338187045601341178d2f10d234ec3a084831a6508be0338187045634ac026822f1a761cd469e83571a7d0d7e330854b0e510d5e3aa875322ca34e43be83ab208108be43481868457061c434804d04561b2c437818706be194411787dd0712015c3d687570ea6187c1ab87351aaa193c7054357809a08ac365886f06ae015c0c3835f0ca2115c11787dd07121eb441390d50a62127443c872d0cb60e9c91382231aa521e63ab87530006355c327c29f262512763ab86c3020a38421afc04d030e21a43278187009a08ac3ee83890d9621bc1ab8869104e435429880570f5a08bc43c87411aaa0d7c24e48798b5616942cf85a910f2120c6fa822324a921e680f8463009a061c12e83a704160d7c39687350cce484c001449d8446382a1abc22b0d9621bc3ee83890fae419c0268187093a0d5c43488791b6236d489b8dbc90f3187c02b8825005e45c443b9165045e15cc6fb8de5242237d2412cddf0e82375a379c62122750d5e3aa875306ae11c46f686798e82379224ec48304561b2c43787dd07121f5c8338057009a1d5c3a984771b6637543d6822f005e48ac6a68de9095618e414f86aa8457061c3aa875306ae061c026822b0ca2127443a838910f2015c0c3804d0456194443a83890f5a21bc858911d2072191c118835120460ab46ee8d5d1a9602a433c88251b0e01bc3798dd521aa463429880fb212202040158d6e8de71d5c91446799bba1d5c8bc8de0893b187c02b911d0c8e08c41a89023055a08bc33786790e6a1bcc017844120460bb41578057223a191c11881f727961e8c1c490672456127489d46f38eaa37848208ddc8cf31b24707449d8de6214c24e867925f1193e3278dbc90d31d543a98356845701340c3822b0ca31d543a9864f06ae36f2327c7530e8236d491d8dc0898301cc07c446d8f4242c489590d486bf18fc3ab8753067a082c7058d5509821aaa1abc33d24cd08ae02686472072015c88e822b10de21d41c487ad06ae431c8114357a162358c6a9848308e2044c0548df71bd646348b6806f1b1508ae02b911d203e18fc026818704ba019c3ab87550ea608bc115865b1c12120c25d8df70d561d0493c92671c1d08ae80f83570cba08aa1abd01f08e2199a117c6d5244508ae80f9023055a4c6a026c18704ba019c0fd8db71a6a368c1ab822f0892013480f86410cba196c6f38e0506be362423687dd10d23584328822a88db209c8a184831be508be0c3825d00ce34d46ec802f06ae368c6db822b0fba0e24236422b80ae1d5c1158e050c9e08bc11882ad0d9a19746f38da710521eac236422b8eae1d5432d90410d9a0d44156822a86af061c12e80671a6a368c02b8db71c0244743ee838906ae376443cc02f08d90d5e6d180571b6e380488e87dd07121eb46a88045104e192c0fd8449090611c46f98de721ba133c8b68d611b120d5c328c06f005200ac6a891051ae9158e6ba81cf1aa111b608793ca86af368c02b8db707c20f6c16c8e01223a21e43ee8d61071201bc3d68081228e35420c3c18700ce09a20c3c671030d0cde38f8e18830f07ec319865708da41b419b87570eaa407c30c83571baa00bc3aa85630e52061c39545639b3e37bc89e87dd071248142478de486af194445283570fb636b21abc3570e3e158a452c3e107b636fc6d591ff05b2229470846518eaa0f541ed87530e521cac29883510ac6155c6d645639ffa4352236cdcb20da019c0fd8d350c66195c69885631a5219440328d2b07c20f6c1ef86550ca6)) (q (ReplayFast.packedGroup 6 0x34cc40f85031a46465c69d41a78ea6009c03386cf22ca21cc3f9887120ce00bc91586af021621d41c48187830e043c0d34211845635a20d3ca5f0d2e295436082f8830f0f841ed80fb02264f2c04082dd00a6179c6ac410b80ce18740268dd50d3235348b2887110ea419c1c4810b1a6200bc9e881a7030e03ec089808100a6357a0d3c027265237b43a081f51bca35c40e0833b279d061e01383d507b63714219842b021e2942085c04d1baa009c08584911bca061c40f91971ae1061e6f28dc51baa0f541ed859f0b5237b429284330a0610ac5ce410b809a37542cf85a9087a37b40fa8d71030e12442924067809a019c6f48753020a136c3bd8df080cf009c3ab875503f6112c01480671bb237fc91286391aa208ac30c8db70066368c320865d1c020adc085814388f634d2085c10b00ae1f3a033c75721ae019c02681fb1bb618e4108912080cf112c3ab85ab0b4a167c0fd8143034e489c8b2863904561ba46e68e1110d2019a0d3c44b0eae16ac2d2859f03f636e431c86e91b7e152c6e0873b0c9d050e43890670c4211dc23d81430c7204140d384ab005e42ca0a1c0271bea207c3a0851a820b1d5c3a9937c809b01342b2835f028601342b28825009a15942d4859f0a4a050c2298463004e041424b803f030e1d0432287531af6207c40a90b11c2e1dec8b684e123423632082c105028508ce3a08232828701342b2845308c6009c2d2859f0b52376424085251c06140c24b814309760aac2ad8d890a6e2eba25dcdc91c060f541ef8d7506920c845c44481809a15941af42ab807e12020a1c5030c4e159423185a50ea616a40c38d75055620643db84bb0ab6362429b81430df6344225dc03f004e16941ed91a1022a0782082c105009a08ce3a38dce830f009c32b833b0e6218e425d80a6820b1d04026c04d020a19240c387431b8d061e3248105009a061c119425b898a201a0c3c04d030d08ce3a18dd2820b192408286210c3a187c6eb93d91bb50416385804d004e1d543a981050c7a465c129871309f2378c6e98d7f006e45c440e87ab0466124469f423380b24492026c73d10d20134082c2531c2d013639e825b009a094c70c40638eaa198c903404d8e7a114c3ab875504a6041439986450de61ca439585310a9e0d441ba806300ca08cc86a86c510520ab402640639b3a35a46c081f500c643b2379c73d04a6198c6d6865b0e7a21a42298253020a1ccc11983510e5a14c437990d484671cf443482530f160194119909b0de71bcc410478b8de61f5a119c0650e7a21a430f864504a608cc3c5866f10e21bce83386f28f171aec70947339bb235d40fa88150d9642c43c586410cc6196c6d18e0100ca435486e85310e661cb23c5c7550e521cac298837521aa368a082c0270cae0cec0e085fd077a0dd40828dac8e7b096c2298463004e1d542d285a91be6375c6fd864510d237e439e8d730cae17f439490eb0e551cf623187550b52169444c8da100ca07d440a86cb2162437486a85311efa1cb46fb873386a21b041194731807e0cec0df932d02b11c2e6fc835f8c7a0d7a12dc64904b61c2c327c73504a6193a385c54b0c91096e2298e070e3a11fc434825a8de7385c6f181f51afd195e024918e8c9f21a46fc464988a637cc1298e068a971c74827825a88ff381c39a8e1688a7123c23f86330a960d7c2298dd71bf219246b9811d0e72371a324c64d00b207d440a90b10e3e11aa229c54b0e6e11fc2a5848f0e3a18cc1af873f228620848338ddf1b9e114c08e85051af5114e01793d108a6192425583568a97123c23f8633004e0d7c327802f0a96453c6df80031bf6385491291371aae0ae440e810b1b561eac9e5464f88c61d542d285a91bc2195444c81051b39152e3198027229e1a0c24785a90b3e18cc1af852508fe009c6df8dfb1c2a140c33a865317661b442a546499c1637d439b800286bf009c3aa8753232e0d7a2a5c0271bba37dc7048e11005e18948a1882120ce15841558e0f232e35e228fc8fd0d1e236a28dcd77232e382a27fcde1000612bc6ab447f892611fa25dc3e107aa3c2223fc633004e11fc69d8675091e195469987371a7911fe31980270eaa1d4c8cb848f06bf4bb438943578eae1d4c35143439be2094e2fa87530ef5088e3c59357148a079c55a42118e7a1cd46e188691bbd019e39a8e0e809b13fc119402983f618cc32b402786ae088c0148253004e08446f38db3049e3714033804d1bd60d0c8b243578422009c6d9810f00cd08460338029049e094c0fd822b0c7a0d5c108419b80aa066c43b435786ae043c6db4357821e36bc3a18dbc84271d5c36786c31b7508460fd8029045618f4127847f0052094c127806703f608ac31e83570446084c108835f005e380c6c4805501021e8c24ed067226e11dc6f9447f88fe373c3a084771b8d11fe3a1874708ee37e21afc59f0b5211dc2928455005e37247018df306be48bc2b04455a1be0da66e787411b8d0d7e0c591071ac9088e1ab80270052093c12981fb1baa370c6ec822b0c7a088a1abc0270052093c12981fb0c7e407c11586631b8a360c6f3434390ea0e2490d422b8eae1d5422593aa84471d0c6ef41a78eae1d4c98986a3053e12ac69080332455009e013806780ce00a412787db1a7d061e1ea83db0bea10cc398404d8eae48b2013c02904a6) (ReplayFast.packedGroup 6 0x140c50b81a71bfa028450b844b089e131c0d8451f889a113c70b85ac8a371c7c50e44ff83da2302263c55b02f64e8a262c71d097b3fbc81944bb813a125a24ed0a10bd10aae3e28598814302843a982ab0b9205aa241c60b0c0619d2104c2090212043c73b42099c7e043471040a18412028427088f4814308245178a0b0c22180c050848309b61b0435189f5131e49844ba80fb0022007c06c81eb20ae2782050c2090142182c30181e5093a24ca241c6110c161b0c2418e5b021e3dba241c4bd021e36ec15542098c22182c36180a10cd2136c1048a1113f6124c27085dd0d6e23f425d8483097b34e415544bb9cb6120e08781030db62134419888a8413184430184db0d46182c36180a10cd2120c4f5849309c21a3c4708209055639540878f6a84131a3c2258449000234dc7048de91bb6364c08780590d66436c31586dd10420fcc1fb908b0411120e05086110c161b0c26d86030d46120c008801f0be61adc7e7849309c2396c28f80d902123a7a241c5e10c22180c26d86a30c161b0c226844f0bee16b4241800107c21adc70482a30975127604f86748143138405086110c06136c24e86a3097a13144e389e70d1e2734308860b0d861adc7e78e090555131626d81eb11ae236c47e88e107da46dc4508fef264512f64f081eb11e912762e483878ea6113422783868143028424e843a897712ec4fa869712e912ee347869112d11276050848308660f6c155448387aa0aaa050c44b004600640088449092e138423b80a107564f4c03485df2745120617e8fb088ef06e49e9419b83363d3a236c5df0ab5115e20d84c688a70f64219443d883242e21c3c5e10b590dd621091e886d30a1c746435f8c22182c3018615250627bc3478a2a86871124227838686771424191899c85f310840f042ab889a113c2f685f30b59094e18384011fc908b67f7853e8457170c7cf882a843b10840ef42138a7e2812108c6f920bd07d61fd8438836315b450941a78aea24820cdcf5d0a823bc20c3c67b0cfe0b72034c1b900d105ae2f085f682871c44400411d87ee1a442da875e82371b9c9b44105a0c617a2041c43b086601e61ff877a80cf19ec87786a2805300e48b840278b924ef2000c027000246ac03c9197067a019c2388485090e407c1ea83db0ea600a42ab8082805335b46e48d2d1b8a4f843318d9b00524642041c7471c0d019e08d84db004e01e48cb80671ae600048d5833d1b8e407c3208487090a11c46998df31bca04146b2802b00b237d4041861d071221d412a866f0cb61b3c6fb411b80ce1d4c08e407980ce009c000863f0b3e1d4c2d480790cae14a49eb811b023b1dec6fe411b804e000403380790c7e195c2cf85a90a524f5c24291b5097a158c3a9874102171dec70b407980ce0004242807906d2372203cc001090a019c085806700f1042e3a182331bf103ae69e8d330a6a34c203cc0791c05029e7018dc900f31d146f940678906000202acde90a6a000a026c73f1c0900a63d093cd08d90006026800100aa00a40a18de6805300a42498d3080ab0004033804d004e01546ea8de7088218943198079023a21a46b88ded03ea205433a86410ca6195432c8deb1bde367c33b86df03ee1e2203cc04d1b8a0d0c6f280790caa1cfc6f74079809a18cc03380270eae1d540fd86191b66256436886c31bd501560148001136a38046ec802f00ce1894225802707c20f6c0fd8db70d32354402280a701d6179c332852f00f208ac3f8907506a218f408d8531030211dc7018d891be601540b59149226d03ae6e48db71c02368c32582b7110211dc0d88df2814f00040148db7136a38046ec8869014e380c6d18057223a12743eb4001809a00040758dd5136a3772075c00101d6013408581871a623714248822c830f1d5c0c3410b8eae042c0c3c47b21ae34e2085c869009a34c46f684910cf103ae075804d00f619a41a1849681d700040758869136a383c70982530e8237da075c477089600043ab875503f603ac32086190c7a08cc6e387430e1503ae33480670c3a03ac83388710cde1b5410986611ead03ae033861d0eae03ac36a866f10ea0e2408590d71bed042e89b819b0362456a075c44b0eae1d540fd8dbb1b6a197489b86190c7a36f2000c0670c3a1b3c32180010216061c3288db11a5636bc01780eb0cde419c43a838908ee36d43a0881f240a36f401381fb0c7a465c108419b804e370c6e38dcf103e465c6b640eb8c861b3c30e80ea830f01346d9410b809a11ec6d94001821611ec085864300ce1b3c30e81fb000234bc337886f0d96061c6ce822b0c7a11dc4124187856e408a053c0270b4a16a4332852f00f2466c1ba907508ee1572000c10b00ce187401386990336029c69093291a760004833887122c9000601381870ac21cd40008d3d08ae2f7c694418788ee34ca053c61d0d321b3c3578683004e1d4c017916510e221cc43a90670fe60e249158187004e0f841ea82a7043a35540fa8d410676029a0cdc0670c3a1a64085802722ca21c4437887520ce1b2c1c482ab034e34846a4802f033648ac6a182f9055a0adc2f38d4485f3019c341802703f6408c6a2822b210211dc31e84ff1a9e1cdc6aa42aba2ca21c4833810b0c86019c36780270b3e16a49e890ab1a46465c5d984770a49069e8b2887120ce042c01381a708ee))) (q (q (ReplayFast.packedGroup 6 0x62241d0530ada1f4a19bc483066e155c1394483866e10d61ff902e866f182c21a83ff211e180c33a86150e5600a400c84dd2442026c2db85af241215942c185e9066e217c0018fef0906179c819896c8bcf1a4c4a44483a06e26f221ac4dd013616bc0148019090648242b284348b5f00a400c85d50ba6496c50045ab8052006427fc4ff005207a400c459983d2247429f890a8ac707a449b45618d26169a2abc0290ef5152e01483d507b61d4c21f43878936028620a86c101ca1462014c0a10bea00a2126c3e1049900a605085ef070e028430186150bd600a42c287128a3f40d48a840298052147a2a2c6f91d31146e00082a08a270eb485f4509a48a13420ddc3fb037512ee0f481ef122d12861fe902e85f303cc17c444987a60dcc16b44359276252425c895c87db235c0f2891686bf0bcc36c43378e42223a126c0010545084e1e091b6834f19d4904407f87da46da00fc5750ada249a00cc01f0032276a00fc07f1456103c00f81e7202224bc450835f1fde0cda03fc1a7134a079c4978435081e007c03f835f143a16f4457401f834e2694211807f0c16185437882131456100c126835f0e521e0c50e87690e3e166c776870d003d0d7e22585e302ee47c49d042138eb2108c30886030426289c1af86a30f0247fc7e742138de2069c4d28449089e079c49786f9142e172c0a7852c834f069c51586fb03ce24bc21187ef11de069c5159011114e1e5c2848212834f079c49784230fde23bc03f81a70ba2178c50e871f212622cc45a88410f2e122450b82130de216241a14213873a1d343a585650cd2084c4aa44898b7a1bfc80c41a78ea60c4c03f802300221c3480e81a70b9a285c38c815b0dfe14247744435942e053c2a543379dc62872109c44b089212ea00cc6150c06182c308928304260e3419b898b003226941f8807f091210d44aa83ab13760bf419492e30fe91226011801102a60edc4aa444d850e075a21ac449089e1bc437d86ff1456146c50b42138c2a180c30586112506084c51583ff066e262c00c89a500fe008c00886c50d722554817892f02a60e7c76b4213803226942e183371316414c4508fef04250cde4aa8435003226944dd82fd0832182c30a872b07261c8419b83b7125e4d3c0f28a1d11de03cc22b433788660ffc19b443588320d561d5808280330fec4aa83b121c2255421a898b12aa11341d886110c16180c00c8615018e41fc2448a2b06aa026490e826312e2080c941826f05ce1b92244c0c713760fec1d8843307b20f5c4c586110c16180c30a8ae125061b1439589710d721c841738f6c889b0fec47781e5125e0ecc95e443f8ef610e203fc07f125e255409c8355134910d61d8843a86ab24bc0f392bb13b509360f3892e83770e9421a407f889a269403f83b512a9069e30586150e5501fe126813306aa276c03f8397137625540ba81378132071203fc13306aa01fc04d81c480ff069c1aa81d101f615940c588bd0c16112c21f86150892057c0dd817502ee26ec3978a1d0e463dec7258f7700b200bc03f87a30b12285c502813709ce1764237854509422152226c24d0266069c4ed85650282285c1ce844d0892113c28985090ea617342d6852d0ba21bc424490928a97112422787110a371734296451394560c4c30186150892113c38a86fb0a12225c2d785bb0a5a285a284c5090bc6146a284c70d0e4226ea263c6f903810d56477824d0fdd0cee3c182ca866f28ac3018615134a1c5437d83931f2d09360d38589142e050497789a483830fb445141a78266180c30a844903820cdc0d389db07661c542958355142d070609981c1142e09340a089a4849b182c301844b0892093419b41a7871a04cc30586030896185422481a7142e14ac38a824d86760ed412641a79456112c22784af143a180c30a84f90df2492438988a70f2e069c2b4914102ea3e842a08f04895f178c98b4355875a496c0d3433b91de04cc301861508921fbc1d989a50282285c29581c10e290cde0998fdf12a9093604d8675092d0706224844f0b9a149a0d3c9bb0c1618542248a1d0e5e15a43918fb91dbe14247ce401f803e1d4c2268449089e17342898524803f008c0088a1702b6100c0d380230022056c50b844b066e06dc0e093a10ea626ec305844d0c2a113c50e872f0e46093400f89ef0b9e16b2126c60b003211247bb8f0106aa0934796401f943a26ec39186150c161cbc00f83d703bd007e3a9844d089e007c19d84af00061d9c2d6401f8956007a19dcea1091e4c2a00fc011003e037c47f8954866f1d4c4dd860b0c06112c00886150892007c19b8a1d0e5e15a43918f9d203a173c3b389ef000612bc74880d901be045c24b924b0ce90cde22593a2834f112c0d393a31376182c30a8a1d0e5e15a43918fbc834f26ec30586150382160c50e872f0e463e6c1cb92df13b5056620b8380805340741ef83d50002069c014803902b200046cb84491bc6113c6bf852d067505660008d970382374c18f8583066d00e61a681c1068d00a601484f9004600442248de30a1205546bf402980020f541ef8023002200a40ac899d02aa0d32014c4491bc600046cb80390c4e113c29684c70626416401444c7804600440a943378c1618543948337133d05660008d9700460044189832302b235fa0d3c4491bc6113c05085251bfa) (ReplayFast.packedGroup 6 0x113409c86ab1d7921be0fd8f2490d725dc39c89630b860bf437d853c8507184c302800f003a0a0c39e83231da20a1c22686ab092b037c730444d83d2137c41242838c0a185c38a902b07ca184c14186a51ecd0a0e30286170e2a07f40ff8283050e3a8c08882d71dd60c6c09c8935121e24240e8841110124b5a18ec605001e008430b81fb003a035c46588c711860edc87388bf0e2a207409c8e631d7e0a1c76641a3801e00740d180d7118623e441588ab0f36170c46388cb0c26181430b81fb26b61a949978321103a0c72190cf171e860a1c74141a38c26181400780210c2e07ec0d1831f26b60264352932f02a63e3c78b8f431daa1ce41918287121a3a0c0f4811121b2268218fc6130c0a185c4a0895b0e2a1bec3528f8e834718340fe86170402068c9ad894102b30e7c1c98901128605648a68382863b3d9c78e831d0899068e30986050c2e1a94997809b001e00840a981a3092a0c7a0d1c1fb0346243418e83211e390c7e0fd8edd063e06bc486431f9daa3b8418f8ebc90d307f40fd923490cb40ac1fd800f003a03ec06b86050c2e1c54432886b10d204344258e9890d7184c30286a490d3181430b8715001e007407d80d710d1219630286170e2a003c00e80fb01ae184c352886510d339dc7b380bd0e85219630986050d4a185c38a810d05e61d0c74c485583fe08041fe83e29097269c37d8a2c904b268437d8a28903b23e437d88ca90331a84202939e9003106c3f9c3ff20551fc60a0890c8fdf07a40f389d68fbb1f740d281ad035e38aa3eec7dd1c92068c71647dd83560684769418d8fba06340ca81a11d7506363ee8e2d031a38c23eec1a5035a066471447db9fc242d23ebc1e713c51f3e0f388d28f8b178400b801d219e077c21080f88f7707940f589128f6f26544ee935d13851eb60af813e8f570bbc17a89728f5327744bf82ed01f6184c3068017003a03e436389c901ca3aa23d1c09924e105660fe820102b11e2e309801d09be12a23c4c42113210e561ca8391071e244a1cac90d072a26523a1c9610df625da39ec90d0df624d239cc96102722412399c9410e631bec4ad472f93521bfc50c47198df2266a1c5c1750e520e2a385c2fd26ed1c26049820d04c505c638881708e0f1c8455347018e023dfc39b8f8e8e031ce439f8fae8de74f545348a730d1e29d2108c57104210b7616e91130cad1ba613289388027004c00480d884a3106c8e5406b84a201aa372c5bb0f691b7e2108e848dbb108407981da8d870f9c9da46b385c642d20e9c56703a51a6637f850c866f09dc19b467f84ee41e419bc2d720520cdc150467b8a52483c29246798bc2204a14ec6c10c35001e2f08e85000e077a14bc297053a0f8a045c0950116009232dc0a90086001a31bc7112605057632d90690cf605720bcc5df113d05be0b7817901a10046023863708c218ec3b640078022001a33bc01125191996008927e830700440c146638022212a32bc011250d194e00891888ca30044905464f802247e2325c01120f9192600887088c8700447e84641802243a231fc01121a118f6008870682bb00440ae461980221862012c011004918563bd82ca8c1716ec380422d845a2282301c7550b4a16a444c82548b571d542cf87530b521c54356863b0a4d096632c825900d516660008d8e8aaf00046948d271a7234dc15b86d105122f3227fc02d112112ee25d86c10d6e311a25dcc3b0d72341a257c7550caa1ca2227c4ed0af21492225c011054e0a8c054900a87db0fe4062904286870f741e9834481a3004406580d0866f004431c920a8053107c0ba83a9225d007e178881080331c7c4354011805200440f780188023007c19b80110896113c25789d50052006430586150e521e0c2b6938a866f0044225844f003e12bc4ea89cd005200642b2858903a6274212dc0f323d9074e38f81b18bb6139c2d885e910be3fbc423876f04b6150a0d3c6f90b7622ba00fc1a7003e00440f583ec834f007c00888d703ce2302034c0f3084241e2028c42103a5008e2f182f8803f138400c84bb0023007c01480190bae004200fc4ff00a247fc07990fc8023007c02884ff0aae00a400c934d24b6008c3bd806910be17a42b281b106861d8c089801080d318f47f785aa803f155c01480190b3222e441d85e90052006400f85e323e20cda011c05107fa423c30586030046106c22b9127205e10cc03481bd034d18f602883fd005200640f4890b205e24fa008c0510c0600448d482a5076e0ecc11045ab9faa16aa313c56d0bd116ae29f8a0a89ff00a400c85ab09fd187e1d290948c23175c7ea45ef9d5e4e5c7b745e7883241322d5c41b00a20ff4014801908660edc2f345639fae3ce415b8f708aaf00a42db80188a97127481b4337889615942ab405180a20cdc2d54051866e00a400c81e9120e24cc48e8563066e00a400c85b703d224742a589070bde218441784dd12321a4c02845ef866e00a400c81e9124224742ea916e8ac700640f489330b6e158c80b8691115220c426e80511231152e01480190baa0cdc2a585cd203a178c35b801f124e17a485085928bd7106c0414557a746007a19bc3370aae00a400c85e783da23120d8c571036116be20a90cc8aaf106c1db8337005200647f3843307fe496c2ab88fd119a23a437d85d30ada417a2abc02903da)) (q (ReplayFast.packedGroup 6 0x185c38a8153080e0d9c7fb8395063e11346bd841f205505ae2818039084605ac28391f10729141e141803908024694123c423048d05ae28382830a0600e40b583678c0a003c01086170e2a054c7fb831f06cd141e28184230fae24d2141c38d0a0600e42118605001e008430b81e703d647c449a890f117e170c20580231212091c1dd81550e26247c14186f90e660b8c0e04503807216042ef84230c1a185c37381770e5615742ce877d0bed0d9e2268ed8850708040fd915c84c3480416c416b8b860fac0ff820103f610041a383450de204cc3ae88ab0f36141c15040398072185c306872903fa08040b5838d25fd05ae0b581e70dce24d20b5c16b03ce1b9c491416b881e0fac0ff81fb03ce204477188b31fe220ac808868303d61b9c39e88bf1fc60ac448282e3121100e601c838d03ce0e5c48787190f46250a01cc40f00723b8c4d8834113f900e645d879d11663fc420781e707d6108c216803904c20a0c2e283670b0e05aa1b3c721121d0a0e0f587390562108c808828303f607fc41586831fc60aea01cc3eb081e22ec3ce842d0bc222cc7f881eb03ce185c30687290846184c30281fd040207ec1b3850303be0f3c21085f10b8e171438986cd0f161e243b0856300720c7a3c5c82b0d064e7c15d4761943e1e245068a190d8215a47da45c78bc2077c1ed85c70e871df492c45f1926a242441582e30d064e7c48245c78bc222cc7f880210c2e13dc39c878b0b59140e4598ff10c2e18343948017004206242e385030b1605aa281cf9b0c0a003c30b85c521f217c438987391eee3e147cb87a30a0625322e3c021002e06244598ff10c2618140fd81bd02d617142e3873905621a8c15d811305491ce647c84cd11c505ae3be816a86cf22d43ff88b31fe2005c01090cf1d163a140af81890e724e7c341882b137e1e241b38857056a26a44ad83b51d611ce636f84230575091e3be82468e67079c482473183de268238cc1eb119d1ba63f781ef12551aae2b787230e991a964b782e3130d15160fe81ff08420c7229ec5d70ee9125613786b906b5113622687f1123d113609d813913350e6e1cd87ab118e0bc4478439b91a627741798964872b0e544c989ab0736243a15dc2bb12be25fc178898c85770aec4b282eb12e50aee17182e713b90ade35785ef05760adc75243ed8f860b42085c41b0215068e17e85ae82b30fbc13791b2821705643a983d5087e042c0d1860502b21d4c30986a507da136c29e43ed8c0a185c3a987151c1636e442582f309c22072085c1a30c0a185c0ac87530e2a184c4bb874302161a944b98e0b0d1e136c4b3410b8346181430b81590ea61c543a1810a83473f9c1f681a284c31c844df41a382b20f54306861704c211340d188c308660e94395894312ae1c841798dbe889b0ec49ad42618d560ec449c41a382b20f5421c875309c21dea0acc7f30c0a185c0ac81a304c240ac1fd84950e2a003c0fd801d089a1cf42a28691109515162a281e510de23e224ac1a3092a40ac1fd86e904c20564302861703861c5438c831f090e14aa397c1ed05951c6630286170e2a003c0fd801d089b113408b80d684c307fc100826107f60f8a130c495034605640ff820104c20f8a374c00f004206fc0a94261886225cc30286170e2a1d0c7b986d51f92098449c44958346125424986ab83fa07ec3744495892a10ca2a2c1e9145114f629e8a2d0d2627da29ec6970d2227c224ac1a302b20fec24a869112ae1a4430b935b265e003c0fd801d1096113404e80d6892b256c249935a889b1134146828b1e25113673682891cf5068e0ac81a3092a10ec1fd844d0e66181430b81fb0e2a24e47b982891e491136302800f0042185c0fd886921ce1c5422687430e7a14f476082891da114f629e8289034238da29ec1a11c8d11360fd8f731e4a11347754495834610e2226c2890e71068e0ac81ff0402068c1f143ed8c1a181433a431f8e5e0a0e37d8718834710c4938895b12721a444ab4159a0560fec43281a3050610c4938831f24e2250430681fd0c2e08040ac428387f60f941418869128221a4398843b075a21a44ad89430b861d844508fef0682252a141c3fb05060084007815308760e341f2801707da0eac29e854510d6113449a873d121e170c3b082fd114e1fe48e7891f048e06249e9444d8c26181435281390c0a185c38a800f003a3b84764881d089a0a1c24a45458c0a185c38a8021001e054c3098017003a232c4d4896127a6137c0c486ab01be265c7fb80c50a8a266a29ec021001e054c309860503f60074439853d1196258426f86ab01be265c0628e6a90e707ec30286170e2a1cf4792453d8c0a185c38a81fb02723afc75e881d089a21f21f6c3fb1282256c49c88c307da240218ec0f305ad0a0e21d838d07f60f9430286170e2a0c741d5853d0506184c30286a51fa514f64d0892b104a28a44db81390b860bf429e431d90ea2542141c1e90e79068e81583fb10ca0f940d1831d050621cc49c809b10ea24044ad895107db04e42e186fb07da137c4a3487583d22402439c09b07f610c4309860d0c0a24340f489a10562137c4cc89790d9a1aac3608fce850740ac1fd886507ca068c218831d071a003c01080990756439c141890d03d22684437c11521b10a0e30286170e2a40ac1f2861303f621ac141886f0e7a) (q (ReplayFast.packedGroup 6 0xe5413781e12792272407182e120064bda00bc01d001e005c010810b07fa07ec0ff82a3071612fc993402183fa07ec31b89130dd6477c4eb8283135618dc48983b5132a0bf44f183b5132a0e347d88743139d005e00b85030215005e007801d09c2278c1fc854512fe171c3d183b5071a0ebc4ca93511355003e007801d0846008406c803903de171c51485450f460ed42e18153104a0e340e082e3002d036639c83eb0042079c06c8545083e47c4100873312120b8c12340d9803a00842a2873909c207bc1f58423136e261c35287210b8e1e8c1c683b50e6242d417e92af101900860f5842301b20aba007c00f0216098419182830042035c0f84323801e042c07d80208507477c46989d70dce1eea130c10b0d89008620788d3082a15144bf400f803a098439c82810812183430281fd001e008430b859d1fce0ff421983ab21ce1c5400b872b1ad636f42cc8d991b7e0c8c1ae899284c3103c39c828304c210544bf4283803a103c14186e70d8b103c20989aa889b1bec7b8428393ae171c8ef82830f4610441d789aa803b1b144a286e9003a24e41f487190ea6035c4618545127a09bc4ab83952056113420186e723d225044a19343129d1c6637486c50072251200ec6c5128a007437446c58c26183408582810836167400b936712ae1b1449e86b91b75140e1fe85028dd31c6437489510f5607b446147ab82260e2a374c6e9128a106c2ce85a503c10e2e0ff81fb1046042a100c60d03fa185c100841f23d20e2a3d4c6910b6a3fd2170c53f12fe07f40ff80f305c11e4613792f68e5316d43e987ae848f248c30681fd0c2e0804394824710211e2e92488a11fde42da0f8c03903e11e261ce81c08ec310842f8473da346012429546cd8b9e1db223ec71f1dc615bc23e4665842a1992363c045213d1a8e05a81188cff1d8c88d46538b7a05042864555875a1cb2017c02f0aa91076006800903110c3e09981d68483107413b82d704821d4c202830f2682190a187c4050ea6107413b830f0cfd151e2ed85468c6f07943e7429780020a5a0b8c57d02e1187e2e6863689130504244450787224aca01ac5a1006905e62bc817889ff105c30f444f8b8a113a0a1c40302850d5e316835686370f6418d4429800236421a9c0011b290b0e1618352844f07dc113436d883a0db2213c5dd23790e8e2ed83a2869f0e641a743e587861e42196c00106590afe20882be86cf105497e42178c5a085a19ac00106690c6e1f08652802f109c39c801685670e4c2b142af91a600e40f788ea84c3171c3dd85450072234a00bc017084e098428182af085223240f2893d205e2422157d36702a509860fe81ff079e0ff4130815392fe07bc01c8986802f109c0fe81fb06ce141c00b84ff13ba1ce428189e307ca10042e181530d460a9405a80d313861edc34788a111563ccc790879b055e0acc0eb831b10051a8e39c89e313ba184c30286830d4620ac4508fef09be18444eb44ff85d613fc00ec7390071005e28382ad0c2618340fe8017003a03e436682b68a0f0d9c39e82ad0d8e277428388d28e7b0d9c39e87390a051cf6202877c8e7307fc10083950be108b611690248e332514374c1ef12a10d9e1fe939f0d060d9c28186e9105622847f7871905da07944ab902f12611c6629f88dc856f0adc75b82b51e6d1ba647c82ed14591b1e17482eb11e117c63a99380885307f490085e6884f24e408589650e66042c4b28427085217c44af93950f460ebc1da896103fa258c17e86130c1a185c4b5872b0d9a1c8429f86c11e6a22ec15788088be3042c4b2854503d6231a2b1c2fd027d140e309860503fe07ec1509233273d13fe0f78a22872b0e5406c84e123c10e561ca83cf06ce03642e385c920d21a0c2a286130c1a185c36384ff13ba25fc4e4841f0d761cac24689aa89ff079c498890905d6140a226c94503ce24021cac0d90c26183430b83950a8a107c39586c51eea3dbc27f844d12ad13fe1ca80d901ae1514309860d0d8a3dbc30b841f0e563dd40fe8f2b03f63c5404c8e47005a224477b81d909fd0e5606c8367072a25144ab82eb0a8a24f21cac0d701b20d9c3d18099075e15140fe81fb04ce1834309861703f61b1c1ca848f08f21cac27f8f231cb63f6c7db8fa5005a42ea27fc1fd056e17c21cac6130c1a1b1c30b81d90e5613fc1ca85f105d6158a2f8c98d0d6e260a27fc1fd03f63c8c79b8e5b1e1613fc7ed4115822a433a2e3c6e90fde244a2cec8550215158e3608a0681b3035c1b388d301b223c42b1840f07d6035c210841f1192233c1cb87db2019158e06b836711a60fac06c87cf03de22fc47591e90dce2394467831f872e204206bc31f01ae07c688480fb03e2477a283c2f505da25fa281c931222e246a226c7210d7225ea203c33f07750e6e201925e81b3003c00e840701b20e6a1cac9dd0d7225fa06bc0d70729101e0ff81fb072a0e6c20282a0872b07fc0fd83ff0542042a18fc31f06cf1d4c400431f863e17d407d87c501ae07940f5920113ba272448986b7036e3a7c0e78ee6863f17242f085f70ef24d9c0f587a881af03ec007801d01ae036640c80d882a7054c4ca428392fe15148ef4247871a0e0a0a9c7310073140c01c828302a6091c302800f0042185c0fd8155252905ae20f90c082a705ac14185030072108c302800f0042) (ReplayFast.packedGroup 6 0x196e34784b68c9b1ae434782ed21461b641e283c11ff5188e0f2821a8b1f121429245498d1e16fc109d145105a20c47f788a9042640022a2c6bd0ede193426844d9888a1362287cc0323ce341226cc21b03ca2d62263c5d5169912c61fb87a888973fc45d6444583da086a1e6c2ef26210f1e2dd84c6851b1bec3c44287860e01c2122d1c7048a01d4893421b879a0a1c559821b152a0f9c1468ad70bc21b9c552840f071e1c8422288b511761ffc3ce885724a2057c10e8a828437086c3a9828715660f3414683eb0bc21b9c552840f072e1c8456b8445116a22ec3ff879d064649445378a831fd2108417d926884372b6414683cd0b861b9c55283c7152a086c563444388421b7c0ef844182da07ea1e3c28715660a341e686e7154a1cb41cb8721050e0a343be8f9b076a2962195c0c523b90a361438ab303ce290a143c3cd04a22b64143828d25de2a52146c3cd204a22843fd93d30dce057c552841308810a1e56c83f90b86290c1e38a6f08862a5409c839f204a1bec72988a711560bf43fc879b154a0cac0eb8a59040602d4146828707560c8483d8f46888f3b3c0e78e7c878f290c20d83fd15ae10cc1c68443152a04e48128e5311420f1c7f78445a0022b1a221c41b1fce29621e6cad5088a0f345418ad5083207a4521902d152a110c56c82e1154a423c0ba83ad07a23a0452c444383d2290c1ff8442879b2b541e6844583de2aca1e6cad50bae07a4521841b205a2a541f88ad7079a29bc1fe8443a05e29621e6c6b904de0b9c2d7801d05fa038c8f68aa4827b04f434c4395825601d40c441d581c647aa05bc0b70b6e111c22281ef03da110c46a91f703aa0e544598981083e40dc1e689ae8887106c1cac0b703da16dc223844523ee0e5422188b323d240dc47389b304b6188a221c395016e111c22291f7116640dc0f4891123e224921cac0b70b6e15b41ca41d5888e111405b91f71092175c0f481ef122a1b74011825b02be274c2c789ac816f02dc0ea89d90886079c4964443816e196c22580b708860ebc4a94443816e110c4dc444b816e254c05b84431372112c4768099016e07544ec8175083e47a40e585451435112e05b81d503d62762221c0b703aa27641cb8721212622d445d905b0f3a07ac47684431312008c36e8a1b02be1522221c0b703aa27641f5925114491106390901283ab02dc0ea84b11259075633180b703aa27b42e0844109b2286a220c0b703aa27b42e0856f0729075605b8a030886075450d8a250e3e15bc81983950246112a0eac0b71406198c2878a150882106c01184d90bc6115c0ef92d313120754076817f004a1b04068845f0d923a22331c0b711da198c0f2892c8cc702dc258c6c5016e289438f8a03096218de41c90328a1f02dc287892d027616f422084470c6e20fc2b9850a89b302dc221844508ae008c0718a031312177436084d88c6f02dc22384450cc5143e20d80b70a1e40b44d1450f8b7a02dc37f850f107e18dc362d25b1435143e22084470282143a352c139073e406a32bc41b0bc6195c22b41e38bc607c40f146778152071c952803b0049198e403865b8bba280a32bc21f03bd140e2ea84b889b3140c41b84d88c9f4a7c32481fd03b5192607886488c9747b431e864981da0092321c42103f6076a31ec0f123c518de22384450bb6201a1cac447088611142ed83948c4726141e689fe8c3317243bc85f68c2f0704012845f0a4d184e38890268b3b4a7445943cd888e11141e6459986b61f822a2c5650b3902de27080b70846151446f85dd0b31181622d91f48b3b103c22384430e3e3b8c2ed93008a8b07ac05b422b8f6a151205bc60504a202dc27088fb0882111426d859d04562362306c4150a310f3629f85dd0799181605b84e111a912c62ee8443088a1adc26840b789b602dc12884b08b2316142fb44b1888611144e289cb13be177435b859109a102de2208443088a02dc4f289c5139612c44ef40b7888e110c22286050c1a27e44f985dd0d6e13442e180b68c1b1104221844521b2038c2e080bf096620b441a85dd09a512c62df868f0d6e17742588e8f09a118162208445141e27a41158a088a93111c221871f0a91171e35b85188b3b138447945998886111446f88d511e64c8c35b86228b2320dc2e085028b1f111c22187270a9115164598ee28a87026c0e3422b8d1e08aa1cac7b510920e52017c62b005d148e0fd81e2808b01140124503888a111c3da444b8b22163c1cac71f0a850e2e2e4876c86bb010c9b1815486470fa49dc42e18b6a148c81b42bb882e3a048ed823507ba1c749af82d8855f05d48f681c501da03c40e0419184de0b940c842838a7214d477c426181e60b6a123d03d2001090677c8eff0a6a3bea08bc1170ed5003e0078240843f003c32d408b801e022a0b7c00f02dd0576007815c800f003c0034201801e112a068c00f01a107fe00786768307003c0c141fd801e198a0fdc00f0cad07c6007864e8383003c3254153801e1922085c00f0c850366007863c81af003c30c4025801e009201cc297043d00860e78e70803b105480340178f0a3daa007c01d001e005c06b87390216259446983f500421e8c1d783b51356265401c89d70a8a25fc13785d7236500e639c810b01ae1384469402181ae1ce408588d312ca184c30685c7056217844bf82bb13ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335a43bcabb0d2e29aa43ac2f524320bbc5e6487387e22f4a437cf831f4d21b635b8a7e90d741c487f45ef856e17ba3b3c3b704d11b1e006820d04951a7613b83fd0d8d03f63b3869d01f90cd619a82a08aeb15d457648698836496c8f88865877a10ca42ac601209520662e684ed23ea149409287631031214e105834290a30ff42f1845725a6077c0bf800b0c820802363d0570d8e0a8a0f1c01b001a4dec0f1484b839a461424b404180824eb2424c27707fa3a6c82b47f38bfa460a31fc41907fa43f421e87f32092411489c863e8fe7106413b930721fa00543f9483f854e18e415044f389e64dc495080d682e317340b848378816103453c482585ea0ba45bf44d38baa126c269476184ee1d82411c45b092d20769188a4102722a4a40cc2a7054a01243204813815e12a2404c571184d200660c8393181d1fbe6708c690df231823edd2890541092e188860904951f5e2b885751481143637c850c8fa7103c3e1c4152765148e21085228f6f15d42b88b4a8f2b12a430786070e551e3e1ec92d30c8107ee2f1842103c2077c0bf81fa8d7b447c7a244118a7e2aba13ac38716a108a624d8aa0840b01cc0124031a3e2178c0188421102647a40f081df01ea05fc0f881ed0bca088c85f83fd04ee07a451c8a3f04520ef419a82051fc508a61fe827704020834102c683054202d406a8a3d0e1e40ec4164031a3e2178c35e803124b60ff420d81df1fce10cc0af838d03da07a451b8a39146a0bf420880b78e4243cc81b403183da4d5c35e82810b064d5c0f791f1153a40dc45a87ff11661fdc3df85d70e42234453d85b723d210240bb878f038e072c099838d076a2a341f882fd23660c940eb832906c609d431480310452081405b478f813e4d5a3a8c6c10f2a14fa35ed38524b607b40f48a3089b30f3439983ff04361de43a8844509b21e3c35e47ab87fe423a3c7d1cd176d1d461e687330ef2086c0f687db09b31ccc1e6877909b10d0e1a1890306951ce61059021054a1d8c94447338f1e086c39981eb19a6136c67286e7192e332424d84130b8e028407186df18511cce0f581e5166d1c6637f8750872b0e5416b46bd980634148f38c448cc741841f3840d04de4d1c9c4413d8ae604f2311d1fb0d4d0a4e06086930525143e35d9110889b1a7c34e80d688831aec42643cd843611341e68441180e0bcc68e444188820f34226862304360ff43998c4905da3472220c6bd079b086c311844d0a1e198c1e687ef08321fc41db91cd07a20f4c2208235238111063f784190fe20edc816810f0e32024c86c844127a51c66396873905e632ec3d48719190d1ce63968be50e722f6438cc3931c950f361e681eb17da1f5c3e18cd28deb1c8464b43cd879a1c62331c50f089a188c10d866307fa423c3db91cd0f9e0434087841907fa473485f91bb04ee423c39685e121b24f4c95186f501ea06d471281fd01aa011c3e9852b0f5639723f9d04906211ede22686230cc6086c25087b68f531c8465d46638f52170c331850f04ee1134311821b0dce1b7c3eb8c9719a604346648341116620bc7f89145204a1a0c94c8c628cc7086c331844c8fe32da41798bb88fdf1fbc62382f317911fbe17682e518091f6e1fe902f176d1f3e3908b928f6f2dec1768bb88a97175c2a5471997920ba45f646638cc630a417a8c468cc70ba41768ce4889b198c2268719180e188c68e86e7197a342420990f10d26136c67d4733a39a2eea398d33f22f645f432c85e68e331134311871909422eea38cc44d0d7b086c0f58ce68cc711342228d1a889b143c26d821b089a037435487cf0e32198c73b444d8a1e1edc39984190c46046c37383fd04ee46ec25087d30d7a32ec643872108991af6311850f0f6e1ccc1fe8277237612843e993d3217e06d420c85e10dea4a8c08d90d901ea07f4373821b0d7a1cc23e9c0db26551cc63d586ad1c863dc408487310a922ea2399c50f09b61edc311821b0e66311c67c886d180a12845dc47338a1e1edc20d862302361b9c2e1821b0fa61c64354866300061ccc3b287308fa7143c3db862321b2038c10d84a116f619345d147b7843607ac311850f0f6e1f4c3ebc5e108421b9c0f081df192e03d40fe8cd3068222cc7f89011204a13343788c6319b6161c42c47d38c46143c3db821b199202fc2df85e108421b9c0f081df0236325c07a81fd19a61c842ee849b068222cc7f887b51cfa3dd480884cd09ca010c2f985f50de214a466d47cf980a33e49308d068f8b0fe42e1868f252646da3e1d26119911eee1cb92508f6f1df436484bb1edd143e311878f0846143c20c84451a0a40b46429361204a22847f78341197205d41d682bb176d05360a681c88f571bec37c8c7c8f1f1e3c3d4c1eb04351e8e29f8d048a1f086c3c78445188a143c20d83f90b86311431183fd211e10cc8168cb9071a321439082fd20a64abc450478f843607b467144a389461ba2362c6c50dd11e261708c1c8e731c845f247338e42122a398c72119451c6605f80bd17e9198e347869117e9188e331862316b917ee43d8718816f02dc2fd4135816e04d2113c0b7044d1c6605b88508dd302dc42946c5816e1e3a237c0b708dd1af622d852a8d33038c0af90ce8cc7136426d8623168616fc10d8b5b0d1e02fc41588a9106245145a6436f88320ff413b836f217d) (ReplayFast.packedGroup 6 0x3fbc3f28359164e176c38f87730ede0f243578aeb05264db457d46c58f8a2c2a25ec71f107a228425e8a3e8d330f342ed90d901c6236c5a986c50cc740cc41c884c88e716e438f84728c9b177c2bf86188a1b139c28644d58a3e3b8a147c26f05c647920c8d2d122a1030604280c1051e2cc40c88b4707d60ac4584840d05d6178459f86bb05a64c8c59288bb083e18f426a879d03be09b4928817d073a042c5749021162d0a3e042828f064a28ec59d8b33070e1adc2ee8b070dbe038c30d884d08261e6459188b723e2164c39944b787f2176c960428f810a0c94147864d096e108446344b7881e12dc35b87648c9b0bac20686b905a612dc20f8a39070e2c9a25bce8501c6186c3b243c58e5a3db2169c39725aa22ec3ce88b70fda22d43ff872124a20f141e192f70d320d92155c8410911080e5238b0124c22d42060c08501822cec101828f83d6291a101c2b116022c441378b3b081a0aac1f48b47242a17045a8853f0bba1b0445988bb003a1efc83087870f3a038c0eb828f05f61acc74581330cc6080c1c683451641030627080c1166206460f58a3c818313843268af714761a4c06082d303222c1a169c6df1666038c24d85dd0d6e170416984b68c9b193436f80e3081e17e43b2c1eb147d19363268a3311b22bd2326c8cf0d261b2446580dd11861ae473c44d585622c248f8841f16863a142ed88a2866b16e4115432589c20212155c2ab111e2cea155c2eb05ce2bda14bc2d109ce0aaa095c413084d021604284e281ff16fc347864d01fe1d92042c12b08ce0ff45af8b45010a106413b90bf071a17045a7849b09aa2d8434783f9107a229c45487f91062451405a81cf20ae0cd41508b1f04060c9414b44d596be177435b87e7116e1e6426a80e3001e093a042c12b08ce2d145a7849b16be2c3c5a783fd0d92105435d80fb0846146407181f308ae1f245ac87a50e3e2bc4042809d20ca1cb472c47df8e420e4c46b82fd0fbd119e5af8b4515fe1a4c2338a4501820bcc5a786b721e21b641e483c11109119e2338b5f168a2bfc34985c1018a2d3c8a2882d1fde1f9e35b859300462d62233caff16be2c3c5a286930b820fd406291570fce202c462412b91a6237c470827716722d7c5a2842101e61b7416b8b4f00ea103c80088b31fe2119c22e812b0be1238659c8b5f161e0bac3c188c891bf2ce45af8b4515fe1a4c1789117169d237638f8b0c91b71c7c5ae422b89ce08aa46cc38715f51e4e3c9880c91af0fc48d948d5872a17c2469c33b1489233e17882f514650cce199932a919b0bd457348cb960e445c58548c98d921ae47b748c7960e07ac51a48c5a28a2d3a461c0bf018a28ca306c49b0c1911ae335846a84eb09d458846c5a78e2d8a233cb5f16c201fc59c446588ca119c36248af8d6e21d638f88268a130d640b08508903309f401247eb82c21c9c7f947b790ea485a166c2a3059a1db228dc40104ee146c7f445098e4e41ca21ec49b0d6e1424819424f81e6106c1fe8277217e43f421e82b720924114328824f0fd50ade079930d0db908660f48219056e008c0f68a3c88bb41e4085840520920cda10cc1e90432178c15b842103c2038c8f8845d093607b451c87b7148d11760f4821908b91ede20985c688bb07b451f409788ba025c339849685770eac15d42198bc60be415b41858cbe03840bf8185080a412410c406b80d60462192c2fb064912c635d82e7096115861fa80c50d261edc3f39156856f158415b81e916110ade2b082b7006207a451e8af923ce2cfa15bc5d70ac20adc20d85e325a6077c22b817f01c619240f488af07fe2d1c2db8611116e22e43f6883b0f2217a457c8565269a042c8b78819168122be15b856103d22cfc5a4853f11663fc420d9025162e3f9c57445618ac20adc45791f108ae038c0f48b051616230620985f8915f07a458847b78b6620ec40591928ac30adc46081e90bae0adc22b80e30b660a743db8031115e15840f68a468f6f175c15b845701c6106c2f181df02fe4b4c1ff864916a2184445b88b90fda20ec3c885e915f615949a6810b0f6e206622d8818918307a422b80e30bae0a745a88b5307f24b0245fc77b269922f60f68a36915f07b4519487b83ae11449e248278bae12743b7481b882a4ada374c8270dd11b1e40d86e88d0303b40ff46418d0212a213dd3af02310866085844d054e0a9413d86410432035a340c68107c518162e686048cb70024363429d882a0a7205bc413016d0a4e17982928c7316fc32d40398c7200e243ac87b01f621d2352c3f10d49229620090468f230b9c3c8406d84ee01b201ac5a900690cd685f827708320ff419a41b18ace06c2355c3990d550b7621082dc9147038c00e489f8806054c3b448978d1e4e32275c4eb0f69224613c827b095116c62d985b11681223e1718b0087db09bc1f6488b818a299a444cb13107a2c423e1c6bb0d261f0a01ec03d02311ace1f486b2856f07bc15b43ed87ea0bf41f642b7a3e20ada435c4150d8212743ba47c385ce1b6215bc1e90bae1f0c2f28b31160e2c8c59985b30d8240dc2a5849b0a3222dc2b2930501c61e6427685e309a207840ee8463079e21ac2ac911f0f062cec15b8fa30d061a3c8028b3c832306445994881a60a17a243ecacb0d7229fa43dc87b185a0bcc5e3487b85da0b945f848798d72)) (q (ReplayFast.packedGroup 6 0x123420683eb17fe400445d879d217a0e3402e80e783ce2bfa02ec41f23da05d48f480e318061d4411292d90d862f6a00fc711261d00760f382f107d6108c00b801d01e6008c17c86dd0ba2007c207805d02e605b4068816301ce22ec3ce928f085904de20192e481cf4c8c3e2407da21e1ff4261405d85e2108c5958b5925221f2200fc6dd02be0be42e8802301e6108c1f591ed16b22d3c2079001116a22ec82d879d085a0c0407991ed0c09007600f83eb026e1b240be801d059a100c35c81451106108c00b85cf05e21e0c83486830db1007620783eb084603ec9c7837b013205143f0801d0bba4e4200ec6b904de0bc41f58fd5003a22dc3f682c703ee017403e82c318b101f6178826f0d7200741f5838f195a039c2d782ff062a0c641f28317018601f4148417d85e242f44068fef0b3a05167f782f1092a4c8c656413785e22c3c5958495101a1eea00fc3eb02fa47b420f863d02ea03b400f83a901fe04dc143401f8e1a17448f680e323e2007c212814507063f546224145916e22ec3f6879d028a1e4460a4383873a18d200fc2f1217a20343f4801f0f223112148ce571c6a47cc717417d8846005c2e782f107d62c3c20f863d23e2103413793610d721b245a78b590b5e3f5400e82fb116622d445b88bb01c6039c82d87ed0f3a07840ed82c7085a168c0af817d044a0e34068838300ee0a44180c78310b6475c5ab4291a0c224a41788b1f06020bfc1f28291062a030c34186870d1a130c232910f1e3118d695c8c148c0b0e7458f45bf884612ac0f38016830f18d40c386a68b3b4c8c61e448d85d60b8c60442038fee1e1c1368202889700940e08604863f03b404c80ff0389019e04c83af055d005e042806719fa332c13a801708ba30dc17587811191005e6658cfd17ee1aa494082f1002d09d60338ccb19fa021418f845d186e0fac13a8ca519e61f9c991427588ba30dc35c83eb05d61c3420f91ed04ea17440718cf304da3f543a885f111760894186879d0c9642d45d2838d0e110c7e67e8bf707d20bc4225837504b633dc18f8ca48897103c5fb82f107d230dc13786b904ea32941ad880d089633cc99185dd116e00743f682c3058d09d638691ed0ba2228a033c08504ea019c6748ceb07f246dc4508fef25d24b04615837504b6338c1ac8c9880cf09d43c0808500ce123468f85bf06ea096c22e8d19197e4a042ce8358891b123422ec27708b912363549281091a16fc44b88a11fde4c8c7b582f117fd123660582f1222e3432033c08500ce1e945de432b88563e52033c2750f020cac2df868f112e22847f79323187a0bac31c80671ed50cae3628c4c84eb0cac13a8b9e88e717e466a4275865602142468275065602146748c2b082a1ae43648cd508e632643c187210c363f6c07191eb0e5911ce04c8cd50bba126c1d791f1055e338c2398cdc891b33a45f78693091a30ac05685c106ea096c6718cd519321adc8a28475273912366748bef0d261ae405683f522ae1f847f787e90f22038c8f691eb19324e74671432b810a12345de832b04ea1f941c6839d251e19345c647e58fca2df45ca87f987d64b543f3cfe10f751f9606091f107d620445db432b86562ef23e4c40f2641193620f828686570cac1f5864c8f8b3414656872721251936326825b251d1936326840f085a20347f7837504b64d8496d90928c9b0bc45b5432b81821e0c326928f0655193638691ed0ba2038c364864d26a63dba246c085091a09d4042848d0f8a1e0c1ba86dd04b6346439692db02be32fc1cb8f9b027e0ed417e8c8a8f8b0214246878306ea1b7412d872d26c2057c96d90931eea22d4178842b0ffe2f9c7cd8857076a2f6a246c48d0f4b312c3648d0b0d82177420787830a7e3dbc45a842b0ffe3e541d783b5197e1f7c645476581c617e2246c40f0f061b143648c3d0d6e186c07191ed23d6307c396848c8d8b1b2431c4699881e1a6465f839723911a6638691ed1a16174407191e486570fac207844b101a3fbc9918c3d101e41844068fef081e1ae43b892b10d260caa326c40f05d61ae400e861b04de2ffa15ec72111ae0bf415e83628c731ae41758f6e89130b0442284888b2b0ed47ef445d8dba096c21080f302da05cc15b810b02c5112e191842d05d62f2a148c3e720c21e1c18a8290859b0e5c60f42758dba1084079816d02e61172101c405059905161ce83228257046404c8b6a80fb11bc03e40ff828a052c01240c185d62df2056c0c517dd021604280c1064a436407180ad23e2106c07f8b47147a2c942098b3f0c9a2d241fc910b084e2be4341869d10a22ba207fc0ad0c9a47c486c80e3025618e407f8275165a2d4410183410d3a112c45942758d1e20ac05f87c5114222a42ca8b2681ff03fc13a4639a1b2038c8f88b5316c62304597412b948e28fc51c8a490d1e0fe409540ff81fe222458280bf114222a42cac4130e423fbc41887730b2a18e225ec3931d650f260af82938bb61c7c89f905d0a01040624d86c108e502b612883cd02022d1c51e8b4907f2106c2f090d927a64b4c07185db0e3e2cfc35b910b20663fac57c88b30d060ff47f8869d21f640949398001162e02b492f926e820309441498a4716c616fc1fc80bf21b2080c5a8838716221a7434181010ebd0a4e1288699079a12f407f86c507f21f1441e88a11152) (ReplayFast.packedGroup 6 0x107c92f83a7254223fc0a9823d02d6405488a8264828b079c615410183ce3262044c40504160ec439c8343019e0404184808882030ec457083d91fcd02260aa92bf0e221ce447f810b06160224226823f1f9903065cf80c11779023e002808f013b09dc02880f30ec21b74824800f2661023e080815d0192023c6388c1518b2322c20a87210d724b541cc88b50ffe1b2463b85f901c6115c3968c851eda0ad495a408f820200140ae80c9080a1d4c0a2809d08364d342f1845710d2077c96980e301da057c0bf81f10216083404782a505421a7c07e826d09e619c4133822507e24d240c282fd06c106166528cad0bf232fa04ec0c9031604040ae85eb077a4b6c04e8c1f0a0e311204ed361082a1dcc45988b5116e1efc3ff8799013a32e467b8d0509760af4426409d82720fc42838ca5195a32fc2e085f903ae038c04e86a282030574002840520ca2df45c6800502ba47c42029065082e10cc5de8ba501924d847ea83f111661efc09c85c103ae02d4064815d26c23f5445a8797082a0e340c58bb705fe2eac38f856f0202038c3a68bb1224e4bd408c86f10b9a1684248867a82bb05740fb80c918ca001413b82211932141c02880f30842338c0c282d684430014079800e82bb03240fb8c65044230ac09c8ce919320e440c58005080a0eec3c18edb0e421ae40ab8f9b1f2a17340ae423b912216b2110c0c903161bf43c181f719d230ac66584150d72335436485f91f2a038c1df85ef06e608ec11e917283ef079c064416583960cfc0e340c989ba0322089c33d010503260028275269a09d419292ef000a101413a8325211e05940678113019209dc20c91cd054608840f9c5fd208a49f2064c113000a033c0648405211e07dc8f0925b03fa4d8489381df01c6166c3b6932b04da0bfc0f941f789420012089c005080a423c14f81f7239a044c31f41f7819e03240fb81fd224e038c135c2ff177907de1db809904c609ac32c907f091e01d40e54165800a101413a8325211e0c640b241f3997e235c6454165800a101413a8325211e108c07d91e10942020c1c681f30f8e1ec45de925b26c21cb496d86c901f604ac0fb876f1d3a22d445b87ff0f320d9c0959361186e30f460f8c15188a02ec42682fd027e05940744367882a2e543ef8b8c84eb001487a8274863309dc20c91cd10920a842f8800d0cb60c4482485e6824347ac0908648862f176c3f540dfa75e037c0e092a6861b0c340a38f1e810f443c135401d87de1e4c359401785c62df2002c005177a005c002801d257633a200bc005177a00740028ce9086a00145de800519162d7c60483ef003a33a41ff9065197e005c625826f1a1617748d940178a0e008c68c4005802e021c1ff90e1071a001484791cd23762e5418c88b50ffe0c5a18cc35924b62eda18bcb9508261c8412f83650603057c36e41f7a4b61b2409583c4810f005c0028301075a021c36481f68603005c1ff92bc84bf2e3417e8b94810f001421a8016800b005c1ff8759010e0c4c20d8fe706020ab487082f900461b74063838d0ba2057c5788b9517562edc96d841310ce15bc9a7850908fa22d418284e70cda1ffc82d8797256a151c3a6800504be1c1218ad17f213a0982180c4dd060107de0958b6b16fa2e540fb8baa8603005c095808708363f9c5b58b7d05ce2dac5be8ba51756105434990e285ff04ac5be8ba50c1a2eaa166c6bd1e910b0e1d283071f2219d415c865509fd021e26e808683ef0b9c13787211eda0d9c0b3872c828b0e440a240e784de07da043c46701ce021c5ed82c317ce141c0118c028587005c04383ff20ca2daa124c5730e31021e00b80e707fe438407980230dba021c0bec3bd083a49bc06f809d0231021e07386dd0046005c1ff90e120ca0dcc1bb8261208a021c5d2869300061c7c5db40e781ce2dac073817d01ce005c20d83ff10c905f68f88b7d26c23f54459906105862e92073c0170256119c1ff906501ce2f6c5fb8bcb17fe2f9c28384151806186c0b3c0e308ad039e00b83ff20ca039c61e8c1f186e170406288670d2611d48a240e781ce4b5445988b71036221c63887c318ed039e62c8ca5195a0fbc062869302cd02b640d88b2802f02b40c584dd002d02b600e8b39015a3264209817d18ca039c17c80230dba1744671815f19aa1c9c35b8777116a416c7f992e719b9039e00e817d18ca100c0568c9908262fbc61582e704de1ae466a86c904920fd466580e70b9e1f8409b868322ae073c148d2910f061da47ca84071dcd09265f783f50d7209bc1738599058505f600e80ad19322ce41c882fd02fa00740568c9917de30ac40d88b32665059e2ee87e2815b007459c91f119c6335435b80ad0806059c17c859b0f060a4438f856f10b605741244167815a007466a86b723e21b2414840ad803a02b426e8cca815b2fbc63283ef19aa2ce4349849b015a04e42e0816685870fd48e2429199c62ce43c1856f10b616347db41f78bba235a0bec02319aa338c35b936a828b0e7c62c412b8d724d4a02ec3c30f3d00762df801d19fa017407981e70dba2d7c0b9816d01a2058c5de40e78bba1b047f787e923fa200a02ec01d1812312c137848d07d21a640f38b5e803b16fc00e8bf700ba039c07986dd02e605b4068812a80bb00741f58bcb081a01745f38bff0fce400202ec01d1796))) (q (q (ReplayFast.packedGroup 6 0x90a13fc1ef0a962f8213dc1ef0a963272121c54b192107160a58131812a0732095d16b213a125a01fc313003e10848f4812b0e1a0c1c8f680290752430c0ba85a101ea493407f8243059e0b5401f412b807204ac189801f084247a4098873282570c4c00f842123d204aa098c0390ba60a640f79374807f04c40e2913505ba00fc1a5403986260d8400f8317018e047c20c82b704fe008c36e82f90b36168407983fb06f243842f283150ef600e413d81e90e5a2bbc38f837b0a962cb213dcb55257e13743114039863210742c68711257e00e41a69241225a137413d437b9eba3ea43698826862f0d8418b80c703d20dec0f69168862f0c4c1b0801f23e207ec10c81e9062e0dee2a581ed14710d861fd831307660d821b3c1ed14d90d86870801e867b1c840d8433783da1c7c2a581b115410cce0f68a7485ef147c17b42db81c6230204cc6dd02e605b412d80f30842023404c82da830f1b74079842102320b6c18a82d7246d04de2018783026e061c3b4426b867a1cf207bc0f501ee09aa197c1eb192903be2b88cc681970bc452840b384fa03bc25380cb01650cb68429166864b108498681da85df0bbc5b6431f8d6e334216dc819260d035e338867301ad0b5e88682d705b50c6e11c867104d10c661ee839485af0b5c82490450cba0c6a18bc565062e07b43eb431789da41da188cee3117220ec2e9856d0b6e17a217fc21f03950af60f48b42856b02a4012429f811a009213cc1e9166d09ae07f81cc84431264964401f83de007c135822104f2305c0f7801f04d6088413c8c0f24b6304c38f856d18221adc2db8826853312741ac4279a5de09e2148c54b2472209a13cc071183216dc090815d185104862c181208443007c0f7826b044207b453b4221a5de0882135c01f03de09e4135841b1fce07a4571427983d22c0a135c1e9160d08860f68a7a830b0b9c287417f8c124cd200fc17f04f2496c00f85d70442061425085b7170e21ac2b68b8a830b496c14886c104d6061420a811d096231d421a8b8484d7175c643826b18e50a565ee8c7322a2323a148c41518f22f5c08e8c6a84f3007c2eb8221043207a458b8b1d163209ae2d9829082ff007c0f7827902fe088626e826a82ff31742eb8c5f0b6605fc24d853f0d82318c45988b723ee21ac3cc822082ff47ac0bf8c5e852315b44354279803e07bc0f48b1484d707b4135801f03de2a3492d821b0ba616dc2b6849d258d09d6376831084d7007c0b5426585da0b945ee416b83d222f2085c85b029e10041da8852803f07bc00f810b25de17943c180710d9205ac396823f83ee3f6c11bc6c110f105ae038816a83ef1c7c37a416f8b6e05720b5c1210aca16dc2eb886b0a96324a08ec2e702dd042e00f81ef25de16dc0f68ab70c2222e441d810b006205ac399410b956e18444598ff1082a17943db8a6702de04745568ab90216173c09b416b8ada175c2f4411387323fe2085c6830f6e105455b8fa3155d007e00f85b703de042c0fb81e9022614fc45c883b0baa17943c1885b1101044e2ea841b1fce14fc45c883b022608649c385e88227106c29f88b9107617542f2811308363f9c2f485750aca1c4495f816b10b21a0c324845715fa169c8c04113a04e1a8408993c083ef042c00f81ef03ed088629984d083ef07a40fb8b3d07f2175459d84dd25822cc20ffc5d50bd107de20d83fb0bca10fa085c1ef03d22ccc20d8fe715d5007e0fb85d50b6e07fc08585d50b6e07b429f88b9107617a48b4801f0fad042e2ea85b7021607fe10c81ed0a7e22e441d91690bd1042e2ea85b703da14fc45988b91fe220ec0f48a4907f21d7437884cd1482042c2f441f783da07a451f41f18ada21d20c2cbd917aa15b438f85b3104d05fe071829c82df175c35c86930f4d05ae8ac8149025a457a0aec56d0a9501c620f830723da0ea40ba80710c7a0c7a0a9c71f0f5105162e984c6824304840a5812102ee02340e3412b8ada1cca01dc03b2205042e987916882031c9c1ac8123249d033e1ac8aa2807b1c5c021803c8113170c1f780c50112454445088ab10061e6c8aa40c98df61d344498895108e3fc497540918b96185a047c16f061a0342044c697018a0a548a8402180423b1203ac71b00f901469318f98800b137400284050ea6023c044827700a203cc210876124ea0cdc16b929b019e042c32f823700ea113429183330b364ea2044c08f0192062c00284050202106c9a6843301121b240638b95258604ac12280910e224afc196834d07ba0c2415080cf0c3e1924396872116fa3db479a82b51d69024612292c30d9205140a9818b1d8606840d28e3901223cba0a2c18b1d9606840d28e411eb602462c680910d02115a095c005080a040420d8433011e031c064818b269a02243a9832f04f204ac95f814902a20a6432481ff02324904893412b972a4b0c5d88bbd0256051417f415396fa0ad4135414581c6115c5db412b862e048c9ce4101820203240f38b9e8203023c3c1885b000a03240c58153252204040a2812b07ae0f6481080cf02ba1bc40f38ce919ba1c843dc92d482bb001404780c90316105442d820b080a1da41a6859b2152077407181e7199611cc674412b81920014047885b0316051420a84050d92079c6658ce919ba3354095813b0bf20a44071878c82a7082c2028753060e) (ReplayFast.packedGroup 6 0x36498740b58bc605dc88c857d09da156c3a985cd0aa202d4979830d00e602bc22540b58bc605dc88c857d09da156c2e687530aa21984395860f095202bc8f5408d85fa0e3c09f4089811a106c2f2827903da16dc0b7802515420224554408d8b6e00940f781ed155e2adc044c56d115d01860e0931480b7190c0a381c8804b02b4078803909ba0094030808d03de016c00f80ed19462f943c484150111016e12d8ca318ae2f9402d8caa811b00942da85d3011a120c00f408d8ba6018401285b509ba00e412d808d016a120c5e840b58ba616d48a88697018a22a4418870f09063152046c5d30b6a120c6294061804a0184170801e80c3018401284dd015a03c401c82f90dba17440af808d016e2f62046c0b705ee31ba044c26f011101860128359117220ec2e985b50c4d009626e80ad01e2018401281ef011a02d4076c135056d02d66518be5183a105408e8cba811b096c65e8163192d009603084dd015a03c40f785b702b202d48f6863d02ea03b418681c1004a02342c481c6816b16dc2e981870e3e15b40d1886b016a158465741a3983609fc6104187994e1c7c2b6827f193d056612d871f0ada05640b18cb104fe330a0acc56d0e3e324c13f8c9a826b47b431e8175075a03b4186829f055d018626e80ad01e200e40b785b70bae104c0f78187003e0bf40d1815907261c8481b88d7016e22cc45a88b702be1efc3ff8799224e0d8c0718061026a2f2414e8bfc826b07e41f880c504e209bc0eb8135187620a486a84d282b32fd40ac8c3483472fb40ac8c28830f0d4436e815f016e32240b18c6281e347ac07880ed0382061a0c9c15f016d061e0bb857d0a8502de1c982fd016d058e36e816d02e602641ff90e1205e06f40c3408f8d26451203ac5cb0e1a47b431e817500ce168c076808f061a01d401281c1011a4de2059c72d0f0608fa048c56d04fd01f62e582f90dba03cc04c80b30122168c0b9816d03fa06dc068845f009e058c03e410583de30a2048c2f90dba02cc2d0817302da0242073cacd15120a7456140cf90fa1b0435b8a86816b21ac5f140ad834602d401c80e706ce07b40f78abd15262ac492d821b019e2a0405691ed01c60a7456240cf81ce02d40f6810503de2ac492d821b019e175c0ba82bb14ad041605a80e703da175c0f78ab10b6e22e441d82ab0bd1039e05a81ed034616dc0738291007204143d581b0820b068c2db80b501ce0a4413d40e7852207bc0f6803914ce2a3455685d7020a0b4205ac1a30b6e00e405a81ef01ce040492d8cf51802090c2b281931882105408e8d0e8327496c63e80990dba03cc12d815f02da32cc08c82fd032607341c680b68487496c68085d710d617a4620885f04b63fbc6878867196504066638cdb23d60dd40718c27053a3342073c0b5034616dc073856d0202090c5fd8c390ac2340a121c5d310d617a442f88611fde20d421e8c428203174c12d85e910be21847f7883506b232a421e8cb681cf15b467785d301ce21ac61940e78ba6096c14c8ca0816b068c2db81ef01ce175c08082430ae202d214bd153114102d692d80b5052e17a443087bf05a22ff44358bc8852f30d44358cf08487496c01c801f04b6315c2b8854a8203175c0808567048502d604c80f3023202d42f490630581040627385670bae00e400f86dd04b6057c2f48861020247dc62a849b18a5039e14b85d705ba00e416a82b701ce0c5215bd1ed23e2038c6648c29053a334a073c03905aa039c18b8beb17da0adc5e343178fa60b443de8fef0a7a0c5c64983ed18490c5e360880881cf33146488be901ce308a18ac5d70bd20c5c4308c23062a2f1a16ec03905aa0dd46648bed19a60314168849b0f7a1f043df88071062218485284fb0bd10b5600f837518c50a5e16e803905aa159c2e98297062f17a44358861198a2fac18ac7bf05a10a5e6118bc7052e309216ec03905aa174c36e825b02be04046488c93052e2f8216ac01f04b6317c19e8c50856f075414e41a38b6e07bc0f684dd03460a4455882aba4b615b410d429183de07b401c8567043647c492d8375153a299c5468a7b103622cc20840ad954602b406741b1a4b6086c273841b05220eb40ba908f07a20e1438e82ab0282182c0d88acc855706c4548429189ce0a440a0860b159a0cf4555429195160cf454841a383de07b426e81a315622b4492d821b115e2b1213fc6b7104d068e25584dd034600e40f681ef04fe07b492d821b007207b42e985e910c23fc414884e71082194c38186f70e520ccc3df82c1018623dc0a0850b23ee2b340d8849f21661c94363429195362a6480b8a6284ff2a3455c85d70e51068e26e81a307fe423c26e81a304f707b492d83370435068e0f781ed0072299c5468ab70bae0fd413d873323e20dd454e81a314f509ee0e98aae84f30eb404142438bd20aac430403f9842122c14840398b6e00e4121803f26ad090e26e803f043207a40a2803903de09e45988b3315ee15b4062849b0e3e17a428181b110c22cf459a882f0a9a4afa09bc1e90432051442f88611fde20d40f7827916762cc421e8b32807f00fc26e803f007204dc0f785650626007c17c85a50b36168404c842123d24c640a7900f0a4e14a4198845b06720f8c13e864e826f0c4c00f803f04b6108417c859b0bae03cc01c85e5026e09ec13f84b903de)) (q (ReplayFast.packedGroup 6 0x1440c183af002d051e0079277007e1cb47ba82e326763132033c00f00ce005c3614075801e00141408c8d081e3b8c3c584d5117631fc638879d00ea01f49a586b3028d05be0fc822d02de003c20781fd0422346c37382b1197a05646244211801e07f41ce877d081e40942e188a1051a3fbc17593231a0a1b9c1589259042107f6007839d07ce103c38f86c31dc60bac45988b51fe21e5c0fe84e11816117462641fd8df61d6c36a874a82df003c0fc822d0efa05bc5ed845d0d8a051a0b7c1f9045a103c0b786e7056207f20b7c77d081e176c11884df24b205ba118c40f1dc622cc7f8878b107a137c92c8c6c845b07e42708219001e08b468d8c03204a22847f7845d0f463112116c00f081e176c3618ee3003222d43ff933b1a2a302c22e8c4d0fbe2efc0338cc08433003c6454211988231242408c1c83fb315c0ac8c1283f3003c270800483e3390c0818eaa83df07bc4378f831f121cfc7e341ef8de2218c7c18fa90e8a3e2a028c00f0d5a01420f6c00f1e7e3d0479d8ec5103e141483541e9801e2a5c1ce8ab483ab07545da86fb1711075637c86ff171d074e08781071c4d06a600790f68327003c945418588c6156a0c1c00f255505f65478a9914c6448c548416f98f631d48ea8c8282d71784221415d801e14c401f8d15198215a42ed87cc80631e14018415985d60b4a0a6d2d10eb905161ac8c1881db003c19d40b7801e2e5201fc00f25b500e62ec86bb01ca061422086d905921b6c35884d70d6a187434d806510fe08c2018c00f05962ad2012ccd5001f07bc012800f03d207b45238a3f0d6e4d5c20d81e903da16dc0f8821b006247c42f18039028a28e2012c025016e03b4289802503da00fc018821b0b6e05340ae8aa8829b07b401f80250062086c2db871f0ada09fc2a58aa081db00fc0f68aaf156e1adc0a640b783da00fc0128031043616dc07680b703e105360f6803f004a00c410d85b703e105160ef819302d5039e11b80e6826f09dc200851b0cca0a82082c6dd05f216941b7824e8203034c82b405b829a016a07fc3ff04ee41949b740ed8b6e07c44368a8681cf30b435b8c24816f1b0443e40b3955207ac64d409d955601fc54f4091817e2fa201ec41b0351003e26e800e803f105499d400f81fe00f401f82190bca106c048801f01e61b7405b803f043207a4007803916362c740e98b18812300fc10c85e5012202dc04886dd01e60c4c01f81e90432051420d81590bca0ffc04e8b55010617a40be885f20ca0dcc7f782610d5e164c5774091807e07a40ac821916aa039c048403d816603fc01f82190bca00f405bc77b235a03b201ec0b70dba03cc20c803f043207a42f2800f010600e40be803d163902de01f82190bca0c4c05b80ed8dba03cc20c877b010622741bc844902f902de189803f03d21b740798419043217941ff800f010605f48328aef007b1b7401f85b70832179404180f307fe00f417c85a50b3616841b6837304fa09840c186af08b6149c2b288748167007c07f803f016616dc0f4821907fe0244076816f169a0a74071912702be2bbc05b9065165103b62db80ec812308640f48b11161a2c2c46e809081ff00fc10c81e901fe07bc59b40ff807e174c2db81370c4d003e13b800f11a902ce2db821903d2051405980ed169a08b45ae40ed8ada039e20a821903d205142f4885f1fde21ac8c38772816708640f48b1309062c3200dc01b01fd00fe012845d003e00fc01280b32776039c20a86c90bae00941fe925b205e1cb425d853d116a1ffc3e78b930fbe3db2073c02507fa496c8178b7a807f15b4298802501664eec2db8311082a104c01f40b38166039c01240b381660404082840f0bae10540764105820216dc0f7856d082a1c7c616827f18490406059831103de175c080902511423fbc07682370ee9040626e8ce703aa07e2076cc2f18520b848f880f104223252059c1ef01da02cc20491e90202105461441018ada174c29885b70bd2217c4308fef106a07f420a843d185902ce18881ef004a17943c192470bae1b240768105046e14f445c883b22de040407882b7016504060f78100820b04146168c25047f1d948f5423584da235a0ffc71f0f9d07f661292c719a507e666c8c2f053a333a07fc3b501fe229200cc569003106de10a826a83630e7c12441a387f60b0a00ec39d0039061e2dd850c81f3107c07c407387ce01ca0b7c2190579058e2ed91d682b316c4042407184b601c20a3c01f182904be097827481fb1d4c07e4135880a0d0a08ec5dd0a8903e61d4828681df1adc12340ed8b6e07bc26e802508ba308c2eb8ccd1faa22e441d8cc503fe03bc2b680f11991039e22e801e81b313bc38a40b58e02000a056c0ad1e1e0a2c73440ad9e360da47ac408985fe0732039c40b276d018611a82de804b0094044806124b61112030c1ed00c202b404480250e6601cc2db803910e6178c0bb91190e3a15f4276855b08c6175c8f580e323d20dd420480e70ee622cc45b8ff10f321d7c43b84d70d82134c53e4073815a02240128733016a018603080250836022492d84d920de0f32030c0ad004a022401c873323d6018406c857d09da178c0bb855b00e603e498784a7015241ec22c40618afa13b42f181770ab610843ea807301ea018206cc57d09da178c0bb855b223219843a9908d094a) (ReplayFast.packedGroup 6 0x4b2489f815f03be10843db932514b90e861b6834115be0e841288ab68743086c21e837523e22aa420591eb01c60db456580cf0a32126c26d8ac0803b0db41a08adf0b921d4c2f08435087e2adc0f38a47003a086c276841d02ee47ac2d6855b015e130200ec36d06822b7c21a843f156e079c523801d081e3b8c459882f0742057438892bf029e184c341852b158211442e08f6915950e861b6834115be10d421f8ab7081e3b8c45a87ff02fa0e8440885db03ce291c3738aa90e42178442b87df02be087454343a186da0d0456f8435087e0fac55b417d86da0e5c1d08aa90dce291a00ec36d06822b7c21a843f156e0074373843c803b007426d836c803b2aa4539836d06822b7c21a843f156e079c523817d083a05c4543801d02b905f6554836d06822b7c5398ac1086a10fc55b8721072e079c52380c501ba0fa42f0821b0e5a20441ac8e870f6e297445a8421076a1ffc0ef817d02be3f0221fc5e10c3110d61b68587148e0d0456f8251215d10761ba843c81ef05ac36f809301ed0d0621a841d156e0db421f8ad1249222847f78441148e1b9c1a08aa888831074857443f86da496421ec1e7148d10d620e87590ef910968f8821a883b10940ae86fb083a291c1cf81390b8610d47988aa8886b10940ae86fb083a291c1cf91f1043610b62b7919e884b1094568841d148e0db49e9815f018e15cc02e8aa8884b031c554836d07f2170c212821b085a3fdc378875d11423fbc1a0c341159510b61b68425043613b420985c507f24364071841b0bc2195c0a8800703f602bc56580cf0d9216b426d85dd068214646a98ac1095a3faa212c41d06da0d442e283f90b864f4c86c806f0a6205340c486f1024a04b42c28528883b106c20e902d02b910761b686e71552496c10d841187f2170c37d814c81930e7c064440d8dba03cc20d8005080f1dec041844908710fd6002877a87db106c0fac77b03e90f9617081e7056d0f767b783dd07c90f9e00287810d920f741f283e705c2009411685c307f214fc2ee92c111660b7c7f88ae527810f9e17581e706f10f961bd863905310f7617382f1045903063c080c11edd0a5e14b901682b310340ac43c98daa3dba0c7c5530f2a16b2091c71f02c6048c819405d87320172064c5db0e3e15bc064405d8e42104c37c8113031e017444943c58b8a16421e1c12302c50c3e2e18359029a22cc37887bf061e0d2a183c6f323720d0c158869306d909e61ef80010689093e13a8279016e2304127428f85da0b9414a423d86f207c48f3839483d3091c1c2850705a501d610c81e9072e01d41c241e98446086411e81eb03d108f610c83c3078a09c2014c30700521c348f691f1249a4aa42e880e3047a0e0c124828f226a23fc15843c5860e0e3421591ed249a4aa4071822507061d4412443c383d60866076836283a307ac13e41bd8b8612f20c1c3d1259905be40f90550679057610c815d191e05bc1288c6682df08640f38b210dce316c205816f190e0dd48f58c1701c607ac1e18a9882df079c59084230a62005c0b7415d843207440ae81e5164105760ae8a99037a08641fc81831902496c9e983c9190d060e10c818324b10f0e63c84df0d82186c639400f801e4b0a12fc00f04bd030600780c0800b003c0024085801e02121dfc00f0c290ef600787068777003c93143a5801e4a021cac00f15fd0e160078aa68707003c542437b801e2f2a1bcc00f161d0dce0078c4c86df003c510436d801e2b6a1b4c00f1a3d0d9e0078cfe86c7003c55a4361801e33ca1a1c00f157d0cf600785768677003c60f4339801e316219bc00f19490cce0078c988663003c6604321801e2b3a18cc00f16ad0c5e0078cdc862b003c6014311801e3412186c00f19c50bfe0078d1885ef003c68d42e3801e2ce2170c00f19d50b7e0078cca85bb003c67442d5801e2f6a169c00f152d0b460078b1e8597003c63f42c9801e3192161c00f19190b060078b58857b003c59542bb801e2d7a15bc00f16c10ac60078a70855f003c5f342ab801e302a14fc00f17fd0a760078bf68533003c5f74295801e3022148c00f15e10a360078bb68513003c5c64287801e2df213fc00f16d509f60078b9e84f7003c5df4279801e2e9213ac00f177909c60078a5a84d7003c6864261801e32b2127c00f175509260078ac8848f003c5224243801e2b7211bc00f189508c60078c3c845b003c6154211801e33f20fec00f1a2507e60078cbe83e3003c5a741d3801e31da0e8c4e11531060e0ae8a990306496c0dec1eb18cd060e0078c8b0dce316c26c816f18ce43641ac88b31fe2003c6458779191e20ac3418a9918f2136c6398295070e1a7460b416f83d62a620aec00f09c2322a0a3c5f5092d0466862881d1dd503a62c291b481bf003c0f3808481a3003c2708cea814702f405f8b6681330f3c8d34075801e07ac64c4067801e46ba029c1d303e1014619082890516399a015c00f17ce1c9c6014017801e05bc00b84e1000a321468d839d204a228445687fb0f3a1acc622825b0dba32e401f9392802f003c270800502de0fa414080fb0efe01d41ce8017055a096c36e80f305f2026401f872d02da05cc75c81190b42166c72f8f9b01a2014c0de81b51f7a3bb42b4802b01021e843d880e90146074406f926302ba053465a4017801e0e74002814700ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc03380b90562088c03a870d0b4a00641698817005203e200cc36323e2086c38685d100320c8402d838305d6007202dc1750b12016a05cc06701620d8c1f5800f05e201d603a836323e2204410d4067870a01cc058836307d601d41de80672126088c45d879d001e1eec3c183831f360dd4396407384e202e41c280b106c60ef40339093044622cc45a88bb076a3fc43ff879d05a6409403988570486003c17582f102be0e0c15887830842491c0ed824905b60d0a05cc0b104e20ebc11140b181620e1403c82708163019c007841b0e42104c3b988b3116a1fdc7f887970162086c92d8249048e1adc1cc827101720c8409d8573025e3fe40f186c90dfe0b4c1d88f811f263b5c2a7931d02aa45d407040b9a4b6091c05c86f10d4a40441698711048504be1cc8573023e3fe437f82d281730924209930f0686059c2fc40b180ce104c3908773116a1e5c3ff8351083614c439680b101060edc13840b18a62104c3908351048e07a41cc834f256a1aac0b083fb08fa0bec11286f104e219a41d882691dfe49041a4407d82de0572035c71126a9019e2ee8248802f02c41f1400f801e005c880801c802f005c0fc800f0576019c1c882fd02fa04e47294067801e0aec118815d00ce007400283ec80cf4404007c00f003a019c076400f802e07e4007815d05fa01f411b800f00d60572007c00f076a09d203ec00f071a005c0fc837505fe0c0409f406b82fa005c0de81f880cf003c1db8274801f003c00e85eb00cd003e007817d000a01ac17f801703f20d644598ff1017208dc8dd90bf02ba1ebc41581fd00fa0e9205cc00f01720a54061c41b206102e600b81f900d60bfc1ac88b70fda22cc7f887bf001e05f42ed841306de09bc1fb81910b8620ac808878710361a5434486f105f60c14181815d07f60d24099814f03ae07f405c828b0186139c11386e5058a0b1c26486bf0945003e09780050f020b74364800f06563dba097c45d000a01ac17f85db002e07e439382dd212622cc7f8817d105613741d2406b80d60dd411b406b855a003c035812f055a1b24002821905ba1e041954219800a46fa097c01d05d2496c16e406ba4b604bc156806b000a0862097c2ad001d005e00b8219082e04bc0414017825e005c038c4170105005e16e81e7057601c416e91f1002d0866033801c825f04bc10c82bb0463079c16e4219875e09d2097c3ad05760794015801c80f30eac21d807920c903f62028277053604bc1dc902701fa0802012c02505b9084e19682d683a718049ef41bb82fe44d20b7c6fb0dfe345a015c4e100560fd49a241218b920012028c0511e1900ae0158274823304640908b6f174d0486348868f16cd04661088b6d0d2e2f02048c0bd0121041617682f5184d03ce3568157023103c62bc8179064e2232060c13b059501b60f28290807b14140b740258432008e0158023004a00143c0800f0d920f72012c023007a00ac26e806d004a030400b80de804b01b426e803d0056008c078808503ce08b416f82c907e60092078c0050f0203c400786c907761ab47ec406d89ba01b40798121010903ce01584dd004600f40f3822d05be0fe4012d2c10bba0092060c22d05be12dc186406d805600143c08023001e1b240608f6f04160da41f3406b8f024d62034c3a704a5008e01e8105004601a414f932311663fc403f825a80d3041421080f300d2117413b904520920c74328865f00d601b40f3829080d701ac06980de80d701ac1524105805600f40828333004a219c4598ff1107a06ea082c02b00460a64079806d04f9008e015803d0046009408281bb89ba0b7a011c02301e600f40f3901711423fbc99181f1062247b41ac8260807b00ac00282e10f0a00f43628372807b001401582e104d600f422e84dd0556448c1b3403d800a0f92015c0050056074c198841304d6106c0fa82c310ce22d43ff81bb0ef609cc39082b70e16141c0af803d05ed074e20d83550377001413d802b83a61b2400781bb0056106c002877b01063dbc1d582e7050d074e20681bb80560a040e9901711423fbc082886709ba0cda082c5c3018a084a015c41b000a06ec0fa833b0462041417c80230dba0abc14f831505aa17440af86b700560bf41fc83a306d609b4112831c8677001420d829d06f603cc20386dc83770014156823123e20a7418a84150ef606ec99d82d4853b001445f41d383a60a7a118c7590ef64d341fc8231053e0dec2ee92c104b7137414e423183a6405c4508fef0a7e219c19d41d38462074c130423184b608c413782e707f2003c1ad93a484b7008c9cc831083a7405c455879b0b860fe420e8231018e096c0e981f1027213740eb80c506c110768f88311202e22847f792b887430e841084197883a06bc0cb8f02883b3e040cc8efc824f4614093915927350a0e1418f7a84271a3c10943a18d721adc6184369800a1e14038872d001e1b2401f8fda80bb15cc02e421184220da41d083c383ca02121d0c3a107864bbc0ae43c386da0f0a1f4c1eb00390f0e666925b042233341e186e7194d0f0e67c82fd072608443d693d2874333341b6c21103d60da6270801c86830f0c771417d800a0da200ec3a10bb60db41a08adf0a62094455b840f003a2b442e485e10b7a0fac00c856902fa204438f8ee303ce08ac0ae9199116a291c24c86f120b6) (ReplayFast.packedGroup 6 0x94027801f011201f41da80fb0f6e082c00386e70fa6024c08680d881270094027801f011203ec3db8015076a082c29885e1026a1724085814b184e022e3c785bd03ee0884570407d800e013c373801f004a1f4c07d87b703d6022c1c6877d021a172403e82ed181e30640a283f109120bf445981050f7e20bc10185870d061d8c3508c230b8221ec25a408b800e14c402786e7003e00943e9808901f61edc396877d021e041c08685c903d61c7c03e82ed181e30640a2880107e20bf44598e4b1d0e3ac41018093097e076a03ecc2d193605741ac85db116a1ffc0fe40078a62013c2f08007011601f2003c0fb004a007c3db8089076a001c04f9242800f009400f8089076a03ec3db820b009e1b9c298810f0e5a001c304860f0dd6048483882590b1604c2003c0fb004a007c3db8089076a085c02785e1000e022e2e4858b0bed001e012801f01120ed407d87b70416013c92c86e70e26022c956822306964e9c06680068117022c05cc10d011203ec3db820b01b20bb464d80b919d9036660c8c2f01730fe4187408b811203ec3db820b05ea0ba46278c2107d602e4187408981f620940d4407d803e013c373872d0efa496403e86ad02de3f7200fc04f0dce009407d925b25de09449e983cd02be022404582e505da099400f8c0c8117022c1798bcf178a10445e1408b82ba0acc6104089809e4f4c0af80fb04a2496c1e6841b25de1b9c01284a107fa10cc1c6808916e22e042088b7281130bb40ae8563172d013e012804f0052064c00782ed0459013e012800f051e0bcc1bd4025809e003c17982f5004a00a492d92ef031a022c16a83b7239a0f441ff937f05560abc17e87230df60e4c729919d026615947ef405b8b1617140e0845b0a4e0364295404f80b6162c07b842123d2013c13b821302d603ec25087330126043c086816b001a1b7c07a842123d219e437385e10e5a022409885c90ec203f42fb41318efa393472f85351ca101f603e82f50fdd04ae09582f305ea2d92095c2ef174103565d086b71735016e06a842123d205ac37385e1009e42fc95190bf01ce40b426d827707fa016c44e821303e6051c41192e0809f136c02740898112387470d85351c49022e07d808a809f0dd407d804f01171ccc26c82730fe1013e2c5816b01f6037400686df01ea1784086810f0116013c06a86190d520464710404f821e043407d80dd0dbe03d40b5800d011638742f0842103be03dc027910f009204b412e84971c3e01dc39d8e24809f043c08680fb01ba1b7c07a816b001a022c70e85e10842077c298812b036a013c23884851c36099c70f853504721d0471290971c4504ae36f80f502d600340458e1d0a621b9c18d91671c3614d43968e2481ab07ac07d81a9004a04c45d080fb06ea1ccc2f0842103be05ac36f80f50cf2043408382f317362d942ec8277026e100410a8517008e03541518b990d0617048a2882d106a2134357904d0b1604ac0e24131804a1b9c5c183b901f606a41ba8733004a05ac36f80f50cf2043424482310b0e07040984231973a0bd45d9422b813e039a113c4db010907460e881eb14d107461028210838709040e18f790a823e120e1c537050506560e18f07032a393a0e1c1ad033238ca0dfc3c5090e16848bb40e7803611dc07341b98de23fdc0ea415587b24cf404c411588f6157a073c1b9003604542f081df0842102486780e309b6039c0aa819107d1055607381eb0372006c0df81c3022a062c2f081df0842429c067848708f6124c7658ef31eb63d347a98f610a6e00f2073c1bf0372006c08a85e103be1084867815509b6427c07381a9974229441768b7481cf077c21090a701ce3b2c0e78e7882ab06e400d81150bc2077c210800b219d006e00d83ad01360502018c1550061006e00d827d0136074200dc1b9005209fc1138019017a003c17981a924b6449c396801b1cf9089e002827b0b860ecc14486fb005209fc05b93b111423fbc92d83590519074621181d10031061e2b48186844710043ed412f8b7604ba093c125024d083e1f0823a836f1a0c18340f7876a03da078c5df01e1044620783408077083c0db401b822200ea00ac01500350486090889e81a3034455c4155800a055210cc3d504f10816270802283fb104c3ef41f98bb60cd20fbc5db0455066e0cd85370a6a3bd20f4ceef033614e47aa41e38c8216b20d3c6b714a9061e0d381870df216ec1e088431c19076e07d909e83af1cb40f7412d839a1f740424129825204b403ac1c700e906f636480e703ee3ed20c8c2eb16ee17e45bc406b82a201aa036c00500d9048609085c900d90636179827e82fb1c7c10d416f83d607da0b3c1e714cd0586011800e80db00640aa80ed257601b20aad2ef028303b400c413b815e0812097c6f9029903e69b2937280e30eb403840e1884603b2060c0e11f9203047ee40e181c21cd43a08fbc81c33f2c39b8faa81831cec7dd40b985ea02fc1b640b1817e02f45f94075831a0212039c07305a2050418c407382720302033c5731561016e1fe873080534d3414e84a124b613649778289005209dc2898325016e038c209933b04f64dbc1274029a69a0a74250925b09b2176c20d92ef05120fc41fe8287082a4eec05b825f0e4e0d6445988b50f0e1ffc219872d071a1f7c15f86c91ed90066058836307d6)) (q (ReplayFast.packedGroup 6 0x8c00280850b960fc415e81f10e5e003c20988671166006c1ca877b05fa021435080988037079400681f100460af40078867116e221c01882fd082603b41f888b30f0e3fc43fb86b7010a405c1af82b70d060a141ff86cd0de2462a006c0ed00e203b41df800700da020c1db801b07fe1d4c0148031062603ec92d872d007e39142718109020639f4756910324da003436680b705364d8411a83e280db106c076403181c2079407d80bb00da00c4171406d817601b43ac83ec817701b407081e50e5e003c07d82c905a200a416a90170046496c4508339259e1362036c0bb01c201b417081e525de0ada05dc2c301c20b240f282d107fe40bc14440b99a6606bc696404984c609a402491d8815f337c668831709b6331c24d80af15621b9c64a831f082614641c380e30dbe309a057c4e1062d024e27a846c811b0eb43be408b825600ec065801c80df007402ec01f00d60fe48db88a10ff63fbc03780cf00324f4c0af805d04360d6455080c702ea2a44064808480bb00649e9815f24b647c40fd808515421c84209805d0e1615fc5628a9109da054422d917680df164c10d91f115421c84209877080d70fe48db88a1106a3fbc2e0849b0d6e17742a49033023a14fc426880709a202ec29d805f0f65007e0458a9f23e2086c0378a8f003e021400c806b155a4f4c0af825101922b0a045c06f151e007c042839105fa01ac5568139003209447298ac280df01ac5568019018e2a7c1fd801f010a094456185c307f243649e9806f02be038c2f0841300ba2af42e2808b043613b42bc867d1576007421385c7036e126434e85ad000243ea045c5c50a6205340c486f109e20524932852901d214b200fc01900d62ab41288ac30b860fe4373925b153e086c0458a8f0766007c097814d157a1bc42c3925c811700643738a9f00d62ab4209925b0436094499d8ac280d700642f0842301162a3c046873303ce02143738a9f071e0bf4035813f012629f2046d1f1153e01ac53e837501bd022e00c81e7010a1b9c54f808d04360dd4045408d8032079c042808d157a161c0a7859514a502360f3808500321b9c54f85e10222057c0ef84210117023453e406b811a006201dc04114ce00640458a330076086c373837500d62992046c1590039022e020816680d700740ac8a608083006401d821b23e2115c53280e30826007426d8a690bf229aa01dc03b14ce106c0458a631fce292a01dc03b14ea108c00c878b14da079c3a18a32807700ec0208a648077023453184030ea6006420583970e46178485b88b50ffe416c05781e7084228cc0b581df02be0d940b182fb14da0f8c92b8587007601aa057c42307d61edc408408d8116299c00c804114ca178400e8159011a2984049c15f0439022e00c808b012628cc1f880af14ea170c0a686e714c902be128801881270064049825114e9024e045839f0859022e00c86f10df6009c53a40418082079c51940418dce0062015cac3018a29d2011c02b001e008c0a0402b801e008c00c81e523e201c40154025836e1aa4001401f87f6006400f80250b0a01041848127068901062c583fb21a60d141a583d7061618ec21b87790e25009600f808b0082461402584610c62031c012404186960104096408b803e031c1fd808b024e46140a793a725ba0d1c1ef8019010a14542e2801d090e17b423885ad012602e42ac818f015e3a1205cc0b90cf20622049c01927861cb40be81948117121c096401f811646d400c80e90b8a00041fd80930bbe13b430c820f090e04b4093801f0a41024e04590bf003203a48da80c7003a1b2406780930172121c8074093832e3ffc042408b803203a48da80c72346047c9c186c9019e0074042808b0172065a045c019036e03a42ef8619090a1aa436480cf1f7e3e343a38fac802f005c0f14079a6461adc81e4073833607a2030c1d117d1005e00b85ac807339c473a87471ce500160308039000a022a030c073001e0af418c82d107e20bf437f839306521fd47f7886703e100e601c82bd00c20ada01cc00f03ca00e2030c3190df2170c168807320a100e601180188057089c03082bd00720adc015839503e20a5c049406180f20a4201cc02b072a07c4160808500da173c00283ff05a2006404982f3047a1c7c35b9033207e22cc45b8669110e0a4436c86830eda1bc401c83ab00c100e63fb83ef057a104c17e8371231500ae0f882c1010a00ac15b806d0b9e1a8416880930d6e164c45983f100720af420982fd01330e4c1014039810a0adc04986b70b2622dc44387990fda001400c806d06a203fc1bc841505da00e2015c1f10582033404c802b0579026604283f901a61d641fe835911663fc4415868302020a9c04c837904da1b041d181f505a1033600c8759077d02e6937841b040a178493940ab8dc217ec34d4093844e003a045c1e50031013e00381e5119a2bca022c1190411009642a81ee803f0ff433e91a9054602ac0098044802b011c8e14007809e009407d801f0f6e022400a80070e6500562f0858123d205dc8f5800b26f60f3c1ec83db002a0ed403e815b038e19dc864407d8b8a13b4446813b0b5900560bb8581013e072a003c1eb004a007c04480fb0f6e01f400a83b50416001c298804f0dce1f4c2f0809305da02e467681350b92042c0a5808b19bd02e63ac80b88127) (ReplayFast.packedGroup 6 0x4a401384f70a56010c02640278c024c7a012c01b0186072c92d800d039a00d401185a101a61aa401281b7014602d2012c025001a008c92d80dd039a168406983cd004e18cc94280490e5a010a013c6a904c60112012c00d0b42034c011925b039a0f348d880a300860092006c08d0019009635480dd00820094056873f00a10036051925b001a009c1db8023039a136400d8043094200c2021c0070e3e00fe7228109020639f4756802d8086427a013c01b0146003401f80a3001a009c33a8607083640b43048059007a03fc0118001005a014a013c0a3001a016407f85ff0c6218cc3168023000200fc01e801b0a4a02dc21793a7004d02de292902d00a716b44098052801b10ec01183b3076e121400d80f90c5e18cc31680b7004e10e400683d303e60672013c02722fe496c20c925301cd03e621d83b70572106c006c43b076e45fc00d848524b6008c1d980a7087203fc00683d307fa02dc16c80e781ba0494070c00701f1028e92d872d0caa496c1d6908f039a072c1fe837f0092074c33a4049818e0122029c1d500a60132045c0dd0d52046402680a31d263a343a38e8280fb0edc0734005a5de008c07087330e3e0014396814f00364e0c03e80dd0116111a03ed383029e006c03e813501c2001439686ef01261df495f8711089a14ac22d8471090a035c36491950ccd04d603a822b0391038603680e102e21df2002c14f00fa050c1d4877d000a403a018c059006104960be8124805700ac05e802b017e2fe2000c3d5000102b615280ad007504c6051921e825f39bc7128e971cca432c748412d987e081453f412b83ba077c210800a81ff4ce484c83b301fd049e0378ad2824b033c8628fd682431774265411f80c6072208ec11f023a3f3c3698f6a823f3f0c08ec11d0d9e0f2208ecfc50da23d9208dc1e5003d042e1758a4c820f1ae428e4105879e0552080c16f02f903fe807930880a30a0435480dd00a103f679f8f29172103ee20280cc81f304640518e7681ef1fcc04f917a81eb19fc0eb4005837e001202dc05b000903c69e1800481db03c400240eb84a20012074c3c50009038642e800481b3051c00240d782d60012069c619000903361c58004819705e400240c98dbe0012062c44f000902ee08d800481734f4c0024027804e001205bd3bf0009029e8e58004813343640024093a4b20012046c6e70009020e8678004810315e4002407d8b0e001203dc585000901c62bf800480db171400240638b16001202ec5e1000901663bc800480af17dc00240558bea001201fc5f3000900f62f68004805f172400240298e5a06f2011c4e10009000600285a50b52167c01485f709c2136c000875707c21d543a9802303161df401e849301ae12141ab8479007e072c0e68125005e068c0bd932f005a12bc05a815b00860aa408c402f8b4a16a4962855909b203ac0ff8dfb06a637bc6f0856900b200ba01fc5a50b5211e43aa875701ae1d4c3be859f011a0ecc962802d0ab200fa01ec0050ea616942cf85f70efa138426d803d00aa01ec24b8057076e013400381030212356c00a8d4680af212c22a80a680ab001401e87530b4a167c2fb877d09c2136c02a8057090e018c6f980631b921d542d283db0ea60f7c2d487450e7e380c702889900b9018e1ed875307be115412a860300bb01741c0817b036608640dd405d8ea61b8c42a92ed029e3a5202bc84b1a6608cc69a40558ea608ac1db8d2b000e013600e805d14bd00f600285a50b3e17dc3a9847b08e20134046803d045e34cc69a873b1a7901360e5807704aa37cc0268dc8807b00143a9877d031616942d4808d07660edc117852f00aa14c42ae81b50b5606e46bd8ddf1bf200f4701405583fe00fc6f08e0506a636ac6df84f900ae1f62016d32f0b1d008e0148023000a16942cf857b0bed008e00285a50b52167c01485f70046121c02a84db010a1384000875307be00b49968063069a4bb433f806d049a07943794063867e149497d402d87621df2011c00500aa16a42d2859f005217dc26d808509c200043ab83e10eaa1d4c038807d004634cc05c8199067e349469d802d1a6a035c242835722fe42743be852523a20d7469582a10aad00b63a08d328047001401484db010a0154038807d0626008c0d681ab005a371c19f8df90c52020c6f982070f961f4484586cb071221c40408da100c61cd46fd408180ae191c81180810cde0bb46da4083800a16a427084db00021d5c1f087550b3e1d4c06b848506ae14946fa835d05420462038c1a1034a34ca02ac00500aa136c1e1406d9bea06946bb4055800a16942d4859f005217dc27084db00020f843a9877d00e211ec243806d010603e40ab93370cfa14940928093055206ec26c81b700aa37d2041c7530b564bb48628d7a80e302142cf85a900e216ac03e8529103901f66b981ad1a4501c6042800107c216942cf87530b5203e40ab867d05521bcc6fa81ad1a6d01b609992ed103900fe3a986ad03aa07fc70a403182fa0092014c029000a17d42c584910b0a136c04281571a7e06846bf4029800a17d42c5857f0922123c26d80850b4a0f6c69f81ab0342077c9698dd31afe44b419f847f06ee3862011c1ad0851006e26d8004803300142ef857900f9003e20b8fed211d00363f9917a800b00140b08018800b079400680310626))) (q (q (ReplayFast.packedGroup 6 0x74533804f011d00e601180090036007c00e806b01a2170424d8f6909661a0c07d804e806f10248f44013804601742ee801d0d6e006c00f849b002500b60358aae802722cc45b87b50f3213940c28034802315cc569400f801a03ca004c0830046007400d801f001202341f5840f00260e5c39087f9005a086c3968ee3102222cc45c82f11fe200ec03f800f159a2954008812c801f008c2ed801b003e007435b85f9009a038c064800e805b008c00d801f06ea47ac0678a7f01c6186a009c023081e023400e84230036007c009873323d61d9455040138046103c046801b003e3b8c0098005154608a40fc40138046023400d801d11663fc404e88bb0f3a103c1f58009010e49441918a790076293c008c0d70ec208340c1400980ba008c00880870846018c00d8039045600240ee802d00e900260118423002202340438039077208ac031801b26ca004c06e817702021cb402081d9213e00dc054804704ee084c24b809704ae0b644589049040210143be932f001243147ee404780ba008c02081d9252d0106011808d02ee1cb421181010436004404380c9001e008c41b80cf00460fac00e801b003e176c771881111720bac0268a7e8073008c046801b009601dc01c81010e5a032436480cf1f250046011842300360074002808d0022012c03b815f043600e4064811100821fe45404039843e045c030401180460ed400d80dd08020014046838d045601740118423003a011c0088039043a0dd452a815f0246086a023c02314ad0046023840f078e004403c4047881e226c3ce90088023006c008804701ae01f203cc02300c6103c00d801f003a01e43348497149e069c2318a550e42126c09040798046007403c8aa10046108c00e87210ff21d3c2b4873306ea04b2043c023072e0e740468a8a8107006c06f400f8046033c364800f1f6901f6011801d15121fe4555407782ee012a02dc75307350136419804c8013002402d403d831600f2039c01502c90046017801080db00340574025804a4bea032c015038d018603181cc80ab0204078404b80c6012a029c06d0a490146031884a809f008c048888b003d01362e0849b006a14cc402404b802a072a024c049199e0fe40468c910826012c4598ff10efa140404980ae809708448008cc48093008c08d8085011a3244108801f000e27043ac84130e42012403084050096308c35c92d5116a22dc3f688870db21ad436d86830c3a03343788cc501ca02848e986b10b2e0f2c055404b8046023464887210826018c02e802f00ae084400f80070ec2035c1ba821d198a0bec04a84d902be1764077836b027e2e64334822502d10126011811b010a02346488721003e001c14080bd01ba012421080bb1cf9012664887210422308c35c8e7d223e39e2022c02301d602ca021c0eb03d6324c01185dd0d6e03ac648805d070e30640f2821d019202140718177109a040431b404180460cbc551403d804642b201cc0890046007408581a8806f011c15a403589361342018c05d025500ae0378aaa804f042473a4021804600840318095013e035c3648f5b019e00340f580d4804300942438493004211ec04f818b0062009c3a38f4b1d8e141419e802b109d00c63a38f50804f14c42498535004e3d8c046872c805700dc83391710c5618947888f5f244a073c73a40278e8e008600a822b00c6124c0128487003611ec04f802303163cfc79d8f411d8a07b479e881f0a6219143a08f57102a3d1c84090b108d23c9c7a2806521b6133c753876b004100960d980158046006c02e821d011a018c04f822b08f600942988014804b017403190a7011a087404f926b001a124c1158083022e038c3e98733022a1c740128027032206a2013c063007200ac05f80cf059a009c7ad402b80c60e8407e82cd004f1d1c7b04025801a018c00e8211009e02fc01c40158e5a00340e18073085606a2007c0551fb50036031808d001a496c396809b001e05f400a80cf0d92017405c841b252e06cc74e81cf1dc90056006809501ad003e00d800f001a045c04c400f801a0254006809b00fa027c00780050926005409883fd020a10ca00ac00f000a003404f800d013601f421d80591cfe067c06d82a50115003e006809f24b601f40128027001e1cb40038014801f003403e843b00b2031c3568e7f229e0ae40074027a4b6003404d807d0876136402c802707fa46a484780f701e9009e01580b107f2061c149813302be047a012c00d013e496c04d807d03a6001c00a813107fa114c41f40159cfa39cc39f8e70801b0034013876724b60234012872d00ba034c04c80230036013400381ff1c8a00540848e7c804f023492d872d25de01740698025001a000405c8099083605cc0b68027048a49ec12580d7059e05fc02583e3039a10c40604027876e12840434025801a125c92d910d004a0eb48a58077001d0096006849724b644343b3802500b2008c39680270832084c13b801b01ba1aa40708030804f009492d800d092e44343b3803d00b2008c0ff8027000e006c02640278e5a1b2424b910d00463db4722801b019e042401f841b252e041c0974025801a008c24b801b0836496c21d83ad0aaa029c21c83d307fa084c06e86a90d92047400e81530422001c05f8e7c801b496c00680230b42034c1e68025076e155407f801b090a) (ReplayFast.packedGroup 5 0x10c00140238006008c01f4031804600c2019c0230201001e0038002805f008c9bd400b8046002a016c0230e6500ae011909e8053008c06e40278212000a012c1e50005007e0878002803b043400140178206000a009c1eb0005004600180070041003e0018e3b021239ca004c003004e38f2001c0230012000c02c800f159a177400d801f003a026407188c100722aac38f8424801f008c004801b00dd000e02e80230036002400680850026034c00780c700560e6400180110ae63e1c7dd83b10df2297a008c05d0046002400980d301d2006c093400380ba008c00d80090026034c00680e9001e031c0158721010a007c00e911b0dc6000c7de868f0021004e02e80e90012004c20b80a700ba00240748013018e003e02e802301d2003c0044013804601c410d801b0012003404280eb005615ac09340098046006c00f85c100ba008c00d801f003a002455786b70bba009445b8799109a00d402f8463116a1e5c3ff88b3108200dc042801300521ccc01680d10ea600bc54688d100661a4c345868514ce101401d8ab109da03b406580550e3a057c00b840906fa1c2c54e403b827a06c4274846b0cd61ba2019c0230036007c00e8009155e1adc2ee8025116e1e64426803500be221c459882f0052126c4688f69228a1b5c01980a50c4211ac410906708de13ac8b84025804601740148733001200748008867081247bc54e401380460024557801b003e0074009806b01a1004e011800900521ccc009872123e22a72009c05d004600bc014873300e2015c004801b006e021402080670806007c55885b9155e177400e86b7093640cc45988b5116e004c41788410f6a1e5c3cc803b09ca00d42318559008e0334378851102261d243a68451153a19a401e80d90302009403440478046006c00f85b9003a1adc341867f21063da427e8fb28083008c02e8009155e00a4399801b003e007427680810b8201ac06892bf0e221a0c062845108e23da42ac84c5105900a602e8023003600dc0428009003e007429885db0e3e15bc01680d1005e17040208aaf093640cc01c88b301c620bc3da803b09ca139c1078ab100b601ec06480288083008c02e801b001200dc042871f0bb62a342838a9d083e07840718aaf0073008c00d801f003a1adc331402d8046002400d801f005a007201bc023006e0024031871f0036007c2e085db003a2abc24d86b7206622cc45a88b7117220bc3da87970f32013427284e7006a2ac42318041007211440294041804600dc38f800900361bc43a4874d0cd229441c6809f00a100de0118733006e0024557801d003608fc00f403b8046006c00f80090b82)) (q (ReplayFast.packedGroup 3 0xbc00183750039003600180770039002e00181770039002600191eb0039001600380090e8239ec0138e428007007c00e8007004a006c006802d0e5a00d43be8033000600840118e4500ca018400b802702be0e347568e7d008a00ac014800b0ec20bec09f4003804a006c003801f003a0034016872d0066004401a877d002601240018359082622d43ff80370ad201b400280231c8a0194030801702be0e342fc836505fa317a01bc007004a007c006872d00663d7201ac00d004a1cb4016871f000e3dd2012c08d0039001e003801c803f018c00ec02500390036012800d003b006c04240098012007c00e8e1e8007) (q (ReplayFast.packedGroup 2 0x1c008801300120012003c01f0012001c009800e8003000401292c48007007c005855f00050006000801d076a0032008c001003a007c00580728003005c00880150002056a004c0150012006c015400180220024000800b0006005400c40178016007400f8064802b002c01840138016005400e40118012) (ReplayFast.packedGroup 0 0xa0004001400588f20012000c001000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30137 : (runProg 6 (evenMask 217) (s30137,get4 s30137 0) p30137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5488,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6660,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3823,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1095,Z4819,Z1095,Z1095⟩,⟨(R u100 Z1854 100),(R Z5634 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2726 113),Z6986,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z356,(R Z4058 u20 20),Z356,Z356⟩,⟨(R u29 Z1261 29),(R Z4962 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2147,(R Z5817 u103 103),Z2147,Z2147⟩,⟨Z2965,Z7360,Z2965,Z2965⟩⟩,⟨⟨Z554,Z4379,Z554,Z554⟩,⟨Z1407,(R Z5338 u20 20),Z1407,Z1407⟩,⟨Z2275,Z6244,Z2275,Z2275⟩,⟨(R (R Z3314 u120 120) u127 127),Z7714,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z4693 u120 120),Z933,Z933⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5528 u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2525 49),Z6726,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,⟨(R Z1142 u88 88),(R Z4841 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1886 45),Z5673,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2780,Z7034,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z421 1),Z4096,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1323,(R Z4987 u120 120),Z1323,Z1323⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7560 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z576 16),Z4450,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1432 60),(R (R Z5369 u20 20) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2318 109),Z6424,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z7779,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,Z4744,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6825 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z263,Z3976,Z263,Z263⟩,⟨Z1165,(R Z4872 u120 120),Z1165,Z1165⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z7214 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4262 u20 20),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1350,Z5022,Z1350,Z1350⟩,⟨Z2209,Z6036,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R Z7637 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z607,Z4517,Z607,Z607⟩,⟨(R u29 Z1468 29),(R (R Z5413 u20 20) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6492 u64 64) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3455,Z7835,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,Z4799,Z1035,Z1035⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6912,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4020 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1200,(R Z4937 u20 20),Z1200,Z1200⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5736,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2916 u61 61),Z7284,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z522,Z4318,Z522,Z522⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨Z2240,Z6148,Z2240,Z2240⟩,⟨(R Z3183 u61 61),(R Z7674 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4540 u120 120),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1497 93),Z5443,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6564,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R Z4635 u103 103) u120 120),Z908,Z908⟩,⟨Z1553,(R Z5499 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6676,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3830,Z173,Z173⟩,⟨Z1108,Z4824,Z1108,Z1108⟩,⟨(R u100 Z1858 100),Z5641,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2743,Z6997,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z364 16),Z4066,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1286 93),Z4970,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5826 u103 103),Z2156,Z2156⟩,⟨Z2979,Z7390,Z2979,Z2979⟩⟩,⟨⟨Z562,Z4403,Z562,Z562⟩,⟨Z1411,(R Z5345 u20 20),Z1411,Z1411⟩,⟨(R u100 Z2283 100),Z6272,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3318,Z7720,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z4702,Z954,Z954⟩,⟨(R u16 Z1620 16),Z5536,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2531 49),Z6748,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R Z4845 u120 120),Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5680 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2784 u120 120),(R Z7114 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z4996,Z1330,Z1330⟩,⟨Z2185,Z5980,Z2185,Z2185⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7571 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z580,Z4462,Z580,Z580⟩,⟨Z1442,(R (R Z5391 u20 20) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z7821,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z4749,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6832,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3994,Z276,Z276⟩,⟨Z1171,(R Z4878 u103 103),Z1171,Z1171⟩,⟨Z1993,Z5719,Z1993,Z1993⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7233 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R Z4280 u20 20),Z495,Z495⟩,⟨Z1356,Z5027,Z1356,Z1356⟩,⟨Z2215,Z6060,Z2215,Z2215⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7641 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4522 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6512,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3471,(R Z7841 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),Z4804,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2628,Z6952,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u15 15),Z4028,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1209,(R Z4943 u20 20),Z1209,Z1209⟩,⟨(R u45 Z2089 45),(R Z5743 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2933 113),Z7290,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z534 u15 15),Z4336,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1385,(R Z5321 u20 20),Z1385,Z1385⟩,⟨(R u60 Z2245 60),Z6184,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3207,(R Z7680 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4591 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6584,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z4644 u103 103),Z924,Z924⟩,⟨(R u29 Z1564 29),(R Z5513 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3854,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1117,(R Z4830 u103 103),Z1117,Z1117⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5654,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2749,Z7020,Z2749,Z2749⟩⟩,⟨⟨Z380,Z4075,Z380,Z380⟩,⟨Z1304,(R Z4975 u120 120),Z1304,Z1304⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨Z2991,(R Z7506 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z568,Z4414,Z568,Z568⟩,⟨Z1416,(R Z5354 u20 20),Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6376,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,Z7725,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R Z4735 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1645,(R Z5551 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z6772,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,Z4852,Z1151,Z1151⟩,⟨(R Z1945 u40 40),(R Z5685 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2791,Z7126,Z2791,Z2791⟩⟩,⟨⟨(R Z455 u77 77),(R Z4106 u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1337,Z5003,Z1337,Z1337⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),Z7625,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z585,Z4490,Z585,Z585⟩,⟨Z1450,(R Z5398 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R Z6456 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,Z7825,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1018,(R Z4788 u20 20),Z1018,Z1018⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,Z4005,Z286,Z286⟩,⟨Z1187,(R Z4885 u120 120),Z1187,Z1187⟩,⟨(R Z1998 u40 40),(R Z5725 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2844,(R (R Z7237 u64 64) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z505,(R Z4294 u20 20),Z505,Z505⟩,⟨Z1360,(R (R Z5032 u103 103) u120 120),Z1360,Z1360⟩,⟨Z2229,Z6080,Z2229,Z2229⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7654 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4528,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1485 93),Z5431,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6528,Z2382,Z2382⟩,⟨Z3495,Z7846,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),Z4808,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5620,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2664 100),(R Z6971 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4034 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1216,(R Z4947 u20 20),Z1216,Z1216⟩,⟨(R u109 Z2116 109),(R Z5790 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R Z7336 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z542,Z4352,Z542,Z542⟩,⟨Z1391,(R Z5327 u20 20),Z1391,Z1391⟩,⟨(R u60 Z2254 60),Z6200,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7685 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4606 u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5460 u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2473,(R Z6600 u64 64),Z2473,Z2473⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4666,Z928,Z928⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6712 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1131,(R Z4834 u120 120),Z1131,Z1131⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨Z2757,Z7028,Z2757,Z2757⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4088,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1311,(R Z4983 u103 103),Z1311,Z1311⟩,⟨Z2175,(R Z5853 u120 120),Z2175,Z2175⟩,⟨(R Z2996 u124 124),Z7535,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4438 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1423 60),(R Z5364 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6404 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3335,(R Z7731 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4739,Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5559 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6814,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3885,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1156,Z4857,Z1156,Z1156⟩,⟨(R Z1950 u40 40),Z5693,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2796 63),(R Z7172 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4254 u20 20),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1346,Z5007,Z1346,Z1346⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z7630,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z599,Z4495,Z599,Z599⟩,⟨(R Z1461 u124 124),(R (R Z5404 u20 20) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2334 45),(R Z6476 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,Z7830,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z4793 u20 20),Z1025,Z1025⟩,⟨(R u100 Z1749 100),Z5593,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2605 113),Z6879,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4015,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1196 u88 88),Z4892,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,(R Z5730 u103 103),Z2003,Z2003⟩,⟨(R (R Z2864 u40 40) u64 64),Z7245,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4300 u20 20) u120 120),Z509,Z509⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3158,(R Z7668 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z767 79),Z4535,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1490 93),Z5437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z6548,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3501,(R Z7850 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z4814,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5628 u103 103) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2705 u61 61),(R Z6978 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z349 u103 103),Z4042,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1224 u20 20),Z4957,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2136,(R Z5803 u120 120),Z2136,Z2136⟩,⟨(R u60 Z2958 60),Z7344,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z546,Z4370,Z546,Z546⟩,⟨Z1400,(R (R Z5332 u20 20) u103 103),Z1400,Z1400⟩,⟨Z2269,Z6220,Z2269,Z2269⟩,⟨Z3306,Z7698,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4615,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5479,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),Z6644,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z4631 u103 103),Z883,Z883⟩,⟨(R u93 Z1533 93),Z5494,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6664,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3826,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1096,Z4820,Z1096,Z1096⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5636,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2734,Z6987,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z358 16),(R Z4059 u20 20),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1266 29),Z4966,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2150,(R (R Z5819 u103 103) u120 120),Z2150,Z2150⟩,⟨Z2966,Z7379,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z555 79),(R Z4390 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1408,(R Z5341 u20 20),Z1408,Z1408⟩,⟨(R u100 Z2277 100),(R Z6248 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7715,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R Z4694 u120 120),Z934,Z934⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6728,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨(R Z1143 u88 88),Z4842,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1894,Z5674,Z1894,Z1894⟩,⟨(R Z2781 u120 120),(R Z7035 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z429 u13 13),Z4098,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R Z7563 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4451,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1434 u20 20),(R Z5384 u20 20),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7789,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4745,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5568 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6826 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z264 14),(R Z3986 u20 20),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1167,Z4874,Z1167,Z1167⟩,⟨Z1975,(R Z5703 u120 120),Z1975,Z1975⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7223,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z483,(R Z4266 u20 20),Z483,Z483⟩,⟨Z1353,Z5023,Z1353,Z1353⟩,⟨Z2210,Z6040,Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R Z7638 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z611,Z4518,Z611,Z611⟩,⟨(R u29 Z1469 29),Z5418,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6496,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3456,(R Z7836 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),Z4800,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,Z5602,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6914,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,⟨Z1203,(R Z4938 u20 20),Z1203,Z1203⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5738,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,Z4322,Z528,Z528⟩,⟨Z1382,(R Z5052 u120 120),Z1382,Z1382⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨Z3195,(R Z7676 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4546,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5446 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6568 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,(R (R Z4636 u103 103) u120 120),Z920,Z920⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3831,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1111,Z4826,Z1111,Z1111⟩,⟨(R u100 Z1859 100),(R Z5643 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2746,Z7016,Z2746,Z2746⟩⟩,⟨⟨Z365,Z4068,Z365,Z365⟩,⟨(R u93 Z1287 93),(R Z4971 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R (R Z5828 u103 103) u120 120),Z2158,Z2158⟩,⟨Z2982,(R Z7394 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨Z1412,(R Z5346 u20 20),Z1412,Z1412⟩,⟨(R u100 Z2286 100),Z6280,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4704,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),Z5537,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),Z6753,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),Z4847,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5681 u103 103),Z1924,Z1924⟩,⟨Z2785,(R Z7115 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,Z4997,Z1333,Z1333⟩,⟨Z2186,(R Z5984 u88 88),Z2186,Z2186⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7577 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z582 16),Z4470,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1444,(R (R Z5392 u20 20) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7822 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,(R Z4784 u20 20),Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5577 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6837,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3998,Z277,Z277⟩,⟨Z1172,(R (R Z4879 u103 103) u120 120),Z1172,Z1172⟩,⟨Z1994,Z5720,Z1994,Z1994⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7234 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z499,(R (R Z4282 u20 20) u103 103),Z499,Z499⟩,⟨Z1357,(R Z5029 u103 103),Z1357,Z1357⟩,⟨Z2223,Z6064,Z2223,Z2223⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7646 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4523 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,(R Z7842 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R Z4805 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1789 u36 36),(R Z5617 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u60 Z2633 60),Z6954,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z322 u15 15),Z4030,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1210,(R (R Z4944 u20 20) u103 103),Z1210,Z1210⟩,⟨(R u45 Z2090 45),Z5745,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2934 113),(R Z7291 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4338 u103 103),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1386,(R Z5322 u20 20),Z1386,Z1386⟩,⟨Z2246,(R Z6188 u88 88),Z2246,Z2246⟩,⟨Z3208,(R (R Z7681 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4592 u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5456 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u104 Z2466 104),Z6588,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,Z4652,Z925,Z925⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5515,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6700 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3858,Z181,Z181⟩,⟨Z1119,Z4831,Z1119,Z1119⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5655 u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2750,Z7022,Z2750,Z2750⟩⟩,⟨⟨(R u104 Z383 104),Z4078,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1307,Z4977,Z1307,Z1307⟩,⟨Z2166,(R Z5843 u120 120),Z2166,Z2166⟩,⟨(R Z2993 u124 124),(R Z7509 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨(R u60 Z1417 60),(R Z5357 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6384,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7728,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,Z4736,Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),Z5552,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6777,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3882,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1153,Z4853,Z1153,Z1153⟩,⟨(R Z1946 u40 40),Z5687,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2792 63),Z7165,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z459,(R Z4108 u120 120),Z459,Z459⟩,⟨Z1342,(R Z5004 u103 103),Z1342,Z1342⟩,⟨Z2191,Z6004,Z2191,Z2191⟩,⟨(R Z3051 u127 127),(R Z7626 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,Z4491,Z593,Z593⟩,⟨Z1451,(R (R Z5399 u20 20) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2331 45),(R Z6460 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,Z7827,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R Z4790 u20 20),Z1019,Z1019⟩,⟨(R Z1734 u36 36),Z5589,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z6876,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,⟨Z1192,Z4887,Z1192,Z1192⟩,⟨(R Z1999 u40 40),(R Z5726 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2847,Z7241,Z2847,Z2847⟩⟩,⟨⟨(R Z506 u78 78),(R Z4295 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,(R Z5034 u103 103),Z1362,Z1362⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7656 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4531,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z6532 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R Z7847 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R Z4809 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1846 100),(R Z5621 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2670 100),(R Z6975 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4035 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1217,(R (R Z4948 u20 20) u120 120),Z1217,Z1217⟩,⟨(R u109 Z2121 109),(R Z5791 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2949 60),(R Z7339 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4354 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,(R Z5328 u20 20),Z1394,Z1394⟩,⟨(R u60 Z2258 60),Z6208,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7686 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4607 u120 120),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2475 104),Z6632,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4675,Z930,Z930⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5524 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2522,Z6722,Z2522,Z2522⟩⟩,⟨⟨(R u100 Z185 100),Z3864,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1138,Z4836,Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R Z5659 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2759,Z7029,Z2759,Z2759⟩⟩,⟨⟨Z406,(R Z4090 u103 103),Z406,Z406⟩,⟨Z1315,Z4984,Z1315,Z1315⟩,⟨Z2176,Z5855,Z2176,Z2176⟩,⟨(R Z2998 u124 124),Z7547,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z573,Z4442,Z573,Z573⟩,⟨Z1425,(R (R Z5365 u20 20) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z4740,Z970,Z970⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5560 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6822 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3886,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1158,(R Z4868 u103 103),Z1158,Z1158⟩,⟨(R u104 Z1962 104),(R Z5694 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2797,Z7181,Z2797,Z2797⟩⟩,⟨⟨(R u14 Z472 14),(R Z4256 u20 20),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1347,(R Z5008 u120 120),Z1347,Z1347⟩,⟨Z2203,Z6020,Z2203,Z2203⟩,⟨(R u60 Z3060 60),(R Z7633 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z600,Z4496,Z600,Z600⟩,⟨(R Z1462 u124 124),(R Z5406 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),(R Z6480 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,(R Z4794 u20 20),Z1029,Z1029⟩,⟨(R u100 Z1753 100),(R Z5594 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2612 113),(R Z6880 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z4016,Z296,Z296⟩,⟨(R Z1197 u88 88),(R Z4894 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5732,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7247 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4306 u20 20),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1375,(R Z5043 u120 120),Z1375,Z1375⟩,⟨Z2237,(R Z6124 u88 88),Z2237,Z2237⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7669 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4536,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6552,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3503,(R Z7851 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u93 Z1077 93),Z4815,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5630 u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2708 113),(R Z6979 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,⟨Z1254,(R Z4958 u103 103),Z1254,Z1254⟩,⟨Z2138,Z5805,Z2138,Z2138⟩,⟨(R u60 Z2959 60),Z7346,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z548,Z4374,Z548,Z548⟩,⟨Z1402,(R Z5334 u20 20),Z1402,Z1402⟩,⟨(R u100 Z2270 100),Z6224,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7703,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5481 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),(R Z4632 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5495 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6668,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3827,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1102,Z4821,Z1102,Z1102⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5638,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2737,Z6989,Z2737,Z2737⟩⟩,⟨⟨Z359,Z4062,Z359,Z359⟩,⟨(R u29 Z1267 29),Z4967,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2151,(R Z5823 u103 103),Z2151,Z2151⟩,⟨Z2971,Z7380,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z556 79),Z4399,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1409,(R Z5343 u20 20),Z1409,Z1409⟩,⟨(R u100 Z2279 100),Z6252,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7716,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z4695 u120 120),Z936,Z936⟩,⟨(R u16 Z1612 16),(R Z5534 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z4843,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z5675,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),(R Z7106 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z4993,Z1328,Z1328⟩,⟨Z2183,Z5968,Z2183,Z2183⟩,⟨(R u63 Z3016 63),(R Z7565 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u16 Z578 16),Z4452,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1440,(R Z5385 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,(R Z7793 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,Z4746,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6827 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z267 14),(R Z3988 u20 20),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1169,(R Z4876 u103 103),Z1169,Z1169⟩,⟨Z1989,(R Z5717 u103 103),Z1989,Z1989⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7227 u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z488,(R Z4270 u20 20),Z488,Z488⟩,⟨Z1354,Z5024,Z1354,Z1354⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨(R u60 Z3068 60),(R Z7639 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4519,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5419,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),Z6500,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R Z7839 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),Z4801,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z6915,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4026,Z310,Z310⟩,⟨Z1204,(R Z4939 u20 20),Z1204,Z1204⟩,⟨Z2083,(R Z5739 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7288,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z532,Z4326,Z532,Z532⟩,⟨Z1383,(R Z5316 u20 20),Z1383,Z1383⟩,⟨Z2242,Z6164,Z2242,Z2242⟩,⟨Z3197,(R (R Z7677 u64 64) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4547,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨Z2435,Z6576,Z2435,Z2435⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4642 u103 103),Z921,Z921⟩,⟨(R u29 Z1555 29),(R Z5504 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6684,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3837,Z178,Z178⟩,⟨Z1114,Z4827,Z1114,Z1114⟩,⟨(R u100 Z1860 100),Z5645,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2747,Z7017,Z2747,Z2747⟩⟩,⟨⟨(R u16 Z367 16),Z4070,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1292 93),Z4973,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R Z5830 u103 103),Z2159,Z2159⟩,⟨Z2989,(R Z7501 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z566 16),(R Z4406 u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1413,(R Z5347 u20 20),Z1413,Z1413⟩,⟨(R Z2291 u124 124),Z6284,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3320,Z7723,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),(R Z4714 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5538 u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),Z6757,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z4850,Z1148,Z1148⟩,⟨Z1934,(R Z5682 u103 103),Z1934,Z1934⟩,⟨(R Z2786 u120 120),(R Z7116 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R Z4998 u120 120),Z1335,Z1335⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨(R (R Z3048 u124 124) u127 127),Z7595,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z583 16),Z4471,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1445,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1445,Z1445⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6448 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3363,Z7823,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,(R Z4785 u20 20),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6855 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z4000,Z283,Z283⟩,⟨Z1173,(R Z4881 u103 103),Z1173,Z1173⟩,⟨Z1995,(R Z5721 u120 120),Z1995,Z1995⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7235 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z500,(R Z4286 u20 20),Z500,Z500⟩,⟨Z1358,(R Z5030 u103 103),Z1358,Z1358⟩,⟨Z2224,Z6068,Z2224,Z2224⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7648 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4524 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5427 u120 120),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2361 109),Z6520,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,Z7844,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z4806,Z1042,Z1042⟩,⟨Z1791,Z5618,Z1791,Z1791⟩,⟨(R u60 Z2639 60),Z6956,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u79 Z328 79),Z4031,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1211,(R Z4945 u20 20),Z1211,Z1211⟩,⟨(R u109 Z2110 109),(R Z5748 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z7292 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4340 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1388,(R (R Z5323 u20 20) u120 120),Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6192,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3209,(R Z7683 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4603,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1504 29),Z5458,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2469 104),Z6592,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4655,Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5516,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),Z6704,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3859,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1120,Z4832,Z1120,Z1120⟩,⟨(R u100 Z1864 100),Z5656,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2752,Z7024,Z2752,Z2752⟩⟩,⟨⟨(R u104 Z386 104),Z4079,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1309,Z4980,Z1309,Z1309⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R Z2994 u124 124),(R (R Z7511 u64 64) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4426,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1419,(R Z5358 u20 20),Z1419,Z1419⟩,⟨(R u45 Z2303 45),Z6396,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R Z7729 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z4737,Z967,Z967⟩,⟨(R Z1654 u88 88),Z5553,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6802,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1154,Z4854,Z1154,Z1154⟩,⟨(R Z1947 u40 40),Z5688,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2794,Z7168,Z2794,Z2794⟩⟩,⟨⟨(R u14 Z465 14),Z4114,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1344,Z5005,Z1344,Z1344⟩,⟨Z2197,Z6008,Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7628,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z594,Z4492,Z594,Z594⟩,⟨Z1453,(R Z5401 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2332 45),(R Z6468 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3408,Z7828,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R (R Z4791 u20 20) u103 103),Z1023,Z1023⟩,⟨(R Z1735 u36 36),(R Z5590 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z4007,Z292,Z292⟩,⟨Z1193,Z4889,Z1193,Z1193⟩,⟨(R Z2001 u40 40),(R Z5727 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2853,Z7243,Z2853,Z2853⟩⟩,⟨⟨(R Z507 u78 78),(R Z4296 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1368,Z5036,Z1368,Z1368⟩,⟨Z2232,Z6092,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7658 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4532,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z6536,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3498,(R Z7848 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z4811,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1847 100),Z5623,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6976 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4036 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1221,Z4952,Z1221,Z1221⟩,⟨(R u109 Z2122 109),Z5796,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),(R Z7341 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4356 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1395,(R Z5329 u20 20),Z1395,Z1395⟩,⟨(R u60 Z2261 60),Z6212,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7687 u64 64) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4608 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5475,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2478 104),Z6636,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z4676,Z931,Z931⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6724,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3866,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1139,Z4838,Z1139,Z1139⟩,⟨(R u45 Z1879 45),Z5661,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z7032,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨Z2177,(R Z5858 u120 120),Z2177,Z2177⟩,⟨Z2999,Z7558,Z2999,Z2999⟩⟩,⟨⟨Z574,Z4444,Z574,Z574⟩,⟨(R u60 Z1426 60),(R Z5366 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6412,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7752,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z4742,Z971,Z971⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5561 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6823 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3954,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1160,Z4869,Z1160,Z1160⟩,⟨(R u104 Z1963 104),Z5696,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2804 63),Z7210,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z475,(R Z4258 u20 20),Z475,Z475⟩,⟨Z1348,Z5010,Z1348,Z1348⟩,⟨Z2204,Z6024,Z2204,Z2204⟩,⟨(R u60 Z3061 60),(R Z7634 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z601,(R Z4500 u120 120),Z601,Z601⟩,⟨(R Z1463 u124 124),(R (R Z5408 u20 20) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6484 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3451,(R Z7832 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,(R (R Z4795 u20 20) u120 120),Z1030,Z1030⟩,⟨(R u100 Z1754 100),Z5599,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2613 113),Z6881,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4018 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1198 u88 88),Z4896,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5733,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7273,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4308 u20 20),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1378,Z5045,Z1378,Z1378⟩,⟨Z2238,Z6132,Z2238,Z2238⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7671 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4538 u120 120),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5439 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6556,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,(R Z7852 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3816,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),Z4817,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1852 100),Z5632,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2713 113),(R Z6980 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z4044,Z354,Z354⟩,⟨(R u29 Z1255 29),Z4960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2144,(R Z5807 u120 120),Z2144,Z2144⟩,⟨(R u60 Z2961 60),Z7349,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4376,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1405,(R Z5335 u20 20),Z1405,Z1405⟩,⟨Z2272,Z6228,Z2272,Z2272⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7712,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4626 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5482 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6652 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),(R (R Z4634 u103 103) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1552 u78 78),Z5497,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R Z6672 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3829,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1107,(R Z4822 u120 120),Z1107,Z1107⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5639 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2738,Z6990,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z361 16),Z4064,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1281 93),Z4968,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2154,(R (R Z5824 u103 103) u120 120),Z2154,Z2154⟩,⟨Z2978,Z7381,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z557 79),Z4402,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1410,(R (R Z5344 u20 20) u103 103),Z1410,Z1410⟩,⟨Z2281,Z6256,Z2281,Z2281⟩,⟨Z3317,(R Z7717 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z953,(R Z4696 u120 120),Z953,Z953⟩,⟨(R u16 Z1614 16),Z5535,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u49 Z2530 49),Z6745,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3876,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1145 u88 88),Z4844,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5676 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R Z7107 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R Z4994 u103 103),Z1329,Z1329⟩,⟨Z2184,Z5976,Z2184,Z2184⟩,⟨(R u63 Z3018 63),(R Z7567 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z579,(R Z4454 u120 120),Z579,Z579⟩,⟨Z1441,(R Z5388 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3355,Z7820,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z984,(R Z4747 u120 120),Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5573 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3990,Z270,Z270⟩,⟨Z1170,(R Z4877 u103 103),Z1170,Z1170⟩,⟨Z1990,Z5718,Z1990,Z1990⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7232 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z489,(R Z4278 u20 20),Z489,Z489⟩,⟨Z1355,(R Z5025 u120 120),Z1355,Z1355⟩,⟨Z2214,(R Z6056 u88 88),Z2214,Z2214⟩,⟨(R u60 Z3072 60),(R Z7640 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4520,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6508,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3469,Z7840,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z4802,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1783,(R Z5604 u120 120),Z1783,Z1783⟩,⟨Z2626,Z6948,Z2626,Z2626⟩⟩,⟨⟨Z316,Z4027,Z316,Z316⟩,⟨Z1205,(R Z4941 u20 20),Z1205,Z1205⟩,⟨(R u45 Z2084 45),Z5741,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z7289 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z533 u15 15),Z4334,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1384,(R Z5318 u20 20),Z1384,Z1384⟩,⟨Z2243,Z6172,Z2243,Z2243⟩,⟨Z3198,(R Z7679 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4548,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2442 16),Z6580,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R Z4643 u103 103),Z923,Z923⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5510,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2515 113),Z6692,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z179,Z3847,Z179,Z179⟩,⟨Z1116,Z4829,Z1116,Z1116⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5648 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2748,Z7019,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z370 16),Z4074,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1293 93),Z4974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,(R Z5839 u120 120),Z2161,Z2161⟩,⟨Z2990,(R Z7505 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z567,(R Z4408 u120 120),Z567,Z567⟩,⟨Z1414,(R Z5350 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z6356 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,Z7724,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z4716 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1639,Z5540,Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z6760,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,(R Z4851 u103 103),Z1149,Z1149⟩,⟨Z1943,(R (R Z5683 u103 103) u120 120),Z1943,Z1943⟩,⟨Z2787,(R (R Z7117 u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4104,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,Z5000,Z1336,Z1336⟩,⟨Z2188,Z5992,Z2188,Z2188⟩,⟨(R Z3049 u124 124),Z7614,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4483 u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1447,(R Z5397 u20 20),Z1447,Z1447⟩,⟨Z2329,(R Z6452 u88 88),Z2329,Z2329⟩,⟨Z3375,Z7824,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3726,Z87,Z87⟩,⟨Z1017,(R Z4787 u20 20),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5582 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6867,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1186,Z4884,Z1186,Z1186⟩,⟨Z1996,Z5723,Z1996,Z1996⟩,⟨Z2841,(R Z7236 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z501,(R Z4290 u20 20),Z501,Z501⟩,⟨Z1359,(R Z5031 u103 103),Z1359,Z1359⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7653 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4526,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1484 93),Z5429,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3491,(R Z7845 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4807,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5619,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6969,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,⟨Z1215,(R Z4946 u20 20),Z1215,Z1215⟩,⟨(R u109 Z2115 109),(R Z5789 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7334 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z541,Z4350,Z541,Z541⟩,⟨Z1389,(R Z5325 u20 20),Z1389,Z1389⟩,⟨(R u60 Z2252 60),Z6196,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7684 u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4604,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2472 104),Z6596,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z4656,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z5517 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3860,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1128,Z4833,Z1128,Z1128⟩,⟨(R u100 Z1868 100),Z5657,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2754,Z7025,Z2754,Z2754⟩⟩,⟨⟨(R u104 Z392 104),Z4080,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1310,Z4982,Z1310,Z1310⟩,⟨Z2172,(R Z5848 u120 120),Z2172,Z2172⟩,⟨(R Z2995 u124 124),Z7517,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4434,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1420 60),(R (R Z5359 u20 20) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R Z6400 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7730,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z968,Z4738,Z968,Z968⟩,⟨(R Z1655 u80 80),Z5554,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6805 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1155,(R Z4855 u120 120),Z1155,Z1155⟩,⟨(R Z1948 u40 40),(R Z5689 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2795 63),(R Z7169 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4116,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1345,Z5006,Z1345,Z1345⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u60 Z3055 60),(R Z7629 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨Z1456,(R Z5403 u20 20),Z1456,Z1456⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6472 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3417,(R Z7829 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,(R Z4792 u20 20),Z1024,Z1024⟩,⟨(R Z1736 u36 36),Z5592,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),Z6878,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4008,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1195 u88 88),(R Z4890 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z5728 u103 103) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7244,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4298 u20 20) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1369,Z5037,Z1369,Z1369⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7667 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4534,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1489 93),(R Z5435 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6544,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,Z7849,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4813,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5627 u103 103),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2682 49),(R Z6977 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4041,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1222 u20 20),Z4955,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2133,Z5802,Z2133,Z2133⟩,⟨Z2956,(R (R Z7342 u64 64) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u79 Z545 79),Z4362,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1396,(R Z5331 u20 20),Z1396,Z1396⟩,⟨(R Z2264 u36 36),Z6216,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7695,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4614,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),Z6640,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4686,Z932,Z932⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5527,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2524 49),Z6725,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3868,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1140,Z4840,Z1140,Z1140⟩,⟨(R u45 Z1885 45),(R Z5672 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2778,(R Z7033 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z420 1),Z4094,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨Z2178,(R Z5864 u120 120),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7559,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z575,Z4448,Z575,Z575⟩,⟨(R u60 Z1429 60),(R Z5368 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,Z7761,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z4743 u103 103),Z972,Z972⟩,⟨Z1659,(R (R Z5562 u103 103) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R Z6824 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3974,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1161,Z4871,Z1161,Z1161⟩,⟨(R u104 Z1966 104),(R Z5698 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2805 63),Z7212,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4260 u20 20),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1349,(R Z5021 u103 103),Z1349,Z1349⟩,⟨Z2207,(R Z6028 u64 64),Z2207,Z2207⟩,⟨(R u60 Z3062 60),(R Z7636 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z605,Z4506,Z605,Z605⟩,⟨(R Z1465 u124 124),(R Z5410 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2337 45),(R Z6488 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3452,Z7833,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,(R Z4797 u20 20),Z1031,Z1031⟩,⟨Z1756,(R Z5600 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z6883 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4019 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1199 u88 88),(R Z4899 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2071 104),(R Z5734 u120 120),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2895 49),Z7276,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨Z1380,(R Z5047 u120 120),Z1380,Z1380⟩,⟨Z2239,Z6136,Z2239,Z2239⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7673 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4539 u120 120),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3817,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u93 Z1083 93),(R Z4818 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1853 100),Z5633,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2714 113),Z6985,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4057 u20 20),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1260 29),Z4961,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2145,Z5809,Z2145,Z2145⟩,⟨(R u60 Z2962 60),Z7351,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4378,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R (R Z5336 u20 20) u120 120),Z1406,Z1406⟩,⟨(R u100 Z2273 100),(R Z6232 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7713,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5483 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30137 ok30137)
