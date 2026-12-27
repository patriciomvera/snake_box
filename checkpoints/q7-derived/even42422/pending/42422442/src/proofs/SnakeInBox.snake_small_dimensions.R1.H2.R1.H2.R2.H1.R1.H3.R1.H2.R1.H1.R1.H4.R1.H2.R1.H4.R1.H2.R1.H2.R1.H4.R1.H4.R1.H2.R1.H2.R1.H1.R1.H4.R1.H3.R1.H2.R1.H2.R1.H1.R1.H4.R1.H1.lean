import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277145) (lf 9002983976757023670310) (lf 548869)) (node (lf 999886538786652302) (lf 1008893187614048272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117661100425350) (lf 698139315498287116) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925315) (lf 1044912086343614476) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 79169669586960) (lf 8707836088069808390212) (lf 84122371432581)) (node (lf 59926672416805) (lf 783709902878392344) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920481182422974478) (lf 90170355744804) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 95668115365934) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 630578723212591112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135255501242552) (lf 91270471270436) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 7822230220957885309060) (lf 918839888039215168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 810743595270570030) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 74775381016584) (lf 1728715) (lf 1728715)) (node (lf 3457327) (lf 134155988795496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3195235) (lf 936856480001851440) (lf 1597587)) (node (lf 125906229436549) (lf 810727102596153360) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 747675606019432462) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 107212988153880) (lf 8560262142076933308496) (lf 24740957921293)) (node (lf 1433647) (lf 1008889885857742872) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1044926383417786406) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973843152) (lf 8560181044298291658772) (lf 15973843152) (lf 15973843152))) (node (node (lf 114908697059465) (lf 117658684211286) (lf 114908697059465) (lf 114908697059465)) (node (lf 7986372631) (lf 864790095105359924) (lf 7986372631) (lf 7986372631)) (node (lf 135804116066455) (lf 9002677715489687502856) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 130853024677926) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 116561319460936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516143) (lf 8265096203806836424750) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 7969885227341442498568) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 747687706687225892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3162487) (lf 1071975465952673840) (lf 10000375941)) (node (lf 3288653861) (lf 8265060158517142978576) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 10066550806) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 9530507278) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479126669) (lf 1008895936929988632) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 7084324429206577840156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 891813885987192859) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 7305649325995941199894) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 954857689941966892) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 963882481047224396) (lf 3825639449) (lf 3825639449)) (node (lf 48933972287513) (lf 108860778528776) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375377) (lf 108863999754296) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 1008922875703066708) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304824) (lf 8265105214304626065460) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 9076770936559321677832) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 9076689887159191650340) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 734170311808974864) (lf 7969930289725995352120) (lf 11208351879)) (node (lf 3825606665) (lf 864778000074801176) (lf 3825606665) (lf 3825606665)) (node (lf 121509793800333) (lf 12349300792) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 8560181040999756775438) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 87420906365067) (lf 918820090991370268) (lf 87420906365067) (lf 87420906365067)) (node (lf 434227) (lf 7896017197248293535772) (lf 434227) (lf 434227)) (node (lf 119311307415701) (lf 1107994370387132486) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 7969876227838769135638) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 878307492533633076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 738665114269679624) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 114362497499206) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 6346382602065745772560) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1008923970718318664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 9395634188) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490127) (lf 7969822193439333613606) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1062940780115361830) (lf 1138821)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 85221546786828) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 7674674273965792755724) (lf 1597603) (lf 1597603))) (node (node (lf 83572078723204) (lf 954852740864573456) (lf 7969930297422576746566) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 8264925054926368129048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 972867689868099620) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 135249863294996) (lf 1958119) (lf 1958119))) (node (node (lf 26939175837705) (lf 105564056305728) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 94568603779116) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 7231763262812585050120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711438234393477180) (lf 108862657576996) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 87421443301523) (lf 954870336271843392) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 7527136368864564609070) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 7969822176946659196936) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 135255768875116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 107760730013744) (lf 1409359877)) (node (lf 1026919682161262724) (lf 8264952072126085890064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852041) (lf 936833944174329870) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 82472901722126) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 864780748853870616) (lf 9076843033735778336848) (lf 42334217805837)) (node (lf 61026184060967) (lf 7896161310237346398232) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 101165472088112) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 10066722838) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 123155906297923) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544570687510) (lf 963869286907691060) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9076770979996205891734) (lf 7231799291609604079624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 12348489776) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 123158389325896) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226783) (lf 7822284277342989189172) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9002902895471056437256) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1044925280483147812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 127551939608624) (lf 13221666949)) (node (lf 3825606695) (lf 711654513232281624) (lf 3825606695) (lf 3825606695)) (node (lf 100344237589254090412032012) (lf 747682760361295894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 6789149494732342476814) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 86871888125980) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 7895981168451274506268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 747680004737122326) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 963877534184423468) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 1008923974879150166) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509781) (lf 129751499767816) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522833) (lf 129754720993336) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 1008923977362178134) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 1008911876090298432) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1044909888931430408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375433) (lf 9002983975657512042532) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 89620802043920) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 10920724719606016802824) (lf 963857191877132312) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 8707800064226900869260) (lf 13288824902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 8560262105793049591822) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938927759) (lf 954870333855924252) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089970077883973778) (lf 7822284264148849655836) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 1071971070926241872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896633) (lf 7969885235038023893014) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525703317) (lf 918833290969448500) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 7305658325498614562824) (lf 778267) (lf 778267)) (node (lf 3195173) (lf 134153707094086) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 702640711539064848) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026937276964839618) (lf 8265105231896812109908) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 942147) (lf 118756651761676) (lf 942147) (lf 942147)) (node (lf 3391829) (lf 828753599491670054) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 891813885987192880) (lf 1138823)) (node (lf 1400995) (lf 6641611572038928285712) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 936833944040112140) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 7969876222341210996748) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 936857582734803014) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 8264952076524132401176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223433) (lf 1107975678689460260) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 972858889278455828) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035244958226898321416) (lf 10603790403) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759956) (lf 1008900885134966828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 8781289765007005958152) (lf 122610110881991) (lf 122610110881991)) (node (lf 16510599358) (lf 134151425392676) (lf 16510599358) (lf 16510599358))) (node (node (lf 118207768879239) (lf 1008911880586788928) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 918829986596061230) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 7674728314962298044424) (lf 6510321693) (lf 6510321693)) (node (lf 3359031) (lf 16509829238) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 1062958370958917680) (lf 4630618117)) (node (lf 6912532487) (lf 7896071233846752313360) (lf 6912532487) (lf 6912532487)) (node (lf 630859) (lf 9932333076) (lf 630859) (lf 630859)) (node (lf 9003074085041038983332) (lf 9529851918) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 83567716098072) (lf 112709673787531) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 783713207050420252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102158438002440724053245970) (lf 118757658394672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 114359276273686) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 810742495423397932) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 954868684722700352) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 8559964864919107715080) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 14496235568) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 963882476215304227) (lf 48929945329673) (lf 48929945329673)) (node (lf 70922862534705) (lf 954862082686779444) (lf 70922862534705) (lf 70922862534705)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (node (lf 3473729) (lf 7305739405685070168100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 7305793459875714990136) (lf 4764803079)) (node (lf 7046897703) (lf 7084252369413516525592) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114897932) (lf 936833944711200790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 972855590743572494) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046280383705464964) (lf 810737553593761820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 783712101901647900) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 1062957274601717828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1103514964915290292) (lf 972859988790083606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 499739) (lf 7822203208151649861676) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 6125057697579801018376) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293461) (lf 114362363281476) (lf 3293461) (lf 3293461))) (node (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 12987084341976316444752) (lf 1098953084459974664) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3391821) (lf 1044925282094219300) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209159) (lf 774698305241579536) (lf 891820486949388356) (lf 40133852209159)) (node (lf 11611234443) (lf 7084324427007554584600) (lf 11611234443) (lf 11611234443)) (node (lf 6376005703) (lf 15838576667) (lf 6376005703) (lf 6376005703)) (node (lf 13429720636300764741676) (lf 675621311187435540) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 711647915559436422) (lf 1008892084880695324) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412517) (lf 954848888547246108) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1062977065811017832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580633) (lf 8707800033984021921814) (lf 16443580633) (lf 16443580633))) (node (node (lf 99516339626117) (lf 963869287243235380) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 1008900880974020652) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 747672313524437000) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391789) (lf 129756331606096) (lf 3391789) (lf 3391789))) (node (node (lf 121508719730837) (lf 774706006990356496) (lf 121508719730837) (lf 121508719730837)) (node (lf 8412670172895966150788) (lf 747682759421771784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 9396289548) (lf 1990885) (lf 1990885)) (node (lf 3539285) (lf 8560181054193896308774) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1098979471933243440) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 7822203192758487072784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 1071941932861472780) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 8707908146763358076998) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 7896071238244798824472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 828753601303609382) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906709713) (lf 7674674278363839266836) (lf 15906709713) (lf 15906709713))) (node (node (lf 10035389090457605750792) (lf 112163273556044) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825623079) (lf 918829992099020846) (lf 3825623079) (lf 3825623079)) (node (lf 135804116164807) (lf 7305577260705321746440) (lf 135804116164807) (lf 135804116164807)) (node (lf 211114890362944) (lf 101166210285606) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 7895918115861830975622) (lf 112155286896707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864795044384964764) (lf 7822338317239982850094) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761933) (lf 9002893888271801679880) (lf 761933) (lf 761933)) (node (lf 3506487) (lf 7969741127546529169444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 972891874627551280) (lf 9463472261)) (node (lf 126455515504802) (lf 963849490866438160) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053954476615417994) (lf 936833944576983060) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 114358739402766) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 918841536568459288) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 918821195871780892) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215443) (lf 134150821412912) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 134150485868566) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161191059) (lf 107213927022636) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 116558836432968) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 91268592222216) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 16375513136) (lf 3211529) (lf 3211529))) (node (node (lf 10330573011789929414664) (lf 1008918473160097859) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11806492703664705601584) (lf 7896125296833490157620) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15101321375) (lf 936823497874341896) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 7969876235535350530084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 882806690624864312) (lf 10134560903)) (node (lf 7046832165) (lf 8264843990133075312664) (lf 7046832165) (lf 7046832165)) (node (lf 121510062301381) (lf 11007123492) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 7969876223440722624526) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 8264925057125391384604) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 972886381565771846) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 7674674279463350894614) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 1008901980485607470) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 810742495758942252) (lf 417835) (lf 417835)) (node (lf 14564368537) (lf 7969732104954111623176) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 130855037943876) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667656) (lf 7822104113566684741648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1728707) (lf 963882476215304264) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 7969633027961332547596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359055) (lf 1044926379994775590) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899086345) (lf 864780748316999696) (lf 9002947964452679057476) (lf 4899086345)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449698319) (lf 16510050422) (lf 7449698319) (lf 7449698319)) (node (lf 15906676941) (lf 101165002326036) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206178758790) (lf 94568940027948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 6789032397843495747592) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306680024) (lf 972859991474765846) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7822122132367603810436) (lf 1008913530995081268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 972852292208689160) (lf 1810587) (lf 1810587)) (node (lf 3522861) (lf 129756868477016) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873420) (lf 86871082860560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5839052807) (lf 891797947497889800) (lf 5839052807) (lf 5839052807)) (node (lf 1990887) (lf 747674507178983436) (lf 1990887) (lf 1990887)) (node (lf 3473751) (lf 936839990548758566) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 972868787567788070) (lf 548883)) (node (lf 999903581552459926) (lf 6420241635954756255760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457193447558) (lf 10403020812) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925283) (lf 1062926485121531916) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 107212047974416) (lf 972885280242204740) (lf 684626317392527492)) (node (lf 59926672416781) (lf 7527055291976643887128) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407054862) (lf 828752501791981604) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1648378493627318318) (lf 127553281785876) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 26939175854089) (lf 107214061944878) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 783720903766032428) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 78074452492296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134155989614776) (lf 11006246948) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1237015) (lf 918839882200670272) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 7231952413996934955016) (lf 1728667) (lf 1728667)) (node (lf 3506479) (lf 135255500439656) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 972885277557686320) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 7527082309176361648144) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 747682759824424974) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1044912087954685964) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 774708756306296856) (lf 8707836094666878156880) (lf 42333143965709)) (node (lf 26941189349415) (lf 7822338305145354944536) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432081) (lf 1062940781927301158) (lf 14027432081) (lf 14027432081)) (node (lf 15973810384) (lf 891794098670321684) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697043081) (lf 117658348077123) (lf 114908697043081) (lf 114908697043081)) (node (lf 7986274327) (lf 98966650290228) (lf 7986274327) (lf 7986274327)) (node (lf 9076798002144061571270) (lf 82472499068936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 134151559610406) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 117653516124227) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 8265105211006091182126) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 828752495148138532) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 1108004263508508720) (lf 11074117765)) (node (lf 3825524773) (lf 7896161305839299887120) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162573) (lf 10403102742) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 738668407435853838) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 1008889885857701912) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 774704902646890524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 891813891691561016) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 7969732112650693017622) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496403) (lf 954857684640227372) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 1008918477321011276) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 114358336749576) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408145) (lf 114361557975096) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462613) (lf 1008922871206674499) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953567420) (lf 918839882200711232) (lf 12953567420) (lf 12953567420)) (node (lf 53332690018385) (lf 972852294893371400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 891802894763343908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 8560226100085774745656) (lf 13355835527)) (node (lf 7046897713) (lf 86871619731480) (lf 7046897713) (lf 7046897713)) (node (lf 130305886822541) (lf 13153894427) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 7969930266636251168782) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 918841536836894748) (lf 96216999387275) (lf 96216999387275)) (node (lf 942131) (lf 8264952078723155656732) (lf 942131) (lf 942131)) (node (lf 134705007206597) (lf 108860241657883) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 8560172038198548529174) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 98966985834548) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 864785691287486508) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 747672308155727880) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 118760544075846) (lf 3473693) (lf 3473693))) (node (node (lf 1269907) (lf 6420169578360718196752) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 7896161338824648720460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 107761535320076) (lf 827459) (lf 827459)) (node (lf 3539279) (lf 8560118003799113007142) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1071947979370119206) (lf 1204357)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 828747552983023628) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8560117989505461846028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572548509830) (lf 954842291477438480) (lf 8560226107782356140102) (lf 83572548509830)) (node (lf 90673421184014633310388236) (lf 7084360455804573614104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448841) (lf 1044925283906158628) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 9933160468) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 105563720015936) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 918828892587393068) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 7305550239107557474312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711431637323710524) (lf 114360215797796) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118207768879251) (lf 963875884313002048) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 7822284274044454305838) (lf 499741) (lf 499741)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 135255903092846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3260781) (lf 936857579513495600) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 864770298124697616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1044920335231418382) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 675618018021261326) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 864774695835664408) (lf 8707908156658962727000) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 8265096191712208519192) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 107762541953072) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 101165136543766) (lf 7852679251) (lf 7852679251))) (node (node (lf 114358941237388) (lf 123158389833824) (lf 114358941237388) (lf 114358941237388)) (node (lf 11437512781245633052694) (lf 1008905283181477940) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 9076798002144061472918) (lf 7305586267904576503816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 954875282128011340) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564847) (lf 7896071253637961613364) (lf 1564847) (lf 1564847)) (node (lf 1008927826794610844) (lf 9076689871766028861448) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375425) (lf 1098968476816900132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 129750962896944) (lf 13221798021)) (node (lf 3288653833) (lf 6346382606463792283672) (lf 3288653833) (lf 3288653833)) (node (lf 100344827885064449117683724) (lf 82466593529878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 7969741115451901263886) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 107212988186652) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 8264916049926136627228) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 936856485035114564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 7969741119849947774998) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 1008900885470511148) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 6641611587432091074604) (lf 12953526425) (lf 12953526425)) (node (lf 14564384981) (lf 134149546344456) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 135252279214136) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007063) (lf 5756068777307456864272) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 7822338327135587500096) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 9003074032256896827400) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3424585) (lf 9076770951952484466724) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 86871082819600) (lf 8560181070686570725444) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1008893188150919192) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 13959913552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 8707836058382994440206) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 963859940924637212) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 1107999867945271376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577798361) (lf 8560181045397803286550) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190661) (lf 918833285130903604) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 7969741112153366380552) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 135253218738246) (lf 3326245) (lf 3326245))) (node (node (lf 10478164998020038606868) (lf 7526974222785304559632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 954875284410613892) (lf 698134917183275016) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424597) (lf 7969876236634862157862) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 936849882931986480) (lf 1204359)) (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 972862741059141644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 8560172032700990390284) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 130303739076749) (lf 864774696171208728) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 90170356400164) (lf 5436416017) (lf 5436416017)) (node (lf 16040960233) (lf 81372450783252) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389073414974177288) (lf 13087522888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 810743601041932334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 81372987424776) (lf 135804250415303) (lf 135804250415303)) (node (lf 15973728446) (lf 135250937036836) (lf 15973728446) (lf 15973728446))) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 954858784151896110) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (node (lf 3408183) (lf 747687701318516772) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1098987168514752560) (lf 2483200005)) (node (lf 3154436103) (lf 8265006115321614434320) (lf 3154436103) (lf 3154436103)) (node (lf 5167996939) (lf 10403086356) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 101164599672846) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 107212584845336) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 810734804814692380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 127553751547952) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 118757322850326) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 864785697394393132) (lf 5570207763) (lf 5570207763)) (node (lf 466997) (lf 963875883977457728) (lf 466997) (lf 466997)) (node (lf 48934106603593) (lf 8707538817509052563464) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 15570108464) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846101) (lf 963882476215304259) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568176) (lf 963869282075738164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778327) (lf 8707800026287440527368) (lf 778327) (lf 778327)) (node (lf 3506497) (lf 8560118002699601379364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 7674728341350577111096) (lf 4764852231)) (node (lf 7046750217) (lf 702645109585575960) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 1044920335768289302) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908967) (lf 7305739393590442262542) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980976582794) (lf 810733699330375708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 7527055294175667142684) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726246480931749908) (lf 1071964473856475204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1107967979624464406) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 918829992434565166) (lf 46732801122309) (lf 46732801122309)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 738665108900970504) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 118760409858116) (lf 3326229) (lf 3326229))) (node (node (lf 972861642219094152) (lf 7084234350616960499728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 123710025179345) (lf 78074720927756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457357) (lf 1098968477622763556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852209157) (lf 783715955024183312) (lf 7969930296323065118788) (lf 40133852209157)) (node (lf 15772000427) (lf 774702703623634968) (lf 15772000427) (lf 15772000427)) (node (lf 7449747527) (lf 15838961772) (lf 7449747527) (lf 7449747527)) (node (lf 15906726093) (lf 7674521155976508391444) (lf 15906726093) (lf 15906726093))) (node (node (lf 783705509597364358) (lf 1008895937198424092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412501) (lf 963856087936204828) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834291348) (lf 1071984265065775208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580601) (lf 936831194455736342) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525670533) (lf 963869282075697204) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 7822338316140471222316) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 828737101985349640) (lf 1827037) (lf 1827037)) (node (lf 3440941) (lf 135253889826896) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 783713206245113872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 85221278351368) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 738667307924226060) (lf 1876163) (lf 1876163)) (node (lf 3359063) (lf 891803994274971686) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1107986671322202160) (lf 1335435)) (node (lf 99517413499013) (lf 7895990169053459496976) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1098963530625744908) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 86871619428376) (lf 9076843028238220197958) (lf 1155085)) (node (lf 1062952877763674252) (lf 8265006119719660945432) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395921) (lf 882796796832153638) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 7305793440084505690132) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035389090457605734408) (lf 116559172583508) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3825524759) (lf 954858789118050350) (lf 3825524759) (lf 3825524759)) (node (lf 118211661586583) (lf 7674512142180183867400) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 963857191877664914) (lf 112163272884296) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 7896125293534955274286) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9076680864566774104072) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 8560036937906308562980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 114357799878704) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1008885487811231760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 972862741596012564) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 118756785979406) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 954852741401444376) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 954849992890810396) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 135250333057072) (lf 14430134419) (lf 14430134419)) (node (lf 64329148440629) (lf 135249997512726) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013723795) (lf 918828887084204067) (lf 12013723795) (lf 12013723795)) (node (lf 466969) (lf 117658348077128) (lf 466969) (lf 466969)) (node (lf 48934106505241) (lf 9127198728) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 16509747248) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560988180) (lf 1008918479804039244) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806492703664705568816) (lf 8265060178308352278580) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1827031) (lf 8560262102494514708488) (lf 1827031) (lf 1827031)) (node (lf 3227973) (lf 882795695508586532) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 7674737348549831868472) (lf 11208302727)) (node (lf 3825508361) (lf 774706007527227416) (lf 3825508361) (lf 3825508361)) (node (lf 130306155323589) (lf 11141341222) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8560172033800502018062) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 89620667236380) (lf 3154255887) (lf 3154255887)) (node (lf 35737416605713) (lf 7084360458003596869660) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470319301) (lf 1044943975603830854) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023655) (lf 7969822184643240591382) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657363) (lf 1008913530592428078) (lf 86321931657363) (lf 86321931657363)) (node (lf 417819) (lf 7527082324569524437036) (lf 417819) (lf 417819)) (node (lf 15101272217) (lf 8560027915313891016712) (lf 15101272217) (lf 15101272217)) (node (lf 3522841) (lf 134153572876356) (lf 3522841) (lf 3522841))) (node (node (lf 972878684850651272) (lf 7895891089861657165840) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 1008918473160097864) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 81373255860236) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408207) (lf 1098969576328527910) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4899151881) (lf 864770297789153296) (lf 9076734940747651481668) (lf 4899151881)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 1048603) (lf 7449665551) (lf 7449665551)) (node (lf 15906676909) (lf 107762072190996) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 94568603738156) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 8265060165114212745244) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 7231754255613330292744) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306679992) (lf 8707908120375079010326) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822230220957885309074) (lf 105564055601216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1044909887320358920) (lf 1827027) (lf 1827027)) (node (lf 3359023) (lf 135254426697816) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 918821195066474512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 936833943771676680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 7305658327697637818380) (lf 1892547) (lf 1892547)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 6641602564839673528336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 738675560435449868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1098955282677366796) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 918813493921603600) (lf 8707908145663846449220) (lf 684626317392527492)) (node (lf 59926403915789) (lf 7822203197156533583896) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407022094) (lf 882795697320525860) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958123) (lf 129752305074196) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 98966986539060) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 810742501530304556) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 6124958618387998687240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658002029) (lf 101166076067876) (lf 8658002029) (lf 8658002029))) (node (node (lf 1677910035) (lf 918841539252813888) (lf 1677910035) (lf 1677910035)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 7305739390291907379208) (lf 1663131) (lf 1663131)) (node (lf 3522863) (lf 15570305128) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1044942872669356080) (lf 1089541)) (node (lf 1026919682631049378) (lf 7822230214356251344912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 85221681004558) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1062926486464200716) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 810737553325326360) (lf 972891877311971408) (lf 42334217707533)) (node (lf 61026184060971) (lf 7896125281440327368728) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206673) (lf 1071947981182058534) (lf 15101206673) (lf 15101206673)) (node (lf 15839592656) (lf 8560226080294565445652) (lf 15839592656) (lf 15839592656))) (node (node (lf 79724123619464) (lf 117660831694934) (lf 79724123619464) (lf 79724123619464)) (node (lf 11437260579666500304918) (lf 918833290633904180) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 8191327264458147414166) (lf 675614714117668872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 135251071254566) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 117660831105096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 864790089333997620) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 8707754990291166740488) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 891802890870849572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 118755846455344) (lf 13221601413)) (node (lf 2617548809) (lf 8265096187314162008080) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 738675561106538518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 7969732108252646506510) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 7527046286976412385308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 936849887965347896) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 9076536757075279380502) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 954870334929666092) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703129) (lf 963886879093735508) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 118756383326216) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3457297) (lf 118759604551736) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507029) (lf 1008922877850550356) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567416) (lf 954868679756546112) (lf 12953567416) (lf 12953567416)) (node (lf 70925010280529) (lf 8707908112678497615880) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211591) (lf 8560262117887677497380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 936849886153408568) (lf 11208417415)) (node (lf 7046832137) (lf 918821195603345432) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898132676) (lf 13154607172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 8560226076996030562318) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365063) (lf 954852741669879836) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 864776895194464284) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1044949473161969744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 882787998927192086) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657349) (lf 98960878886964) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 6789149491433807593480) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 6641530507245635469328) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 8265096220299510841420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 108861046964236) (lf 942183) (lf 942183)) (node (lf 3277139) (lf 8707691956389057855526) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1098969577134391334) (lf 1335429)) (node (lf 1351843) (lf 7895981161854204739600) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 828739305840508940) (lf 1876069) (lf 1876069))) (node (node (lf 83572548509828) (lf 963849490866397200) (lf 8707800060372300988486) (lf 83572548509828)) (node (lf 90673421238059478307651596) (lf 810731500642664472) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 1062939682415673380) (lf 6510223437) (lf 6510223437)) (node (lf 1958063) (lf 747678905225494548) (lf 1958063) (lf 1958063))) (node (node (lf 44533509398541) (lf 107215269904448) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 954857689606422572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 7969633025762309292040) (lf 119311441748167) (lf 119311441748167)) (node (lf 16510730462) (lf 127554355527716) (lf 16510730462) (lf 16510730462))) (node (node (lf 87421443301511) (lf 963875879145463872) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 9002839845076273135624) (lf 6510321741) (lf 6510321741)) (node (lf 3506485) (lf 135256305746036) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 972886377069330480) (lf 4630585349)) (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1071941932995690510) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 878307490654584856) (lf 9076843038133824847960) (lf 86321394720907)) (node (lf 61026049810447) (lf 8265105198911463276568) (lf 61026049810447) (lf 61026049810447)) (node (lf 7718232147) (lf 108862053597232) (lf 7718232147) (lf 7718232147)) (node (lf 7852679219) (lf 107762206408726) (lf 7852679219) (lf 7852679219))) (node (node (lf 114358941237384) (lf 783720904101576748) (lf 114358941237384) (lf 114358941237384)) (node (lf 11437512784544570589206) (lf 105563720056896) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 9076798001593970114710) (lf 7674521149379438624776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 13288128560) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 954875276826345539) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564831) (lf 8265006135112823734324) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 891787501600555016) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 1107975676205858852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 134149009473584) (lf 1006706695)) (node (lf 7046832167) (lf 6420169582758764707864) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114947084) (lf 85222217875478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 747675612059320334) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 6641611578635998052380) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 972885282054144068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443416757) (lf 828744798566744086) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 1008900880973979692) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532881048) (lf 7084333445201925619756) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441764505) (lf 135249057988616) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195157) (lf 12349079608) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 711652313672122384) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 7896125303430559924288) (lf 581699) (lf 581699)) (node (lf 12987084341976450695248) (lf 1062924287440945160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457353) (lf 972867688056160292) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 107212988088336) (lf 8707755023276515573828) (lf 1122313)) (node (lf 3154485291) (lf 6420241640352802766872) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 14496784472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 82473304375316) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 8265006121918684200988) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 114357799878683) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798329) (lf 891795198181949462) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235077) (lf 954862087988478004) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564827) (lf 918828887084433452) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 3424553) (lf 13288603718) (lf 3424553) (lf 3424553))) (node (node (lf 10478164998020038606860) (lf 7822122127965194256400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026932878448541828) (lf 10402988040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 882796795020214310) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 972878680487821360) (lf 1335431)) (node (lf 1351717) (lf 783705504831881232) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1044920335097200652) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 882782501369053196) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 8707836089169320017990) (lf 11476787339)) (node (lf 846771849111306380) (lf 7527136356769936703512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223377) (lf 91262686642203) (lf 6510223377) (lf 6510223377)) (node (lf 16040960209) (lf 7231952420594004721684) (lf 16040960209) (lf 16040960209))) (node (node (lf 82209907429028706310520840) (lf 112161126072396) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9002857884217955877012) (lf 864786796570476590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 6124985639985762959368) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255903944894) (lf 11006902308) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 118208171532423) (lf 1008913531800387648) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 963865983540854830) (lf 12685058205) (lf 12685058205)) (node (lf 761941) (lf 8560172030501967134728) (lf 761941) (lf 761941)) (node (lf 3424567) (lf 6789149506826970382372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1107994367903711280) (lf 4630683653)) (node (lf 6912598055) (lf 918813493921644560) (lf 6912598055) (lf 6912598055)) (node (lf 15772262603) (lf 747682760227078164) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 107761669537806) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 918823944382414872) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957880799342247591950) (lf 864778000343236636) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309199059) (lf 129752774836272) (lf 16309199059) (lf 16309199059)) (node (lf 1108019665060905138) (lf 127553416003606) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1008911880251244608) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 675614719486377992) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 15838576688) (lf 3383707) (lf 3383707))) (node (node (lf 48932092846089) (lf 963882483530252364) (lf 48932092846089) (lf 48932092846089)) (node (lf 96718788228421268288241712) (lf 1008905279020531764) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321431) (lf 9002947931467330224136) (lf 15101321431) (lf 15101321431)) (node (lf 3522881) (lf 828752499980042276) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 7969876246530466807864) (lf 4764917767)) (node (lf 3825606693) (lf 7526974227183351070744) (lf 3825606693) (lf 3825606693)) (node (lf 114912724082829) (lf 1071941933532561430) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 7305793436785970806798) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980775231620) (lf 864780749122306076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622097) (lf 7822203199355556839452) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400518164) (lf 936857584546742342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684411689229664342) (lf 82471962411030) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 83417800140907063963435012) (lf 963865983540813870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 15101272277) (lf 6789140484234552836104) (lf 15101272277) (lf 15101272277)) (node (lf 3375385) (lf 127556503011396) (lf 3375385) (lf 3375385))) (node (node (lf 972878684850667668) (lf 684626313029550096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 7231763265011608305676) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490125) (lf 828753594659766310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1677860873) (lf 810737552788455440) (lf 8560226106682844512324) (lf 1677860873)) (node (lf 11745452171) (lf 7527046284777389129752) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 15973179502) (lf 5436399631) (lf 5436399631)) (node (lf 15906726061) (lf 90169885884436) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206245908618) (lf 1008892084880957468) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 1008892084880998428) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 5239505895649074839560) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 8560262110191096102934) (lf 16443449529) (lf 16443449529))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295240175770) (lf 7896125292435443646508) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 882780298319101960) (lf 1810643) (lf 1810643)) (node (lf 3457325) (lf 13959692368) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 810734804009386000) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839069255) (lf 828747552714588168) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131)) (node (lf 3408215) (lf 7969930279830390702118) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 101163660148784) (lf 1597579)) (node (lf 125906229502117) (lf 8264925050528321617936) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 698140415144149006) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 972854493916626956) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 89620802109464) (lf 1044943973791891526) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 918817891968155672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 891803996086911014) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843176) (lf 7674728321559367811092) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 116558836432963) (lf 79724190736521) (lf 79724190736521)) (node (lf 7986421799) (lf 963865988372807726) (lf 7986421799) (lf 7986421799)) (node (lf 135804116164759) (lf 8559955857719852957704) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075))) (node (node (lf 963853893275631750) (lf 116559171977288) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532543) (lf 8265060175009817395246) (lf 532543) (lf 532543)) (node (lf 761885) (lf 882780302345797640) (lf 761885) (lf 761885)) (node (lf 3359035) (lf 8707610890496253411364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3309941) (lf 1044953867785797680) (lf 11074084997)) (node (lf 126455045701766) (lf 7822338300747308433424) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551710733) (lf 1044920335634071572) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 127552879132686) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 954846689523949592) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 963857192145567772) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 8590327835) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 10067378198) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 123155906297928) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 101164197019656) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 1048624) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988168) (lf 963886874261880899) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624304824) (lf 7896161325630509187124) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 8707836055084459556872) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 7969885242734605287460) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 3211649) (lf 8560181064089500958776) (lf 13355786375)) (node (lf 7046897701) (lf 783713206781984792) (lf 7046897701) (lf 7046897701)) (node (lf 114912724033677) (lf 393243) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 7674737325460087685134) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 85766739353628) (lf 3154239499) (lf 3154239499)) (node (lf 4362477585) (lf 810733699665920028) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 1062958374113345606) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 828744803398647830) (lf 2023639) (lf 2023639))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 352283) (lf 7822230229749414133804) (lf 352283) (lf 352283)) (node (lf 1008925627905638552) (lf 8707601867903835865096) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375389) (lf 135253084520516) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 8264825971336519286800) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 963886874261880904) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 90169349013516) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440975) (lf 1107976775717486630) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760533807327459983364) (lf 878307490117713936) (lf 936856483223175236) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 6641611576436974796824) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879407054918) (lf 1269888) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906480301) (lf 108861583835156) (lf 15906480301) (lf 15906480301))) (node (node (lf 9346855575561) (lf 107213927727148) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 7896161312436369653788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003799) (lf 7305541231908302716936) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306548920) (lf 9076843001849941131286) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7822230218758660702340) (lf 105557948653632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 8265105209906579554348) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1062924286098276360) (lf 1827019) (lf 1827019)) (node (lf 3408175) (lf 14496563288) (lf 3408175) (lf 3408175))) (node (node (lf 105014031999119) (lf 954849992085504016) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023044231) (lf 1044920334828765192) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 828739301008605196) (lf 1892515) (lf 1892515)) (node (lf 3539287) (lf 8707836071577133973542) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 1044926381605847078) (lf 1106053)) (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 747682759690207244) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 7305739392490930634764) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 918841536031588368) (lf 9076843027138708570180) (lf 79174032212100)) (node (lf 90671650296583557193433100) (lf 7895990173451506008088) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879004368910) (lf 891802896575283236) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040943791) (lf 134150351650836) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 98966650249268) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973625493) (lf 864785697058848812) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 639585917098639368) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711438234930348092) (lf 107763145932836) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 5838675991) (lf 954868679756505152) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 864786790799114286) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 7674674271766769500168) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375413) (lf 134156257230956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3211625) (lf 1098986069003108400) (lf 872488965)) (node (lf 1026915284114751620) (lf 7896017190651223769104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 828747553117241358) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 81373390077966) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 864774695634100248) (lf 8707908152260916215888) (lf 42333143932933)) (node (lf 26941189316623) (lf 8265060162915189489688) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329734800) (lf 1098969578946330662) (lf 123159329734800) (lf 123159329734800)) (node (lf 1990771) (lf 8707800032884510294036) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 123156242350176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544570687526) (lf 954862087652933684) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9076798002144061571222) (lf 6789077433839769534472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 11141120038) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 123151745351747) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 14832803997) (lf 8781541966586139164680) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 972867685371478052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 1099005860212703280) (lf 11074183301)) (node (lf 7046750245) (lf 8265105194513416765456) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114947140) (lf 747680004065943574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 747675606690611214) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 89620802142236) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260750) (lf 7822194192156302082076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1071957876786708536) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 738672810851074070) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509587) (lf 963864884029186092) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 1008922875367522388) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210304249880) (lf 127552476479496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490065) (lf 127555697705016) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462601) (lf 1008923970718318659) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953551032) (lf 963875879145504832) (lf 12953551032) (lf 12953551032)) (node (lf 106390194929471084095537232) (lf 9076842994153359736840) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260743) (lf 8781623046772594769956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 702640711203520528) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 7046897673) (lf 954849992622374936) (lf 7046897673) (lf 7046897673)) (node (lf 8117504253868195217548) (lf 13288128539) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 936826796409225230) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387271) (lf 954848888547205148) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 7527136358968959959068) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1062963871671484496) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896665) (lf 7674737329858134196246) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516339658901) (lf 107214463893556) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548443) (lf 7822284272944942678060) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 7231871349203642138632) (lf 778323) (lf 778323)) (node (lf 3522845) (lf 129755660517446) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 8265105227498765598796) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 114358605185036) (lf 843843) (lf 843843)) (node (lf 3375445) (lf 9002839861568947552294) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 882806686598234160) (lf 1597573)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 891797947766325260) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 7305793435686459179020) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 963877532305375248) (lf 9002947965552190685254) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 7527082313574408159256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448785) (lf 1071946881670430756) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 828743699055116308) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 10940039240) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 963864888861179948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 8559928836122088685576) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510730430) (lf 129753378816036) (lf 16510730430) (lf 16510730430))) (node (node (lf 118208171548823) (lf 963877535526600768) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 7305793433487435923464) (lf 794717) (lf 794717)) (node (lf 3522869) (lf 16375611508) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1044943972181000240) (lf 1409392645)) (node (lf 385063) (lf 7822284257551779889168) (lf 385063) (lf 385063)) (node (lf 99135164195684672269221896) (lf 1107970730014720014) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 91268994875406) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 89620398800920) (lf 8781713147352444665944) (lf 95117487743115)) (node (lf 61026049777679) (lf 774706007795662876) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 114359611818032) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 108861718052886) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941221000) (lf 810742501865848876) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 918839887703670848) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7969669054559328321544) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 13959299120) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 918833285130944564) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 7969930263337716285448) (lf 6510338135) (lf 6510338135)) (node (lf 3440961) (lf 90168543805476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 135248521117744) (lf 1543577607)) (node (lf 3825524745) (lf 6641530511643681980440) (lf 3825524745) (lf 3825524745)) (node (lf 100344827939107644646129676) (lf 891797948437413910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 828740400520232974) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 783712101566103580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 7084333436405832597532) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 1044942876092203076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 891795194289455126) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 9127854088) (lf 15101272279) (lf 15101272279)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007049) (lf 6346364587667236257808) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (node (lf 12987084341976450662480) (lf 1071931486695702536) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3375437) (lf 8707908128071660404772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677795335) (lf 774708755769425936) (lf 9002902928456405270596) (lf 1677795335)) (node (lf 11745468587) (lf 6641602569237720039448) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 15570526312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 6124994653782087483412) (lf 7315497005) (lf 7315497005))) (node (node (lf 6420178585566483398790) (lf 963877533110681628) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 918820090991411228) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1044953871208480856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577667257) (lf 8560226081394077073430) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136316053) (lf 954862082686738484) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466539) (lf 954857684640268332) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 8707610875103090622472) (lf 614427) (lf 614427)) (node (lf 3375405) (lf 127557308317776) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663780156267462668) (lf 7895909104260166680592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 738675560167014408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 135249326424076) (lf 1925349) (lf 1925349)) (node (lf 3490133) (lf 7674737338654227218470) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1044936275599491120) (lf 1597575)) (node (lf 3557138469) (lf 7527055287578597376016) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964745) (lf 1062934733606715404) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 7969885229540465754124) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 972886379753832518) (lf 13624270987)) (node (lf 1062952877763674276) (lf 7822284261949826400280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 91269867372582) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927441) (lf 7305739396888977145876) (lf 16040927441) (lf 16040927441))) (node (node (lf 10035389090457605750796) (lf 112160789856323) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 95668115406894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 7231790284410349322248) (lf 135804250415255) (lf 135804250415255)) (node (lf 8657838145) (lf 11140464678) (lf 8657838145) (lf 8657838145))) (node (node (lf 711652314142883974) (lf 112155286896675) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12684992669) (lf 1008901980485648430) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 8707745983091911983112) (lf 6241820701) (lf 6241820701)) (node (lf 3473719) (lf 7305658340891777351716) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 108860241657904) (lf 4630814725)) (node (lf 95668720124038) (lf 954842291477479440) (lf 95668720124038) (lf 95668720124038)) (node (lf 13758980235) (lf 891797948303196180) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 108861181181966) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 918817891968114712) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 86871888166940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 130852286480432) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 129752439291926) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 94562832375852) (lf 12013707411) (lf 12013707411)) (node (lf 532537) (lf 112160789856328) (lf 532537) (lf 532537)) (node (lf 53332287348809) (lf 90169080578056) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 15972810800) (lf 3178761) (lf 3178761))) (node (node (lf 10330428896601853558792) (lf 1008918477656555596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 7822338320538517733428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 9076734907762302648328) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 8560172056890246201400) (lf 9597689991)) (node (lf 3288637449) (lf 7895909108658213191704) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 82471962238998) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 7674728318260832927758) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980976582788) (lf 864776894858919964) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362477613) (lf 7895990175650529263644) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530437) (lf 972886377069330459) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023667) (lf 7305739397988488773654) (lf 2023667) (lf 2023667))) (node (node (lf 83418980732527781374738436) (lf 1008901984982138926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516123) (lf 7084360466799689891884) (lf 516123) (lf 516123)) (node (lf 123709622493337) (lf 7305649318299359805448) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153))) (node (node (lf 7969822186296669536392) (lf 7526956208386795044880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 954875276826345544) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 7305550241306580729868) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539277) (lf 972868784883105830) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133852274697) (lf 810727102260609040) (lf 8707800059272789360708) (lf 40133852274697)) (node (lf 15772016811) (lf 7822194189957278826520) (lf 15772016811) (lf 15772016811)) (node (lf 7449747471) (lf 16375513115) (lf 7449747471) (lf 7449747471)) (node (lf 130307900154029) (lf 9932505108) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206245908614) (lf 1008913529384468508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864357) (lf 7822338307344378200092) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 76974940848136) (lf 65426915254343) (lf 65426915254343)) (node (lf 15638143161) (lf 8707836062781040951318) (lf 15638143161) (lf 15638143161))) (node (node (lf 6641530511650192507012) (lf 1008905279020490804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 891787497708060680) (lf 1810635) (lf 1810635)) (node (lf 3506477) (lf 127557845188696) (lf 3506477) (lf 3506477))) (node (node (lf 990895282651873428) (lf 864777999537930256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6912925767) (lf 882790748243132424) (lf 6912925767) (lf 6912925767)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 8707800042780114944038) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 891820483057057840) (lf 1335443)) (node (lf 125905692565637) (lf 7084360451406527102992) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 10403037198) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 86871619690520) (lf 1098987169320435782) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 954846689523990552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 936839992360697894) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 7674737328758622568468) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 116561320067156) (lf 114908697059469) (lf 114908697059469)) (node (lf 7986421783) (lf 1008901984646594606) (lf 7986421783) (lf 7986421783)) (node (lf 135804653068487) (lf 8707529810309797806088) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 116553870278723) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592303) (lf 7896161322331974303790) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 9002758795676143108132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 1062968266563715120) (lf 13221568645)) (node (lf 1035923583015338118) (lf 7896125277042280857616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1098963531162615828) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 135249460641806) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293082253) (lf 963853888912908312) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 1008893188419354652) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 882806692436803640) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 738672805482364950) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 954875281792467020) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 107761266884616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211535) (lf 107764488110136) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832560971784) (lf 963886881576763476) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624304824) (lf 8265096207105371308084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826975) (lf 9002983960264349253640) (lf 1826975) (lf 1826975)) (node (lf 3293509) (lf 8560181053094384680996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 13086818339) (lf 891813889879621688) (lf 10134610055)) (node (lf 7046733833) (lf 810734804546256920) (lf 7046733833) (lf 7046733833)) (node (lf 121510062301325) (lf 1269808) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 7969885230639977381902) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 107212853280796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 7527082315773431414812) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1071965573368102982) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 7674728322658879438870) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 864790088998453300) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834534455200006170) (lf 7896017206044386557996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 9002749773083725561864) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 13154385988) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 711654512695410704) (lf 1286299) (lf 1286299)) (node (lf 97926090784102505085681668) (lf 1008922871206674504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958062288) (lf 91268860657676) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457359) (lf 91268055433254) (lf 3457359) (lf 3457359)))) (node (node (node (lf 84122371432583) (lf 89619861930000) (lf 8560262135479863541828) (lf 84122371432583)) (node (lf 26941055082509) (lf 7084333434206809341976) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322848423588385046542) (lf 747687708499165220) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1067481769849749676) (lf 114359142055956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 95668451655726) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 7969624018563054534664) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019664322756792) (lf 1071939183277096982) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7822230220957683957892) (lf 107215269199936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532541) (lf 7084360467899201519662) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 1098953083654111240) (lf 1826971) (lf 1826971)) (node (lf 3440943) (lf 129757942218856) (lf 3440943) (lf 3440943))) (node (node (lf 855771350710796430) (lf 963857191340261392) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200121538) (lf 1071941932593037320) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990891) (lf 972854491231944716) (lf 1990891) (lf 1990891)) (node (lf 3211609) (lf 8781623047872106397734) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p32075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e40985c8a3cb15d429151e3833a006407947f78ae21fdc28251e18106002407951df841e192c11c51918b524642890c20f2241210e3248842a3bb204c3f4c8510fd1476e87483b287f70f341fd44e580d2444a26ec4e509b90f8e1e583e287f713e41fd51d98a02475e2b887f78fee211c40351cf839a473a8e0c51f2381136626c8586a3ab169427651d38c7e100e1ea805d0805474630c84c90d81470e1418615088a470a8e7c03b011146ee31091baa39b16dc2ee51bb89c246ea3cec85b0f3a0d7a8e5c3a70785472609881a9098a00d40ac51c787260c52279c1c1011113be277857509e50fbe1e983eea38b169c0fa446387a6118a8e1c6570ce1118e022846307d9118623084570b0d470628c8586a37f145c0ce51358dae182a3dfd1350f7d21064248840a27b070c89e51bb87a646ea3e1c27706e91ee63e187b8a37b00b429551bb80920fba8dcc6410ea146de1e6863709ee0fea8dac3ad236716fc10151b189c205e28d7c57d08c914ae1e5861909860f8a294c5290af614aa8d6c069224546ae259852681ef0f4c07b51a98c6e13fc1fd51a78392469602c8088a34700e408e9180a343002c0038196a33f001c0cc43ff87aa0ffa8cec06308050c5e36e819a86270c5c1b18312a337167c2da85d8a333063c2de8526909705a42d384ec9087144c1ff48218bd61b54410884b108506d61bf838916ad067e0cf8e7903623d120cfc1af036a3a020cdc19f0026066a7c7cf8f1e2a0bec74551979a26352c17d8d36a32b08340218222a32704d40bb5191803202d4869518f90aa1dd641a87748ef31edc3bc518d84da0ada8c5c62f0455137626e8586840b0d9c1b085b904094626530833114bd461e09a8198a30b1f4442887daa30704d40be5181812203428bfd0f106ea1acc17450e783c2439c2c345e187a6167c2d083f08bbf17842b985de8f4f0d7c3db87a68f2b211c3ca517d87a618ac1f885a709ce42ca8bdc297053e09c406741f983be07e28bcc091019d45de0f281df019d45d625a86b49073212c41c5173812203c28b8c21104e2008a8b7c3a3077945b600a860a907720cc41d450f827a143c25e47c390961ce239bc7c310921cda8b5c4cb22d3214c3f5c8470fd5459e1e9803f07dd45961cf83b487c30f2c1f05163a2c6459478f82411e19459612c824d1e01458e7818f33048e3c5a8b0c0590109457e8af810d01fe38e28afcdd3020e379a8aec13502f1456e218858d089145660c785bd040d035e2df83ad0e25034e069800901ad453e8a785caa2af0e9c36b871090030e7c4005155871219bc384515386fe163c2d791518b9a453e1dc914d9032206c3d9420383c2080a228c5b7078d112e225856308a1452e2c5853d0b8d0f1e1d38712830307742e584c703d505ee0bd800b03010f16106803d0c5a0c24114408d878e0d841e2408b811a001c045472180920faa38fc0050e421c7a8a4c65d0871451e049845501a110160338404a28b1b5c388857b0d69450e40a8759908e1d62202c3d50a42192420251418c420fa23a8c20f04791ca6394875089c7136c2718586a27f1694235480186fe0ee2392c7251002151289ec135033910061ea8400a2770f4c106804b004544e62598586a26f09bc14a474d90961d32418c849106144d6394883c985b30b42c351338c5e012c1f65131901e1efa3b4c84b0ed1100628a8400a25f18fc894476b826e0dd2395c72b0ed51d4e39587528133079404c512d90662002895c3d5080144a61ea8402a2470f5489151278f1e213211fc23f0c8e44963258714a247193420151218c9608f288fc20f047d447609a8196a17f168c85f511b872e07da3ecc7d910b620420b1c17302c6008a0b6c15f02da008a88cc26f058d07de2d381f6a22f1694275511587aa1012889c3d50c9a1012884c1df22112116107864d047d1eee1c883c28e7b1eec422873ca20f077c883478f90b61f623a7c1590f7a20cc3a747338e661e3a888c84b0f711fce42d87f28fbf1d7c409472f8e5e1f7a3b8c8510ee1443e4278812a21b1fcc42d884c8ff7206c3fd472d8e5a1fda885c795108e1f72884c5a9220f0e440fc5105871e43ba881c7b910961ffa860c5a9218144063c588470ec143fe0f081e501e143f63c5884710a543ee13782c2a1f342ec42b50f780ea34ea87ac345218943ce06381f8a1e308441098374a1df09bc14d50ed80ae021c00480f08e6b1cd43c88328a19f0e7486750eba1ae0eda874c7ad0ebf21443af4747a1ae0ed2398c7310e8d439e09e82028f1321443c450e587ae0f642c350e385c20c02870c1df03ea074c04d806d0229437e2558504a1bb0f5432280670805436e137839306e943660ee859d03d5435e42787aca1ab0e540b390b2a1a707e40fa839502f9434615b83590651433e1708328903f167438340f78c560fba07ac0f5002203da3dac7330f691e1639987848e3b1c7440f85ea8f0320d43c0477b90b61dea866c1350045432e0f08204a19312cc276484f90a2213a863c09b053543161c683bca1870e4c14b50c183be032c85fc39703f142f61cf837d03ba0b341dc80a10f6607b485dc7310ec942e60ee80a103da42de08b87438ebe21443a150b58b6217320fbc1df02d207da859c1df03ed17460ee859106fa07aa2e7c5d10abe173a1ddc39d077542c633083730b0d) (ReplayFast.packedGroup 6 0x1af494e530986a60c02983c43108994c162d193038b6e12942ee53018fd6133a97fc7270bd54bf633d92fb8cea182a97cc33d22c94bde2aa92b0a5eb128493852f3870a1af438352f1872e02fc0f9815b02ca01fc8b892c6815f02ec05752ef8ab64ac2057c0af00454bb63978482a5d715f423552e9894a04ba973c62707dd4b963d28856a5c70c0439987f0a5c30ed496fd0d70e114b7693a8446a5b710c422352d985c24a761c2929d0e0d4b5e31583eca5ab191c11c52d38f1e120a968c68d07560b0c03082c6a5930e5c96452cf8b6e176225bc4b7027d4b361228fd8a5971d9c3f852c98b4649aa963c0bf03e60a6c14a8165258b18a411452c3871e472a960c34b07814afe1c5859d0cc61c2295ec16706214aee1c7928ea57312cc29252b78d6e0c4295ac22f064d4ace05f81f2a56312942ef52af8b6a15442ed52ad8862120a955c34b01194aa615c92a78f021e5a952c8570fde171a93cc12b025e0a5402b9278a54719f4061829aa54319241ff529f829607aa94ed0fd06014a6e18a836f052d4a662db9280a52f05d48595295868e0232949c7eb09954a462da854f0bb54a3e1d183c2a51b061c1fa8508a517168c8fc528985c21e72178c2f1051d49fe2da927ea50f49ec22452858702164c054815103dd4a062aa9280a507155c940c59f0bb549fe2a485daa4fb190411c47858f0a1f8a0dbc757036d49ee3e98762a4f300f404452778c92100a93ac7a910ad49ce3168224a4e310e42c3526f8cde4554054926d90aa1f4c226526b817e07e23abc75f0ead49a627684e924cf012485c5265808e088a931c623044949862d19106a4bf089411185ed000e447a92ec5a303f1496e033912aa4b3188c92bc03d044d433602f90cc826f04dc174479f856e1e043cf52558b6e1c42929c06323d548062649200906b018441a525187220ef21f1c79d0ede0a32014c02908460f8a921c62f248548ee023923a8253010c094524f80ca1d42926c0470c5a0c2c114524b8fea1402924c04507d5491e317804b07e1491604991488cbf197c13c524380960fba288c5110a1a161a920c4e10e4148fe310880c89cf0124273480d808a203291ec44d0fa6200a91dc62324730c1c114523780d244ba91ac63f233948ce21a86608e6f1cdc03e516183924582918c03d234d48be3168228a45b15cc293522b8bda44a2914c39321dd489e0618468a44b062c09f522380b2071c044522180b646e290fc623044d0f8e26283e2a43b18bc114521b86d60a6a90cc62f044d1f1e1fd84f90e4b1c943e3521780b2071c0415215807a088a909c05d010d484601f8086a30f059c1ca8ec58b5242ca237c793065111a6234857708dd3b0e00c819c8a8f04d42a39186906b0af441a44df9d8613e476244d989be13621fdc05507f5483e2e587a310253f0613b860a9d833f04760520d874a0f0a39ec6cd09d102ae30a808f00620a0c055873d07c1482e1b281f8a413209c32852078fca1d72902c3ad240716fc86552018c320f8a8ffc187167547f601f91fb8c420fb28fcc39121653f2e1d281fe9d8b13fc7e54ec39d8613dc76251f785ca04fa8fac05b010d211e4238fb31f2a09347d14fc189f213ec7e050cfa19e38b28f7c5b90401433e8d490cf1e15139e27380f6a3530174895515b80ba20928a9c4370131321e6438586a1e70d9485950d38c8a4452867c4751e1142e631383ec9f6f02b4011485b8b72432a428c5a303e921262bd84ec908f211c7d482491f35211e12882631f2520d6323911e906720cc7de84071f7120ce20d840f1f6d209631f9114830316440c0482380ae44a240dc71722a520660ef90d2901f0e1c85c423f841e08fa406c3d323dd202e1e691a8901312348ad41eb83ba07aa10cc5a921e50826104821883db07740f641ef83ba07ba0f4c1dd03d10f7e1e583de87cb0f2c1f247b78662433a3cdc7b70f351d9e3db87668eb71edc3ad47498f6e1d223d2c81b0f491fbe40d88188fc3206c3f747d590361f823d4c81b0fa91cee3d4873a8e4f203c39347d3906a1f4a3e6c8350f991d1641a87448f97211c3e5478b908e1e2a3b6c8470ed91e8e42887a28e47214439147d190a21f423f2c85b0fc91e4642d8790896320cc258471b90921c6a2f5c8250bd5201e41185ea8ae320342b84805900e15c2401c8090ae11f9640185708f4b202c2b847a3900a15c2258c7e509610d7e3d2835e8f431e841af479f8f460d7a391c79f06bd001639180048e371c6c00247278e4e00128e2c1df238947ce32283fea33715248cd519d87aa46728c5c20d2315143e1ec850ea2b307848ac514987ae4522390c3d30e4110060338400a2830f4c8a050bf83be42fa09fc1e3027d09e610882788473083c11c443987ae10e20f9c1df03e507d60ef81f483f7077c0fd422b841a08aa114c20d045108961068224844f08341134237841e08da1f5c3d307d50fc61e983f085d3084c17444bd87b212f2111c20d044508060f08200840f078410341ff83c207fa40fc38b103d0fb61e983ec87d30f4c1f451f180ca46e2422c069108944ce1e99132a3df11741f6423b804617ec11d51ed8966148a881c1890045151e0708022853f169c0be429985320d9414f452b8a56440c2a351eb8c8a44a2231c62708c547a609d819c8ecb1d941af881b0f4908f610786470479)) (q (ReplayFast.packedGroup 6 0x47ac5b68c37081630f437883150c69185e8f58b6d0c2e31a42058c6e8c2f00fc01e803b0de2077c56283670af20dc42c1831509e22d6c0a88b72857b16142bc8beb007e00f401d846d182e301412c8c15057a1a5c66e86f1180230342bc8583182613ac2628b72857b30046028c0d06ce15e41b8858318360c54278882e8157300c01288fd0c2e24ec0558265185624f415e824b194102ae13280ab199e012c5a7c257191502ae084840d015524ee8f5826519b518d62bc858508da077c2c184f112762d6c5628b730d7a054461f46178c2e01b45f8828311fa0d9c1b9829b0b0a078c2bc858303ca44ec023862308da098431a822509e2092c64d8c35194e11142648b7292771a5c66e46358496326230bc617004902ae22280aa8c2f18ec3a8402591fa0034007836706e60a6c2c2857f06da15e41b885832162185c1618b4f04ae0994130893b004a323c6798635198d24ee1b88583180a305460586358c4619048908c7e804b15e42c288fd0afe160c858837306da185c1618b4f04ae09941308bf708da0b1c012800d001e0d9c14d863518de24ec2229235199124ee14181e1161518d631a8ccf0c2a470c222840d105a44c41f046358c6a0f3414186570c82301c6418cbf0c4618548e184450c1620a449d86a70e39301e32083710b0647c48908c070c4631fe30582250d69301e2bf83f30b0614b46428c451922111427f8b7497ef003400783710b06012c6458c0719052d3e1b9836d0c2e0b0c2bc857f0b0a160c85888fd001a003c1b88b4f17ee0f6c395825904aa2ff45fa8c078c821884890860b0de61ad25fbcb4f17d60a0c1b38373053616142bc81e108da2fdc2228b0a969f0dcc1b68617058e31d45a781210d3e44bc635847318d12d3e0f281e106e60db430b80f1058d20be26482fb16b91cae395804b007e2fba395cbf7007a321230bcc0718b2185c6038bf104ae096488f864117f9185e60185790b0a23f401f846d06ce0dcc14d8c0718ea305c01f8617190a11145a782a9196a31fa30bc03f04b2090430b8445199e302464d46178482185c01d8657004a077c5a78ac50ce20b4c4178a090e56020465a820914ea052c61a4c2d81f230b2604c641223d301e2bc858503ca078c89d846d11fa00f41b38373053630245f5824b180e447c3208265182930260f281e1050632342228b4f196a03e46044cb58afe0db4892911e991b2fdc1258c9b223e19041328cce91fb23f42bf836d0e25305e646937b182d323613f82831919302660482ab054e3292604c5850afe15e42c18c23055230b249ec1e503c203e247ec36706e60a6c2c281e30af2079447e8cb51812339c640893d08d611b41e98023041e325c1238697196524f6640828503c6079449e844519560f4c01185f507d9339e1b383730536328e0f181e519cd23f6651836706e60a6c0f181e511fa0a041418ce7180933c6203899a91fb0d9c1b9829b11f9339e113820d0be6008a49ec1e303ca24f449f802299bb3374221843f181933766088445199523f60f181e503c223f447c802291fb078447e4bf199ba090412b8bf099bb31fc1258bee99a3334412c824d18fd334664582411941328e1b38373053633440f181e519463374011820d19cd33761b38373053633446518cdd19cf09046464cdd8be6089a668c58503c615e40f2820f00460f4c2f9846d26fa305c6688227191933461e98cd104fe24fc2208ce719ba1a5c6784cdd87aa33741e991b719a14df62bc858507a611b49be8281127e4e049c1825918294e0e2bc858507a611b4140893f2702303421f869718214e061e984450886332c9bfc2590d2e333a9bec5f307a64df4141893f088a089c642537d844e30129bdc281180946de20589388e4b13dc39291b6844b0c241125379815207b29bbc6730cf2182a9bac48d0b1a02a40f6927b26c54dce313862509d14dc638b858f21d61c229b7c39d064a0edc9b6c7950f5d4dae32e8586a6d3164494f419583260654011536784ea0b1a9b2c3d307ae11929b1c58d260d4d862de818f04014d7e23f935d8e5e1fe29adc5bd031e080a9acc59126994d5e2c8934d0fbe172a9aac4950b6216449a693538fbe17323a4c74910394d4616c807902354d3e06381fa852316042be852685170a441a7828aa66b153499a534d870e02840f6534ba0ea36c4206908aa69315f4235846700924b9a9a3c5950d7a1c2c8b493448bb316d42a785d8a68b12ac29a84cea4db1664936930ea677059c1894fcf86f60b3499d4f9d9aba3f3c1298f9ca68717fc3685341894611a299fc3ab05931b742dd8710858b0b241b582c4a67b05a48e2531d872a4c728aac58d254a455299dc26d05194ce625587e4a66f1a34999533582d213aa999c3ab0e254cc62d190d4a65f03040fa532d874e43d23c3c7910f0d4cae3bd82b0a653026c0f953278d7a0c021d1c3a3264b0d2c928532380c208da980d30110a54c8625085dea63f1e2c17f531d82ce07ca3c2c2b70f0a120a95bc141256d4a161c392850d7a1d9c42c930ea63704e43b7c6b109790a263ce876f05114c661a383c0a62f18a411242ef85de07ba87ed0fd05fd4c5624f85a1239949fe2cf927ea6271dec15b5109818244222b6c3010f0e1e343ce87e10ada133a988c2e1042e0bfa987c66f0b321c2a986c5b70bb54c2e2cc9154a53b) (ReplayFast.packedGroup 6 0x1a603489d1029a2792034c151029e272a013cc73013a009c3dc857900560094034809d004e15e401580250f7201842bf82651856336c23d847519e61a54672457f813a009c3dc8579005600940308cad184a11ec23a8cb70d2a32ba2bcc5791966097c640457984ca2d3a013c02717d90276349802717da15fc04e8cb704c2331a04ec0270af200ac5f6857f004a18d4034809d00c211ec32c409d813a32b232ccc2704c230922bfc6ed0afd160e1a4819a8aff160c1b6857f0c761c522c1c57900560094003921f0c3a08a400b820d06e2160c32c83090e49196630e8579005600940038229002e009c5f6820d06e60db41b885830c6a018411c82c70cb2182c36286b48c6b1cdc31a8c968e6f092c1278ca88e4b1ad497d402b808600aa2bcc0270af22fcc5f7802704aa2fd42bf836d0c2f1bb43884579804e1c942bf85830c2e32045f591f1188a1bdc37685271912324427d8c89192615fc2bc86991e16175c21485c517c1185e12d825719520db42bf87130c82083c60586f70c2d1c965f88c97190209145f945858092208a1efc7bf23a101560e08082805718a41498226804f00ac62d805b004e317c0128b5b07bd00ae0138c610492317a013c57f0b06265c0d181cd039e071c2c2802b041e448439b85272372444c0138c4318d231b46198c6518f20154392402b932e071c0e7857f0b0624f40158c0d22b500ae2c2893d07aa00ac405493d8b0a24f487f811d004924f64cb893d038e1bb43498c008b0b265c0e3805700b6017449e85850dda30066088c0118260c8c6704c1398ea11ec1918c2e982330746088c4e932f265c60a805700b6017402c8c49189a3074627824d182530564cb81e303c2065c6214b5b85262d6a609cc530b0a304623d8c54932f265c00380390049303e0bc8314932f30446078089030615fc2c1805700b6017440585850dda14b48678c130482327c4cb8c22982732bc4cb8c2490173344659880b192d30466078629044e0a4c1b9836724f2022a607c08b0246009402d86991279301e1b9836703be079406780d300860a5a602c12317ff00e4043402b83c607940154bfd800e03e25fbc59d07161c225b6c7ad0765265e23b847519bd24f662f8c6f049a316a411c1e303be46c23dcc7b9192e099465047b98496094c659463584c232622c2c015002e18ec605414790221722028c6dd0a45009e02880270816108466c40519992333c20a8ccc804f014466d4025804a009c2bf836d0d2a1c4a055c627007e18d2028c40919dd009e028823d18d6009c028820f03c60794055803d00460f5449e40ab98be009c02888230156083c39b837306ce0a5489185850af2119c3dc814708822db4203841d19b5051e0a38cc8815709ec5ad80ab132d2d6e01e8ca281572d6c8d680aa96b70fcc3dc827f08e6323a4cbcc1104fe3c2a411c37306da01443208027223e0b1c411893d98d631a42398c749277053c9a343df98b2095463040ab8b0a15fc2bc8583181e09fc643405198be02ac0288cd10b0a15fc2bc8583225e0f7a39bc1e303ca0f4c01f802287bf32741208c86815702ac6358475183d02ae0288c5f0156301c66840ab86e60db449e405198d607940f1913b0b0a15e4233820d004e00f40118051180607940f1820d007a008c89d8c65088233c2028c3d518d100ae106803d0045009e1b9836d03ca07840558c1307be33544cb8ce9004e0b0c07c847b1851009e05583df17f6304c66a802b18be24ec5ad802700a2078c0f2825704c23c2c662913b247647c48908ccb18723144675840d0e6d1ee63dc8c0e8057078c0f2802b22762fda1efc3df18262fe44cb847317fd265e62f802516b602ac6098693004d1ee62398c1887bf317c0558b5b1826009c1ef824b237232721efc0ab18be2d6c6098027004a46e423984750d2616141b9857f06da15e42c181e503c20b0c616414788e6334a04ec2611985009e2c281e303be15e40f281e1182a2ff46728cdb004e24ec20983cd00a2305c3dc827f1916083489d8467199e2bbc4cb899b013a008c0238c3d028e1ce403e81a3034a30120a3d1110e3e051c1ef47b9982a2ff46728cdb1276305c0288413004e16140f181df0af2079412b8c8b041a44ec2338ccf15de2db44cd8023008e086c61e8baf0296054403e87b907bd305e0f181e50882333c89d8b4e98272d6c8978c6e981b1bb42934c0b8c3a0dc42c186590c161bcc37686b4980f1a4c01240ab96b602ac6374c05a342314a600cca5193a11ec611493d858624f25fbc027005a3032392c4c50e492fae12b8261190500ae015802718092d6e62f826517d917fe2ff867e9277043c0848c109017091c64047379016069439b48fd83c6078428a8198905f086c14a472b8c4e18d622d83ec8c2f32c41ea8cad07a632ac2bf85790b061bcc3768cb909d232ec29184c309ee26fa15ec5f70cfd02ae34c802598be31cc47e836706e60a6c01280ab0c2e18d42c18579007e00ec275858508da0af4141872b088a2dcc49d8c3b105e47ac61b493b898a31b2395c5830af200fc01d84eb05061cac666937f199633740868b6d16e628242a0808114e920be2c2857907b610242368b6c8c6b02ac5f6461786ce0dcc14d88fd004a02ac5f682bd007e31942bc8585007e11b401d803d0506111430b84450af21614236836706e2))) (q (q (ReplayFast.packedGroup 6 0x31a29d5c3431189437e29a90dea753060c1034ca78b4e329a9d3c59908861c229d2c007046d4e8e8ef8845046e019429453a19ac2091c6e4539f873a0ce41db4ccb85ba332a9cec08b1a75486619b8f28999745b407d921919954e6e03a8079154108fe2df83ad047d4e6619c8a58a1a316fc06b8bf30406432c34086d303060364868539786fe1c1a919c09b03d119ce3399232a72b1b340b78312a72719f414c435f81ae1a141af5391814237829c7d1db12794e361b5829c9c6703ec719538b86fa24f29c4c6810da632aa668c34919a149e61d685bf24f14dd602b805f03a54d460e58202a68f1b14627444b89320f74225533389264d42668d34719a2302c99982db16214cce3468823266616ec95093751e594e1e2ba858108d94e161098f1ca70743e45f752eb8ae64baa9a3d16d19a1478e1c9821d0d960c3a881c18d2205456602b808686330dfc3ae875f21761dec3d6831899e7032c6794cd199a2456407d80f519923394718515999a24d1c34080fb0b7e0eb493c91e301b2081c8ac818301b62d545cb8ad91746124c64383f50b661d743c787f308fa15ac28593718da62fca8f1c0fb075a16fc93c8cd119ca4dc49a38cd10d0233941ce837f23c64e0619b83b2a3c71eac3bd822f0571334666891e29c9308bc72451e381f6478a668ccd1268d4dfe1d680d92405334607d8cd0a6fb1b2c189537b822e1cc43bb53798a66437a9bacb3d07ea2d229b8cb55172e2b642ce93638926203a9afcb55190e2b6225bc189096d4d3e24983f508fd4d1e16e80fb01ae332a979ccc925e549ae3c8877b045e0cdc93552f381f64bca99ac6b726571534259884aa61f167438452f183c60b9486d40ed8b3a0e2c97881ea81d703b40754ef39ff23bcc18d9064a60f4c2c93a8ca0a5f705c49a74e4f9c9e4c8c7ea52f381ea38c2978d0f9103d4af60508c87256f3f3c94fc7750ec538ce07a8cc91c654a5e06c832ca4f3474498e526ba56a0d64158521f843645e290cc0d719a30eb42df91a119a1480606b868511ee23cc1af51e3999203d47198e410762332a8e8d0cb0122330a668c6890d0a0e4c1d685bf03c2432c6618cd1012246f61c9867b043a0a728dbc39f100209b499587aaa36316ac2c351a1a1960254661519182c205c4011518ba1d20ee2650c5990cde32828b6c8230db61a341d5826f19dd457e1cf8b1e847f08fc030920299cf0dbc1b2837319cd44ee1b78365061d03ae0758022a26b057401151258406439c0ce512385ce1ad21efc3df187d444e1878311008e089a4a5c94b129e182a867c2e70d8a45127e0c5990b3a2bea78ec2e50045391e1c990db21e20b9c3054e2d845e391a62ac2cf04da0e242cc866f014a31e43bb87a9193d30e61ca8c3918aa330a679c5a903f533c639887b299df0b0c67082c699d73dbc78582471e3933a67178e2d048e38f2673d0f11f820dd2672c2d505b62d52670c0610ea1337e0fc90b30082460266ecb8f05a638c45c7932319b708bc1698f1699b308bc7174cd5a2be378479781011c61334e0858de099a316fc1d690cb198643c400e80950c160b9c1ba4c85990a0c52667c37521e23336139860a999703d47188cc981b62c7a663ccc3012a024414d4cc5843a0a62661c2032196017c0794cbf8862036c24785b3090532ee2df83ad17e6080c86586dd00be478a65cc6b10c1532de02b832c8eb71d6c3fe4cb5845e32ce69d8f171963016c11b4caf86b20aca656c09504f132ae2df83ad0e29329e0ba81fa994b0b544004ca381b6123c08c4c1f8b4e307a650c0a5193f123c9834c798cde31e264ec2732465326e1ce90ea992f1ed41db468f8d1e48ca649c68101ad32463da83b8991f1dd47e74c8d873a0eda645c395187132260b784ee98030b746004c878b3a4d32642c36f05393206181829c98ff0ce41d94c79814a0a3263ac7a90eed31be15b877b0f5531ae1ca90b298d30e4c10e826f052d3196343868b0c15056660992f0806700cc0ac4c5f86fe4dc262dc38726e931560049190982b169c60a4bf58b5e2fd249dc3851275314e259933498a312349b14c4f872a4af2626c383253d12c61e884b098570e1c6154bef87162fba47ec06711f908963168224989316549794c45884646f261fc035240130f61c4930e98770e5c9354c398b4e4a5a421c3d5108530de1d2885a8433077c10c4c35872207da617c04b243130b6025918a9857166c9bc4c298b36476c9bc4c278b72155c2ed4c258b360edc8749378984744cc2318294983f42cc0fc809102c530761c5859d0ebe213c0f592b7103d306e2ca814d071607aa60cc5a1093e175a60bc37b05b60eca49ec59b127930560ba86cd09d9304e05f931c9823030499e4c0d8b5e16442e54c0b8d1a035a600c33707752fd629890de97e716fc1d6871097e310c42c9857097df16740f64beb875a0e9c5964b5b86d60d8433e829a969f1b7437e49d1894e38e24cbc5a903f124f605181ec90470eac346870e90171b6c89a435f875a16fc06b87110d1244d2196c3ad03fd0c661ce82cd04da0ecc1af831905610cae196835306550d6e1ad880286a30d4440147bf8b6612ac9af850282b3131c17d81588f73128c8fa473780b204d40e0819c8e4b390c72382451a0d196660180fd183d18d600391288aff017c0d045798cfa033a04ec01722d9) (ReplayFast.packedGroup 6 0x4c0774cb9a1ca32e42c342e985d20dd2a39c13b28e31acc1744caf995e4ad20e8c237196201940e8546f83ba2afaa30c5a902ca5182a36c37f0662312486bd0d722c933ce1cb8cf2a8d7094c7ef5469874a4b02a22c14b2889519e2de91aaa8cb085c78153ff85c24ffaa31c3790601518606381f4a8bf0dfc384545d829e4d12a2dc26d07021c8aa08c39124191c2e1c2870aa6db0cd4180432785c20e74646936d064d4366a0890d8a82f0cc4a0b54198d9250629ffc38327fe5032a2cc019002603caa1bc6dd286d515e19a8328a8ab0adc3c2877d0ad21c8aa29c66305314a261d09288a8a30504278544f87060774a15544d8706052ca028c4ca2030e0ca069101264d512e17082fea6df0b849b7544989de16aa9b7c33126dd511e19a82fca71f0b549c7541ba1b2207c0a0941aa88b053c57f5443a81a43e46245441867e4fa4626543fa1f2332aa1ec65f192d50ee218848f09054ffe0a893fea87303cc10354378a9646aaa1ac3a528670e3c1e1531f84fa1e723d0d31f0f4150c60a88ddaa85f166c64f542d85ea3ca2a15c78b0f41506e35b8e32937726ec3b0465f8716506a15dc2bb0cbd50a614a86292845010e14b8043284f188c11454258d8645d2a11c03d04510ae60a581b6856b0ae41aa82b4a843487414c541f84d61c8aa0ec66308d1506e3af884f21b20be440f541987ce18c2a0bd4130f6d4c9e0a89326a82b19046705413a6da0ecaa08c2fb103d503e3648702a81b0e0c2cb815103d5502e3d68c8ca81300ec0bb540783120ba290ec04b243950163b0878b05f9500e0098176a5530b849548326a8030ccc19b8baca7ff440418053fb8016004c04153ef8d92182a9e8c59d07164f445f7522f85360a5c021922ea163006c00680ce813b42c404e53b9820a34ea8aec00702f130e68ae8c38a7370b1c161806122e53346008800701a104460888c0b19a143168748c1699a343149dc8cd1022203ec1d5868d27360b24387808b03361bbc37692a11a4635146a38d41231e105455053b9868e43169dc90c501f64ea4045939b1a794ee68628cd199a22cd2862c111075643129d4c33706762a6a9cec33b1d5509d613a80b522a54e661ce83b2a31f061c5a4502b87ea40aa61cc30d1872089a147d18f051d4bee11e8065058133760208043062508f6163823d05810ef62df91d082230ef40888cdd27de4bea89cc5a522714d8e6a38d39048e34da9afc3ad23a14bfe00380f2a5f703ec9cd939c8cbf025432f4cdd99a23372088c34702214bce06c93a8a57b16a41ca92faa53f12ec2c3521986f60ee24ddc759037526de4db89bb0045480636685a7240104460468111077a339490c4c39861a18b41884111811a0ef45b58b8f0222077c07d8c55179e2cd493c85bf075a30e285ec4310f09339667290bd171d48060ba8e3287c70294337828a851b0a341f187770ade1ea422650bd85aa0b3c5b54cc9a53e0a32088c0fb063204445768cd1077a32ec56c8acb059e4bca18cc38d27e904462ce8cc902220ef4672831924024af485e87051e71480666483af19a25002088ccd1077a33945aa935f01421d8c3a28a89163e48145cb80d900ee0442119c23504664bfa719c54b219133261de808d26c515ae2d9878f0fe6120c2b5850486330c640468aed19a21b2c90093991c651d0e86b83b8863302349fd93ff28020b3c0508cc903ba321c3a1831927722a6aa00c3bd01f62dac53d8ce516e201dc58883ad0b7e4f346618009010a34ea664c0d9240a33229ffd3fb077a2e3c4ab895b15122d5467280a1172e01dc365835f19921d0a9fed0d7103d4fee1de8cd126c72e3c5b5859d059e2f2406d936288cb169423241b98ec21d640dc53f9871230f48c78c789fb3154c380425d84ba3f629e8c76727a14fde0508742a7eb0e9c1e04d6d9aca354412e8d6c8ecb07743b253f38d121c3a339c6850ce54ef69de8d3d1e32094c7a353f183b607442a981a0a7df0b4c16c8b5482371d1408d53ed8b7e43929f5c48f27c94fa687483b6a7cb036c08b47578eae06fa966c59727c933765c780db19b9354e6a98fa9259a35ea6a9cd5304a6097c7c953e78b2e0df49f2c14d03d54f8e16e82d3171d4f866c08fdf048a3eba6a9cd53048e358a9efc14d26894f761f89247008a0a529edc00f004205e29ecc011046d4f5e2be80b30131332e1c5893c877b0ef41d38ccb075a2cd29eac38b21b14f3e25c86d90d8a448a1ded16d07794ebe2a985289b93102c6cf4cdb9ae236041268dc8877b332c1de8347166a4ebc66593cf19b532de02c8cb6a7a70b4c1178d62a7a321643854d7d9afe36043828d7ca79f0d1c1de45798af20a529e6c20300be432a9e5c39302e203140f953c981064f1c01d81f29e6f3c5c71882af1e6d4f1e01c808299670dbc14a43bd99964f1c1c983bd171e0b4c794822d047232cc32082671e654f1e1c983bd19b7336c5c753a1a74235c29e2c22f1a714f0e02b8087001203ba9e0c4bd0b0d1d0e5f7874302214efe9df825b049e3c029dfcd39048634da9ded3bd04a2093c6a353bd9e3e099c69c41b7871606dc86c51e180ae47829ddcfe91ae2096c7d053b980ee2f229dbc05903394ed696a91df0e1d4ece1d283bca763016c3a853af846e4c8c03281fea75b37fc6bc80fd1ca11d563c88754a1b70ea486d4c698cf6)) (q (ReplayFast.packedGroup 6 0x10348414e4d8812105c6ce47b98dd61ee47268f7d1f9b10247af43f387e6420c20390a487e70fcc20795308d071a0c7e6500384860954a918fd69f8703042344e4d8c7a100c7b64e2b866e26423dcc6552a6a0f4c1f783ed0f7238ac801900b24b2393412a8fc2a017128c2d286550cfa11ac14c8435041a202a801d21323ea48447f980591dda0c6ca9a4e2b8f7238aa7e1d1d3206d38ae32a83ed0c7a54d471580c32762496472682551dff090c7ef4e4da3a63f0a715d21323ea3fcc12490368f731baca9a87b9208a092491090028f73103c3dc865507da016490884a31ee91ee6376863d0f724ec477947b98caa0fb4a9a87b90d2e128c8ac8e4d06363bfc23d8e2a9c9b402c23d8e4c8a17475c28555358dda3d32a99d05b0812414aa98d07d08124242a97cf051e32091469e552d875a080a8c5d18b0ba154ae2988c0caa53168498655279df20c6c80155258b3e13a2a91cff308123fb2a90c14109dd547e2bd85d6aa3b1694274452b898614aa7e4cfc90e0a3f32800d0030e0a40028aec01322b936fe6de8dc30e0a36fa7ddc59f1f75546e3ef85c89f7713a42bd85da8d073f0c2048fba8c6718cc34151dda3ba1722864c59f0a924322a8cc59d0b8e443c40f55178ab6177aa0ec8130ebe213c5f78bf701365072a8ac3ab0e1d544e31f83fea603312435e9300aa1b0e0c0f54c0980c230229d9d50d084a106480f44b787224eca0afc15f096d1a3e13b868e9f83163c7e04c278b3e309a9b4c38326d10dce1b980270cc60d9c14d52c7872e4b1a2a3c05f0a8d30a61c38c28a8fb0df4a3e53859f324e12a88cd93083a36eaa87c3890e0d541e1c381ec95834c2c5605501937e269429889a0a9a3154c88a539586924e524dfc5370a7a26fa11dc20f047551f69f481ec85cb057417250c7a1f24c2a6e9c2d11001307660e8bef06de431a080d47d0202340c0848dd2a75b01141f64dd9a75a3436a808d0d021237627cdcf9b29a2340c0878e38a96752cca83810f1a195436812840d205d54263659508aa1732141f55509843a18c2a83d4b31cc5538ea6694e2aa0b0df48a854e39b26538c6dd4ffb9ff636ec1268d6aaa0735ec6ba840b1aed540607f810319fd53fe2c0857709d953f61c381eaa9f745341dd54f98032002c06854f7888a379aa7ac6cd09e153ce09c8178a9cb0834a72521f87260a5c90f829a99bb33748bc4ca7872a329aa78c445133553be03b81bca9db34ec79982531e2d1b1e17386c6a9d710948394c25870e3092a74c537168942c68588294a9cf0df40f654cda99a41fc2069092a9cb084414b54e388163682a66c419084a41a2a54d4a905ba5332a70d24308d1537e66e918085cb12ec17254dda2660fa4390862b0625187e30f8623061d536e7908a2c9ff7092c1328ffaa9b318841f74cf999f22a5c29c8bd099f314fc2988a98990b012c642410d99f235cc0868d86a9af0e1c16b8c28a9ab273429f89fca97b0e540b8804503e5334ea5e8cd2a70b3e9c7eb82451af117fe2f885fea3230e549c28311061e08348c84f999f3235ac1208d589f33095c1258f98a9a7028c557525787da003430540bd817a008a912c5f50c0619fa184c62924ad0b961729224857b17b415e4307860e0c22a68cf9b0206041c6a154cf97122b3c49e8a12a99b27c416b94a88d8f1b1c8ba54cba9960b741698b86a99728ac1688a14a99332ac1d684050405333e1c98ccea98f0d8438a5135808244d28dbc2cd236d531684490a1083236baa61c2d11aa54a6e1c9929aa95f189c1f44fb3a94652ba080c10301fe33da07ecfb30202379c07e8d42820304040828cf6a98301749dcc03d010d3ece71c8dd30216340a7cdce3127723cba6b6c0a501422ae26adc03d22b1099e2d785ca84a3356c1288f9b048e097c6b642519ab6099c1288d6c9f3735541298f949ab7356c7cd824304b635b27cdcfe3048a362a6adcfb31f36093c6ad4c85872601140248c84a97f0e7c3a1549ba95a526aa5ed4bd1bce04246a154bd821a043c67b4cd39e5e334c69d54bb8bf212f2a5bc2e5296d52e63148312a96f057409f54b584863c0aa4fc7f329393c8650b82cd14112d36a4f8b4c861344cc18484ee9e3b0e540ef82aba1e23c741ba42a785560a9c79054b38206041c6d7549b960e2c5416789f6969b526c5a682d91425527e16e949e8e870dfc3a19396a96352cc16e94b0a96727cc16889f6a9630b4c58a49978182265aa57cb1505962c1aa56d4ad16060b544f854ad859a0b6c4f954aba07e37fc1428fa6a9532c1c16c89f6a94f0e8495a54a58aea04faa51c2d105ae2c0aa50ced11af20694748549f85a20b5c501549d8b5e1402761c0111d8549b6337838924d9526e16982cb140d52662d38c3aa7df1b0c9f750e9985643a490c5497845e3b22a48c2cb292152560f09475040d524e14d80472589524613682b2a8a730bc98b919508d105b62ac816d03b54c3e1c5875f109e2fbc987809b28a5523e8ca926503e552361c891ca98a7169c6295475a8e60dd22bfd4750afd522e3828eb6a31f463c535517f857645faa44c5a709d5521e062948582ca07caa41c3ad05920672a40d45928e1505e1ce9416a8ff08bc15a92a70655348635e81511a4151f66f08d3b01fa38c297fc00925fd51ee0e38202a8f3002400380f0a8ef16ec38954758032) (q (ReplayFast.packedGroup 6 0xf541e9893f07ea0f744a489450a321d443798fe09f8b003c00b9003010e0f4c34f907f1f8a42ac60284a305020a6470c90eb888a24fa7dcc40b04b23ee2863c18712494296a668417085a108c83550838b76161a805c409082a36524dfc9bf139214cc4e2471b8b761c6a801c3d32006402c20b9043881234fa81dc4211b45402e801900b07aa0f4c2118f4ea0170f546a0500387aa0f4c7fccf531ec610346a24e238752432a239c4731f15359e6b38e1d1c46168c46f4e239c3a359c71182309fdb16849b24e2383be237a6b3ce2307aa3db46b384090e3a3df2726c017001e022270ece4d07a60f547a780051c3a3d5420a8f53083234fc00b800f1e560224779c3d3039e098c79f4e4d800a3886710840b1c3a3e12710c3d51ed938761ea8f6d1c46003c20684091efa353c04e86f71f223d348d3831f1d7938561ea83d31b923d3c2088f549b93101c20e8f649acf0f541e98f5f080e3db2636c4251b910f261e493d490bf431c61548078982332a3e3c38d0f8d1c768018f748e370f541ec80508983028c94344b188624b72257c3d31ea112b63b087eb099911c61d68465871a0f0a21ec5b10b9508ee449811112f104ce2218f5680df0e2c3af884f274e2fba002c06f135200142ce823b134204cc71088130b6217342448465091a266a1e4d0f917ed04ce00283d507a63d4c7b183c910261d7c427813317de2fdc2d294f0879301bc4d4859d0b9e11c42e5423b80de26a4002859d03ce0f4c25f823b1ea631b41e488130b9e172c24485ad201616ac87243c98ebe213c9ea84c9103d08ee1e98e4d1ebd01be00292b100de266c2d0849f1de503b635b814101d901be44180050716079c00783d3003a10ec051893d019e1d9c42c881f0d6e01bc4d08e151c9a3872037c3d307b25492002c00504762684255806f0a5e3fb44cd8ff90ab626840ee88b318361d9c5f8423b8aaa01ba118c5b721c904ce1e983d90ebe213c9ea881f02821adc278406f800a14bc7f6899b1ff216740ee89a90b96204c3af884f27aa2fbc615881f17ee00bc04d843d013e24e433184450cd619943d184ab095e12b44d0855910be0f240108017001e0f4c00e88b3189a259c3609229106e08ec044871d00de1c6a002c52f1fda266c7fc885f0b3a07741e48021002e003c1e9801d134a153c4d485cb10261d7c42793d517de30ac40f8bf7005e026c21e809f1272198c222866b0cca1e8c26086ab026612c44d08807000a15344598c4d12ce48a411d808900df01bc1188d669ff316cc4d2854f1ff1400e63e90029fdb3fb4805891303c2400c7fc500b9de616847fcc5b113513fb62ce8fed0912388c63e90031352172ca8c8ff9102616943af89a109924f52801c5d30baa43927fcc59d07a60f642e5951910261adc3af93d50282132427889a09fdb16741e98ef30b4226a4a0e85ca9de70f5c1e9936508ce198c04d8ee5a7062fda726c4c3098a03b2711c3d31ebd11961eb83d307b21694274846508ce1adc331809b27a13886427875f07a6207c9ea86b70282131c27789a09c3f410c27f8ed09c17016c8e7474f899230fc17c874e9ab336ec6ac82591af138061c8928e9beb16e42ed4deb9e6235140818e3a9bbf4ecca814dd19ba23abc27d8f6a9ba313e427b8eba9b9f373c73d84c31d0d373e26384c51eb5373623a8e3e9b8715642774d71a43a1b349214d35871643ac5fb46119a6a47522f2c1cf0111015602c805487bf184461f83df222217949044d618016001c0ce4d5b8242356a69ac0472471340654e866f14e533de09a81c5033920ee324919c8fff1a5c3ff84a5093e20ea3ffc7ff094a127c0698cf71a02129424f80d31bc2129424f80d3049a377a680c4a5093e034c6f08ccd04b23772666c05b277120ee0698dea905718ac86447ff893e129434a869701a61ffc7118e1f1c02095c1308df51c1608943828e208fff09946f047c7868e45ba3dcc39103e50c0e18181368e574d8c12f82531e011b660a689bb25991a9e33e86a083031eb43d9875f109e1fbc0c0881e8d070eb487a4671874e1c4231ec5b9074a080a28fc7c709f217942a286c110721ffa28cc4ef096613cc2748573257113ce02c803b09e5093e72685191b59089e28f92a0813b18f404e80070ea254d404e8227007e1bb4025824e8c27184c338909708264292338c41708524242309cdc31b72103c6d6424fa776093c1218d6087e70fcc84890710836425a113c09d2a6a1bac113803d0c2646b434182550ce1184e04e8227007a1bac00395350c26400c3414671a08a40dc20490288c2718f489442278c7a027400386eb1c9a184c8948518813b195431e86eb0f7202743729535044e184c28c91ad080a19c47f6831b1dc919c621195268a3341c42119096813b1bac31e86e50caa54d43dc8227013a425c91b84052a4d027632a83ed0dd618f437295350f72089c3098429013a116c848903b246e092c7fc409d8caa0fbc1f685a52a6a1bb4338869708a602741309036813b195431e92a1225e1b6428c851f013919c68488405246e3bca309cdad246e35c4a9a8405063634d2113ce4d07a60fbc1f684bf0876402c20784171ba236e491f872b0d2e34046e68d811b9e0a0c30986570ce220ac41d82551ac20834a13822705d60e4c360829b0d4e3332805cdc304c24112726ce4d1b86) (ReplayFast.packedGroup 6 0xb241d68fff87aa008400b83d90b761b740cb852c93930e7c4ad8c0b1255253e35e8e8684cf0bac1158995039617cc30282671b1a154c4d489c50da2272435e8e87038a3ffa449c2e12899119e1eb83d30b52128c06084668457253c47b83910c0217ec2f98021001e181494a822b129641049558893017e52640be81f29127224c2fd8017001e231404180751a7609043a88d38a08317ec30086050be608ac4a5800f252a08a44a788f7002e415461a9499118a4104449505592f217cc30289c50da23f3635e8f1084574a544bc894f11ee18042f98021002e003c00e827b0456085c78182d9112644244db867f1f9a3c3a820c08300ea34da6c6c55904cd34566e78e80929f023494a81e70042003c4a7834b02ed253e046929512f20b841a5808d065e36344ad929512f20e0c0e585fb002e003c4a782fd223e08bc7468257011234524a7cd8d12b64a544bc85f3001e1e3485d8229129e0e84135944e929f253c1c7929512f20e0c0e592330529253e6c69295129d40fea1582fc929f17cc007822b129e256c4bc85fb002e447c801c2171f8f0b2c1178f929b1b4a542f9800f257602344a7822b06964a544bc81e7039600840078177042e39d2163c68d058d072e0e588c5002e003c4d4808900f60f4c6c683d51a8234fc20589a89b1b36340e58e4c9e8f0f4c1ec85a729e9392e2d480c103f536366c68e4a9e0f0f4c1ec94889b1b3f1c0e588c51e8e400c7838d8ca007072c19d88c49b1b1bdc37883d31b1a400c6c14f479e8e351a801c4c9138a152c8014fc7839623141ea8e4b1f8e3c1c6d14fc7839623141ea86f71e8e0cec6c24f4783962314783c07b13513bce0108017237d38861d6935a9bbf16a499741cb83964aac4ca8fc707aa154c2ac89c9135227146ef81c91e0e3bcc71083f51f723d02779c3d31eaa3bcc7954f0787aa0f4c37886eb1ffe13247568f4f09fe3d726efcfc71352154c4e483d507a6377c1fa8f4e9bbf3f1c0e589a90ab22714955899507aa0f4c2648f070de238847a383b11bbd3d1e7a08d3d08323d1a0e5c1cb1f8d3e7e2068d469e0f0f541e98d4b1f3e3da20e5d03f05d6072c2f9800f07a6154c2ac86f5139226a44e28fff0452132417d8f06a07f0d244bc500393520fd44e44fff87aa0f4c75c8f5b1ed2102c27f8f810dd63e327cfc40d1eb5357e7d58f9f0496357a7facc0b1fd70eb46614747870a1d1c6244fe186fe4e7a7e6c66f129d26be2d8848d22a922e64d7814d11713f1e1f98267189f4aac4bf49a1a77e54ba4a2c66f18b5099e28c83f304ce313c38b89a884cf099c1f9896684cf14641f983d307b226a438b8e1d0e36237c4a2858f04ce26847e2c813109e3122627cc4f1c3a0fcc46f4c4f86921c6c0108017001e0f6460a839502ce3f147e386b7189e0da485981db03aa4c742b981a1219604740434fc78e360fcc2c7939710ae1fbc133c9a52a02099a7e2c5191c970fcc4d4493987e625fa28cc5df0a32129424f8025046114661f985a11336168c46f85190be6005c007801d2562220c06785df0d32021c0518ded0cde24e414c8229245203cc0804025802e003c8bb80248cb343fc32c8bec9c3f077c70f451987e6177c252849f1336220c72585190146029446f90bf127114662ef83f3094a220c28c897f05ba3782725c5df093e1294007801d22ee033c70fc5a30461146628c808c937f387c81649498b6a149228cc3470bf617cc00b800f045212be3a8916287e70fcc80192ab1c990fce1f98519095e265429b871b131d12be2579003002e003c2528086928b05a4a4444af8a3225141ea89490a32103c257494987a63d3a1f9c51907e6392c4df89489f730ec47964e519e7e0ec47954e4b9ca2392a4dfd003002e473c0079223010e14641ea83d30de61bb425284ef0a5226fa728c42108120f547b24e4b87aa0f4c7aa84151e9d25264a4851907aa3db41e98fcc9c8b16e46ffc5a30bb5252628c83d512923d041e984091e7d25261d883d312921024795494987aa3cb21f9c51907e625161ea840908363d821f9c3d507a60fcc28c8949128a003c00b90030a320f541e99223239e1bcc376852909de177c4df4945928a0ec480f840f204125261ea83d3129241ac2139066929310542079074928b0f541e99533081e414249fc98507ba2622419c5732165146649f85f3001e14641148017200602244a283491066021c4a481210d2e48846ff82491e8937fe7ff847b1c95252600780172006022428c88330be608a42fd83491292101c830875104923fd24a4c5fb002e0f4c82a875104923faa4a2c3d31ea624fc2058f76927f0f547b1483387aa0f4c4198945205920ce00780172006021c1ea83d3205a20cc09086971ca211ec820451987aa3d8c1e98519127e251681e840b204524fe28c83d3127e20cc00780172006021c1e98c050d32128c14c8dff204643ac81f493f8a32005c801893f180a1a64a55493f87a620ce81c84072045146628c893f0d3220ca49fc3d31eee102c7a9451987a614647dc8f768a33146434b8833802e17ec1ea83d3127e101c4198241128924fe2fd80171e1609043a88ff48a33400c00b86a1180a0a642fd83d31f723f1400780172006021c09084a3127e090428c89458ea23faa49fcfc708f6391228cc24104aa1464140827f1c3514662fd80172006))))) (q (q (q (ReplayFast.packedGroup 6 0x26d44cd88b907ea39f200bc017004200140e585190a9e067444380170bf61a3400281cb223e146421f88cb12321a4c149916292333cd41d88f4891970f5437786f717e637244894887802e17ec34680050396447c28c83d3110e3ab478d86ef06463d72443c3d3110739447af486d9f2a3e8c1258d5487bf3f541239016825700140e585b70d1a129428c8021002e003c00e80d5025603e41d683de8e3b00140e584a50a32003c00e871d01fa035479783b11e8621b47b8869305263dbc12c8f0a90db00140e585190cc61bdc35240fd800a072c34684a50a3216dc00b801d025603e42ad83ad17e63bcc10140ef800a072c00b800f003a033c077893f0d1a03cc902886d003a005c34680f3240a246405188ca81df220c244801d001e033c00b88870d1a26dc077808501f9221e00281cb0ab61462441c8870916220a49fc5191bce17542e98c0321c916b649f85ad20cd24fe49f897e92f33ebc7e8824d1f41259e2e084a6924b03a4711491f888210fc6f643df8ab60f7a481c39f077123be7a894f71ee123a61c3828303d9237e0749204918b0dfc8a748a18b22265244cce1507aa0f4c7a88f6108163dba38dd51b281916b62d6898e8c0b0e9c99245ad87ea25fa233c4191b210f661ce881a83331bac5f9400583321c6c00283d912490016002860487b30f641ea84670e2e3db2233c3f51225066600283d90042005c00e9041136e0664078846710da22842d6890301b60b5471845ad90461bbc19c90c71d55119e1ec9041000a26dc45089250a721c5c7be43dfa906080a04ed2cd029a1d5a002c3d9013a001482083df07b21c5c70e43df802e00840ce83d511be23bc44c83f50e2e061c7764005813a0f641ef855907e6237c38b800487bf1c6c04e83d90e2e0f7c25183d51c3a237c477849107ea42421efc3d90e2e1c6c04e83d507a6387446f88ef11d2238c1fa83dd20e102761ec83d508ce16b4462871b2a02247c2df83ad01ae2fcca9692050b1e1a04369818301b225e438b8967212e02749a886e7039207141ef49798b1e1c5ca8089670b6212441fa85c7136a204421892d292cf16c44cd89a5091a15ac40885c687bf0f541e9871720e2427c82f909d1b5a3a8c21282f907bd1c6e2a9871a923f231423383d507a6244c48c8925123e0fd41ee871720e116b682085ac92c3520ca9645ad88ce077c1ec8021002e16b4872819d0b12169ca9685b11232249448f84310e2e12ac4508539218e315c90745ad8b7e16b423383d90b1e246449288a1091a14e438b85c9127320743da8fe0921b0fd423e48b38b1e1c5c9cb42c787560b1a3ecc7d90b8d22b68a683b690c716c4257c48d0b990f6643184af094625e449c89891166163c4c2897f115a10c41f985430a9633ac4c783f507b224344b043d98b620f4c1ec86cd12ce23641c585c91022204c3c7875f08fa07ac34081410e2615cc278496782ea3d1a486c5b1115a265446c81df0b4e4fb448648b3927226241d387bb11660fcc0468021001e0f4c1ec83470dea1bbc0bb8d8c916724e42c783a70f760b244c48979134a22cc4e488df0b5e14e41a3899512cd26262ac83f3189d24e649c92ab131133ae1d383ad121924e62e08939139241541f94c89875a0b224e4c08d12fd24e62e085fb0be6008400b800f12720fcc38d897f116654041d38e4d068e1eec0ce817f04521d447cc94a092731bbc2ae8bf31ffd12be49c83a705924aac25789790bf617cc00b800f13920d1c3a8822919121bdc6754c89801e17cc11485fb002e1d4404495011f3240e24e4c08d127112be49c92ab12724a5449c8021074e1eec2f9800f07a60f640bb8229095e32249fa838f13921bc43758d8d89e215cc33849c987a627242774c8987a61bcc37b84ee895f17ec00b84ae939318042f983d307b213ac88b85730cfe1c4437286a4927325e448683ad12720b244c7898912fe0fd42ac83ad0592263c1ea8021002e22b4a4181871dcd262648683ad0b7e26241018bf30da6035c34083ad0592263c2d8897903062fd43fc897f240a1cbc1fa80d90909218e2fd8017003a218c30280f11392447c4818bf985a6036c716480f8b22203a4e4c68d1046448416249c58ea20b124dbc021002e00742df8c0b075a520ca1c4605803a18124d4c0db2875218e4bc886310f926562e487df26d1223e7e9904d04824032431d2ab10c626541d382c9111e17041ea8017001e020c253888307ea01ec6cf49958b824aac43183a70592223c1ea8017001e021444183f307ea15742d2807b17f24fb4436497992f20e9c010801709220b24955819d2366244a4bcc49112fd256e0c386d892970cec10b889292570e9c1c7931891ef1b342ac8c88918b05a42ac8f068c0b16fc7fa4267873e0eca11dc21705ae3e8a115d40d2596133a0e5c22b132a0dfc4e4892b138a256c11d88c503961d643d78605076508ee4a588f712562714133823a8397072c4d4854100f606fa4adc94b11ee24ac4e2822b132a0cf49d5823b847626a24a5c22b132a27241bf81cb27aa1d7c3d693810c0b18042fd85f30c0a252a495c22b132a27241bf81cb0c0217ec2f986051b1a4eac49588f727aa1d7c3d683b312970b5c168894b22da256a495c1df0b4e43942df892a847708ec4bc81cb0042005c00783d3003a119c0b389b707ba39ea82ac55d2083) (ReplayFast.packedGroup 6 0x17f488a85f5001a0fbc00f8819003623e4444808510fe03440a7849f1a2d23e62d18607003e12f40ef86030036377c47c85b924e123e648d8915124219bc49d486f90de23e474dc5b91d353fe69588e4510d13a6e2d1929103be007c30392810bb6177425e8e9a9d3b17d400686591f7615541f7801f02fa181c36880fb002a0214457899d00ee3c342db8e9c933b083469f8d13232e352c264896c915f003400f817d0bea181c36888af12c626740a7894e9f7703ec0068015010a180c2fe85f50c0e177c24f90ff180622e4457897b05ba43da45cc8b91ff13d6610183a901e53c7e7ac8f4f08f638d274ec5a32522077c32c800d003e181c94085dd02fa206425e90b3072e451c2c34d159d3a3452786c65921ea22ea4b0c015003e16e44b046599e3e0d2c786855b0bbe43e407d800d0422005400f8213041a006c24f90ff010e033c32c8fbb0aea15cc8b881d323221a6437682990a460e640d0837503fa04028c8c20f041a1caa7ddc00d0ab6177c24f85f507da43e407d8015010e3c7c786820f003e08346fa92910342074c0bf8fbb0de61caa78fcf0d0ab6177c87c80fb001a005400d8f1f1bea127c0788087019e040278fc55b21f203ec006801522e2021c0ed4f0da1f203ec00a801b0ab6168c6fa80f10bbe083c006820d093e021c3958699020203441cb94e48e571cac9b18f1f048a3c32782c75f109e197c86c8f04a2ef0cc48815171801a007c2cf85a302fd43e6977886921f2481289ac59f2619440e987940aa1ff17f400a9128a1f3005400d8c0b01e5256e29a895a8baf167c2aa85d6a0ab231c48286bd20aa242287ac8a5112a22a4760c6bd20a93a760a6814f11a13a6e301801b0ba64bd268bcd171d3a3a7c20f8e9a9d3b10342098e9c9a2f346468b84071a352db66e88f631ef613fc75944df89be3b047de47238e462db2654c38328810946107820d04a1320e64190f1075a227264cc5bb286d320e0ef90eb03c22414107820d066632646418241195143ae006801f04260834187830d0d9a05e2863cf451e9a17147a148ff81b623fa762c00d0036033476280d0a13b427486350e98b6e4cda873c68d058509fe8728f0f04fe3cd2872c28505063c0a866c9690d7a26aa7e6c2171f99431e107820d213f3c1478c82411e514276107820d296a3c5a830c8950142228a82fc2e128ad415619893fe9db31a3438a4e73a0aa34b476c81af1ce5415682a8d1b03563a6282ac1a7034a361a826c48d13f5410e0888a3aa083402c6c750398022001c0674fff93764f527fac8f722664e5278ec011000e3c727f6d2810da13fae2ca87a29fc716e460f4fb7873e0b348744f958752216a7b8c5b309260fd42424f49875203a40ff4f478b7e3faa348c6db0d22545279bc55b1b913c762dc899501ca080278dc74902313c1e29c85ca800b03840024985a1964f344c24ef38b5e32e2371c4bb0326149a370c6e30dc2182a776c53918193a8e9db800b22c139361bf92df077107561a481d49c8f16dc3384e238ebe213ca0d4e1f8b761c3270ec5b910b600141014e158b464a426e4c5a3261908ae2cb81510455363618f831b1fb90c76769831d1d911c7617a871c9acf024402080049aab432c675c36103f1339e031912a820b3dcc71f81051a99333e2348c2d1e1532e62c585ca98cb0eb48734c57895616bc2814c4f8b6a47b260fc5a109421772424d2810aaa2122002c0052199300e0029256939300148c849b7800a333a0b6c00502d90aae00282aa936b001478e49a5800a44d24cdc00527dd2656002910281d70014075498f800a391a4c4c00519cd0d7e002835e930b001460f480b800a202a4bfc00525f924fe0028c64832b00140ca4919800a4dda0b1c00502c502be00280ae82b300140ac4547800a151a489c00522e1182e002860a8047001401148e3a25217dc21c48d9a25e001c8fd48cb8b761b7438648c58242456245cc8b92086350245cc423082e3d3a44cc5952601221e01f83ea90fb1ed4423c331191904d601d8059026a06748cd817c8e3b069c52f460990821b52300d45b0f5913a624a90b4851712cc2a484e8817b085c14540b1800a02c405e45fb800a02e47db45f39d5634f40d28e788a3333e428c45ad8016467a28ccbd317aa14d454d43f3a9da0fcc6a3824b1e3d0fce132824d1a710f7e2b990d487af0b6c90c43d5892a45421e9c58f127210f21b6c58f11890a9e074800f87524462002c005054e0fcc00786090c0217ec2f983d70b6e1c4c386836d19721bac2ea8898854f0a9c48943458b6e1c32153c00f01ad0a4e06c82a71e6d072e05f8294800b00140e5425da742091412f90068463211c118825504b209047f1423187be090c12e412b868a4cea07ec3a70e1d03be0e781c70a51009624a85cc804310442158d8e801f00140e58e1f001d005e2ca84ab029e4c02007c00f000a072c24f8fed0b42198c0138230801f003c00281cb0a3212942ea85d3004a4392007c00f2586003c30085f30cfe00140e58519002e1a9200ec3f50916419a00bc6f70119003e00281cb001e007400b898511b20084067887d014624fc24c897e8043005c4c28021091625fa010c0050396129428c83d507a6153c2aa85ac802f03bc00281cb0a32156c09580fd000a072c38e85190a9e155401080171acd00869ed83d511c6)) (q (ReplayFast.packedGroup 6 0x3e8264dc87301463b9264bc32f192d303e33188d11382303c04d8ee511aa02fc64d4cb98cc6009c8784c9b90f20b4c4a84c0f8cc62704108820d052a0e5c1c988d512ba4c3c2ce8bf71026215c85d8c4d115219f44c08c0f10f24bbc4c88c8392f6125c85a4c0f8b320ddc1cb8709287e2352041cc0f001a00540418978981f083c0068015041a092412a826101063542601c37d22ed072e1cb81ca9383196449982d111a224b243ac20f10ea27047ef8247209127061208259200d25e6107820d10da090412b8d6492e30cc4170946292db0df48c54969892a4f92407c2cf01b6203a4b1c38312792586199833712b9253e107820d1be637e41218dfc92830b7416c8932925f12f493848f38d2a0b12475c3231c5d23966b482471b450346068895c91b7052c7ff48d1841e08441d590e6918f084c1068393061922e61c58717050109f63af88131dd90346068805104a225d419b871706fa32343d687b30fde09f44b485a51c46258c4b886f58a6e303213ec37d041a217c881892e81a31bd412880d104fa25b41ce837d066e0edc2d8818084fb09f4198837d191a0df41068f050f5909f6a21859106fa0774106832f073a32341708d3528fa1eac3ce827d2206250237ac71701a3014412889751d822702028c0d10a9e1bd402880d110ff005400f8c89032e43fc29446f58dba0342028c0d10aa216d42ed90ff0aea0142303c3f51e1103b61c980ec861f084c10691c681a30ebc06888d106c20c3c2ad86f4861f231c18780150bfa44542fe95290c0e180c2fa8c03075e003400a88db010a3eec45c887e91b7007c00a81a1075e0344006834911c92346463801f002a16dc18781a1075e034438888d111b60d24006801511cb021c0ec48db875e03442db871111a2231c1878fbb10d12346006801f041a156c46848c7875e231c06848d18aaa05e444a46f5a1d6003400f8213041a155437a8c0e918f4bbc2db800d003e084c1069281256205e444a871106c20c5437a830c912b1bbc3738312861f0c3c9778960861f43a41d685b70036330a076c213041a0c3c076830c91130e748628c8690cb16e4101425184a22194479871711e6225400a801f118e0eb45f99483059223ac19c81870a723b743778ef890cb258446343b58b1e13a2128c3af129e0ed438b88f30ab6034497785b721d20d244328c19119a0b544448251001a0054043488990ca003400a8213041a1b9418788db010e0e4c03c92251af90ed64a783b5041e083419b953504610ed61da88e506921ba44bc88d0876b1b4c1ce837f075e08349ca80d111a223cc19882e10e2e22241da87ab0f220ca40c191b5118d222616e82d110ca233444488c693570cc44cec37f19361c1a4bcc39d041e083419886bd0e8e40341208fd2929f2fcc4634281866e0eda13fc27f050237b249dc58f11690a068728ddd0502378248ac2cd0765243e9fe83b69177078445d4889841e08441d48888920b1bbc5f948f98a7e32e245dc3ad21e122d63d987ef09d122be1cf914e863b22bc45a831d1d9922d61918d8d1fa922be80d8d8d1da5228e107820d1f5e3bfc80e488f842e0b2c7d7476585c209b43b24285841e0834447428391460a141418faa914737dc1408e04894312846af488981d20b0243ac20f041a25e2437cd73048a3f5232cc20f001a005432c886f1e2e4274122834b011234ea437c20f001a0054120825504ae34e478c834b01111966106820f001a00547808f030496196469b4861841e08347918f3904823c4232cd2ab01111786251812e8af312ac11544a19e4609146a540cd81a21964006801f019a12842d191f925ee05f2250c0cd0af219642fa800d003e181c106817709421b442f088a511463f3445d44a18bea00342cf85552502177c2bd84a107da13aa2f0c01f001a05dc2fa86070da222bc2fa800d002a01ec04483ef133903362bc80d10cb217d40068015003e181c43a839102ee17842aa86d1010a22bc1f7899d019a01dc43740cd801a006c066801f02ee2294430889520c250c445d45e1803e196400680d110ea0e440bb85790c0617d430388890b723fb494085db0b42178433f88b5114a225445d815111f122d668a896d11ca052c47c4889802a19640688579001a006c43a8391019a020c43480f1020121d606885790cb217d40068015003e181c947808510ea15542a786d102fa0fbc457819d133a3b1431e926110d201dc44488a490eb17d400680150036177c24f90ff01e60fb461b88b9121d15e60688659041e003400f820d071e15e42d190b302fa15542ef94e50d32458a2bcc0d110ea15e2444c20f001a0054106889519060b841979101010622ec395859f0de621222bcc38f001a0844106801b0af2539243ac0d10cb2083c0068015041a023495880890dee1caa068c6590c0617d4006801f0c0e083443a85a311124a64368817d21660e5c0688ddf0cfe23e448288b50cde228c0a78940916b22d40a789aa920b3c3c17d8f8691f33a1474386bd219a19bc4a040d18cb221d474e80d110c1222643a8e9d11f121d632c85f5001a007c303817725321b44786887512da258482a487590ea053c0a588e490eb3a1c35e8961123521be43a88651112052c4a740d18b46003400f86591ff215540be90b3072e153c43780d111f321d474d890481a3168c8598397002a) (q (ReplayFast.packedGroup 6 0x131c30d86a90d8220fc3a980892446068c76a8131006514ae47f88688a531c5c4ab42479f3a091c80282451b89091e12f82471add147e1a4895c8a1f1c5c71544db8cde260223dc00d002a006c06686f10dee2722239c9090e2e249a21fc395132d0fee066933100a10f8648f8de286370cf4a6b429f81524adc6154261853e07ca099c8ef123e04ca12ec93311aa02a44c0425784ba4e847d082531fa109362da854f183108a62c792a5189106b62dc90e919850416287858680fb16e4030c49f0bb9016e2c787171c99013e107820d10da25e44374037933600da026cc2f008e13ba025d1630dda268201bc5a702c638ca016d2d523be1c32014cf3b00523e0c0258f5d005a10946a6840b1ed6017421080371ef500d64198202805b00a47c1802d0c1e3532016c0291f0600b478982591e7500b601a802d1e4a016c0148f83009600f479d826308e63d2c7bd83c52446382c6e884ef1b9e14a45ee403784b211cc01e8f12806b08a4016c0291f06093479d402b83923a8a014c0291e4a147c01b8f7b0dee00b46a680371ef648c475d804d1d1204c40258f5d006a00ac7a581a70e9e3b12026c02d1a9a00dc7bd92311d7600a418d8f24806f00a4792802d1a9a474c7b586390c460bac015804b1eba00dc02c8ebb07f61f143a691c906363a2201bc02d1a9a188c01e80291e4a02241a485e51e7500ae0168d4d00963d740158f7b0812474c7b5402b805a35340158f13007a00dc7b5805d0c7e53440444037805a35340158f13007a012c7ae84071ee61a5c462847a805b00a4776402b84ae00a601492211a9a3cec08194151c7d00a601692211a9a012c7ae802b1d1200d479d94151c7e013401487c10e7601f413084231d9900a601b8e9d244235340158e8900963d7430a80291ef61bc47c68c3f081a48dc7b540379ee6488402780370c8d013e7b98d4d021e3cea01bd2211a9a47c475d804f00963d7420f802d00563a2401a807d0e72444461f852a805b48846a6802b1d1206948f88eba8057190401593b11a9900ae0d68f7300963d74036802d083e47c475d804f006e3c4c91d91b9249a3d2c0308f8d0356041430c807d0e7244441f0843f08823e240158dee806f06b47b9825b006e3d2a23dc47b1c7d06b60d68f7b0de23e3434c84da835b06b427a84e523e237420d6c64d0dfe012c7ae91f11d761d443de912d0dee1bcc7bd8f8d084606b426185448ea3012c7ae86f70de63dec6228f8c8dff382c6a6452b8de63e3201bc04b1eba107c01b91f11d761bdc7c886f31ef617147c681ad0a55193691086478c8e353218dd23b0635191e7a582611e75184602491fa8c1f099479d451f9db23c4a26dcf890e0a3e4212bced91e49012e0258f3a845346b4792404b84ae3e0c7728f1300961d443238e3f00ae08a4239c26308e508a612b87511dca3c4c3179243226608a4308870084533b947899243097e19347b582571f063dec20a86471c7e1d4402b862f0096136c7c6860f0dfe488c11480891d760bac0d1851e8c9b1d4412b8f83080619346e647518ea23532772c25704b23e0a323c7511a9a3b9402d91ad0c8d3b9612b8f831b9b0934792475184ae09947c146478ea23dac323847a84af3cec12b8f6b23a6353491b8ee484af095c71f8dcd1dfe3dca6e6c2571b993bfe34b847b88f63e2a12bc25700ae01846a68eed9e4a092c79d425784ae3dec79d91b91e4a1bdc2f2c2491e9511ce2f28f4a84af3cec12b8f1308e635348dc8ee584963c92239c52f00960224311924306921b3437e42579e7611cc7b982571a9a00fc46244739db23c9479d82571a9a474c41a84731ed53b367668f4a9db3090479d4ecd8dee3dea762c6f11f193a7634c8f8886370c6c7a54e9b8caa503a743c599086215c2702c0072255024e0498455229137e60ef85bb096611846294ceb840207fc2b98cea88b30fb41f7845908a6135e26b85868c230f143084df783c602bc1b9427d84fa4da26f6c5a5270e51426f0d21d08d137761be914e9b1b1adc42693969ad3128c7e1432786f20c9a68ac3a11a29359660992c6901f12544074c578a62315a632c5bf18c9357e0f090da98db105c8054c4f883a31b202ac03b00a915262a48c4e8dc716f43714c9d87563b62145c59f051526261b589888c47188ca1146778cee32726a5c3a121a108ce10582329a6f4f34892432786620c9a68bc38321b13456168926a997352bca854c9b86f2505a648c37926dd320e1c5932698f316cc9a74c0f871231e2601c5bf299127062dd86e10e21254e0b48cf2919b0e9c1644005a366001490248ada3a24cf22b1c39f0abe158c24187850fc60d3c64842eda72a30bc47b42a3915a172a128c05112ad03b6061939281a32704068838f29ca198c013821104260e9c1ba40d191a22704108820d01da5394861839701a2254412882d310f10946106829929ca0e5c46a82112186030c4c0859d019a26449878813190503460688251041a300a076c8d11382303c07683610422083414a809b0cc60a8c16882dd10e50a8e108820d03963b9412840ed8cc6084410680ed03960944772809b052a0e4c60180d081db198c33e82a319720e5c07642a384260844013895319360dd41cb88cc81db0e7c128837d03ba198c107820d17ee34d44268857065e42ec07693d501a20bb417a879d0546) (ReplayFast.packedGroup 6 0x111c03b8493122e127c60c864d0b6a14ec491464d87960f3432646598b660f441e683cf0a7619643e4878f0fe611fc97985028c9b36bc844864d20e51d4e1e583cd1ec63d4c260c3ff225617b400383ec888f1d4c644844709811ef61f6828a8ea7111c3a984c18f7a4ac426047bd888e3722392c7250a8214ec4de4725917a14cc45f45fd87fe4a8439244c18bfa21ac26088c88ea71d4c2db9337088e2fcc72286d325424ac43de83d1079a0f3c2fe87c11116219c2c985330b6607748ec47c1879a130447388cf0a660b5481645fd910217f446e47bd911a268c26088ec8ea7111c89a475187d60fa4003922a8e9f0f2c1e88c490d7a45aa39cd1990a4a1b7c8ce460f8e0a132a223c55b088e153c29785550b32183c4de88bf095a23b2307c555088e153c29783d1079a183c5f986d30dde4a8439c889703ba16cc39dc51f24951ce63078bf30da60f441e683cf0672061c2d98cc123ae141a307c8c90c1e227a260c49909811c9634483448dff46d469b8ec32291111e2ad854f0a5e1b8498285b7266e227c488886b1202126422346e1a60a0eb48da8ec30359111e16a839f06fe31fc2cc83cb079e1eb43d887d10f9a111c224866f0136196485f89368cb30f2c1e68077085d193601f805d0109191e70283ea8c470df419f91db189918662a084ac8c1f12b448e460b8da6061c64d46038b460e5c85f8243216512b61e583d10b2e053425693e68bfb123c26045fb85aa45922fac51f0fea140a2f2d30b0cde160642a87d3089d158e3f484cc80fb168403e45478b72168c2ee44c187960f3c9c5859b09811516397847c89ab4a4c40241bf80ea0d040df44d189a2158426a434f81b60e7c24a85b10ac64544274834f26262042295c2d3194514a61d0822f05a60ac228fc3cf07a21e8a0f4d3e903d1143e29f8c491132215c2b387ef11f113ce031882487c308349058098826704cc1f044db82b6083222dc45b295d128633e910488f7029413682cf26f6303a239cd61244511ae8218bb487f70e5c0fc435f85c24a72187c3ab21f50be607482c4850b156c6fa425d84ba0a145298151153d0a160a5814f15e1097656e8a8d029a2ec208ec6b522ea15d42c0846b248d00de08e93c6801b003401b4255801a37da128c00d138100160068004848700346b34241801a3c72109c00d0dc108460068e1c841f00344c2420d801a17ea058c00d016105b6006816c835300344d24197801a266a0cac00d132903ae00680ea82f300341af4163801a202a098c00d12fd0346006893e819b00340ca40af801a2462041c00d02c5014600680ae809f00342a3404b801a182a011c00d0045007e2188c78803707cc0fa8361002b15cc101400d8cb2083c106801b003e003400a824904aa3e8200ac20f041a3ed41208fe8801b0054107820d003e006c0258051115200344bd804f00f6092412a8d5080a3006c00f801525de012c108820d10f2250404180cd2662430c1c9867d2161012e107820d0762427a00ac01b002a0b5c16880d111a214a200ac20f041a007c118801b0bfa00544c888d112a225ec16982cb045e21e449980ed1302125c48480d717e61a5c89486dd02623fba00fc8d100360844106801f05ba0b5c168892d01a221cc0e5871704a1007e107820d12a2007c48485bf17e60eb4a3d804a803f006c1658933069a0e4c45d89088037427400d81790dba03342a7834910fd006e00f8921213a007c0cb80cd00360d241978141121201441ce817506fe0ecc3d78759113a246c0c385350375065e84e8179803e006c1078015041a473c23993e0826325ec1fa898a80671294096400d801a005404492ef010d007e00d820f041a00cc4518231003e035c1d682c90d2e04c4287804f09e646d2098c5fd002a44544c8897b13161244815401f803600cc107820d0462003400f85b902624a040bc847b1c8904c62dc8033019a083c106823104220fec2ad93310bb6177c2d082430d32430a019d1b5003e005400d81c32905006e1078015003e083401981310352006c1b082c9034206745f98197038e1bb46a94197841e083411886e5062625847d184a11d1d006e468820f002a007c10688bb032e068446585530426258400d82310d2e431c493401b802a006c07c820f041a071c6a987250d2e04b42954213842608341a4830c835304c41078211002a007c10680cd03520d240cb819d0b72153c7228c1900a2090c18783930de60a546a992b1278d090e30185f5001a006c33f80d504ba24cc26d8e0283530334098820f002a007c109820d04620c3418988c7072a1bc402881a9183216e42da81a08353003400d80d504ba253a098c20d041e458c10781310dee1bac18e41318066083c10681311d223e9c7eb8245048635e41429014826339dc019820d03523afc09886ed041a083c7c983231f5904c61068fa30a3e0c4c7d582f9026106a601981a90a3e1286106831309420bec098c0cd0261147e10786e5063912861078fdb048640620d4c033041e08342a281a90a3e1bcc250451f8d6e0bec109820d0a3e17944528717062a0e5402888c08bcb0d241fd81308a3f147c45441a9835206c4692454580660a160068015010e022437992ef069204c417d88608263257438b89748067083c0068015041a3a4c7d7887511464f8437986ed0dee0a14827904505f6)))) (q (q (ReplayFast.packedGroup 6 0xd8c1b080b9015a057c0e18357888e163c2cc89b88387111c436892882bf057c43a819503fd005639d80f7002a16242af85650b1e435426a4015802a056c0b2814107960f441e784cb099a1f9c3f687f10fe61f4c39981c3013602fc1ab891710ce23ea1abc0bf015a026c2238875032a3f2c4368879111626e20e1c16702b605940a0844706ae24a44bb87f50d7a070c4b884b713250d5e0b3815b02ca05041e68c5703061fd41ab87170c0a242a3fac87519d5132e48e88752409005622383d1079a132c4e1891d135a16bc00a87b903e6006c4c3839703061c5c4a18503221a4c2a00ac0b9015a005443644cb888e1fd44dc8929099602e4056888b002a264a265c44707960f4498e81f312ee0e5c35e894d099645a461e488b888e0f2c1e7809b017202b405f8195129a3d243378959089e31d47e747f5911616bc1e883cd10da4c740f98397112e1fd428181830036242c483886f8e2e21ba44bc3cb07a21fa442784cb0d7a25ac4af89310e2e4c2a436c09b017202b405f886d0bcb0f2c1e7890b11f6245c38b85e491170f2c1e883cd079e47e43dc8573013602e405680bf002a23ec48b866f089e1f3c3f9949d0da619c200ac195002921fe24685c890f30f2c1e7893510ce260a26ac447138613544bb40f78e76111c2d480f71822442406090d51bbe51840ad880712520504485871706ad201e0fc836110ea07fc6aa818d100e065243ac0e501c2008a1abc3d1123a226448340f78e7603dc4a98c35107e16bc43a83d7121623ec1bf835687af05a41eb487582d221ac1ebc1f728c221d207bc83f01ee222c435918710ee21bc38b941110f503de41f85af0b5203dc48e9187218251844b78943070a0d5c4c39107016a21b21abc58f07a20f3c38b82db241e0d5c8a740f7907e16bc2d490c1230e51841eb858f079621e426a86bd18c603dc63b487987960f444af91f90282133424a91dc87af163c1e883cf0e2e21843a7920f103a24c41ab87b507ad21d699e8363016a057c0ca802306c215649ba81fe90e70ea407581fe90df16543a744d587960f441e785950d7a1352436c19523691cee223873b1186225c2c78447118616bc1e883cd10da1b4ca4e889f10de1c5ca0888aa90df1cb440a84470b96230a436c4f510de060c0cd83ad10d921be8da889e90db111c46185af07a20f341e785030ff21cbc44f85bf1956432c34080d9090d1f663ec847c8e77061c39d486986fe0f441e782a306ae483a39dc83f0e76523441f83cd07a216bc281872d102a21842d783cd1216163c2fa864d18cd219e337844e895b12b4902473b879a0f442d785030e5a205439d88d710c3163c38b85ca8e7723242c785bf079a0f442d785030ffa1e6c33886d30e760d5c82f847111a520fe2238805900a24a241dc0e11067020c8e248078afa0f82256c0e5095900561d2801523f1201606b868117e61b4c1e883cd079e16cc28087f90e5e1f169bf84868f7f10147b64563830646d2240c22f0655111e22387c509021efc47685631c8e0e9c392c6ef24a1158e24087c51b9223b2240c447100a12fc3e287bf134616dc1d384810a5e1c942ed932d258216844b9838f13664a144a344818f7e201c402859707960f442b18480900f111c40287c5029a054445f932d12e512063df87c5088e114434088330fb60f341e7848101b2481449147bf888e201440389110f7e14d495588b0900f201441984470a66201a3dfc833088e20141e683cf186e1efc31e480788a2201c7234833900a16543e28833134612242ef852f088e391c8e686d30b4623740ee85b30e7520ce24491cd0b46168441984890bbe14bc223883b0b66391c369873a90771f1424589b29067077424588e0900f1a04369880a8f7f060c06c87be888f111c41988ab100a1f144c6897d0a660f34403890b0c9a156c66b4807900a165422387c5131a25f4299890b236a060c4034833888e1f144c6883311ae07744028597029a0f2c4be853307a213343f383cf0b661f92419c833100a1f14223898d12fa14cc1e583d1079a242c8da81830b2a13343f387f30b66140a419c5a3100a111c0a0814f18d6257a402c447100a261c2aa8805088e44d44c34805a5322012405c3d1079a0f3c2d9847d26ba140239dc3d1079a1cea402d2ab117a1f144cf8725100a239c2ce81dd137a061c403c5b30be920161c88e47074e372437783c08f9b174c2d191f924c2077c228809309b11f162a788cd0b6a111c3e688cd0b6a176c2cc844712fa168c46b92b110f612643e247cd9832260a3e4c54510051f161e583cf100d1f0621a804a8ea74f542ce92068beb0f441e685f48c9b48149298c028c3337e499e44ad81c2020c6ef4447895a4bbc256864d0ea61964223899911c216dc940861913591d4e2568447116e19662d093028c9b4bdc223864d122e168c25280c11bbe4d2460f464d894a151a292c9970e9e0e544b944ad888e14942979315133222142ad854f0aaa22dc4d989ad095a245c47085b90cb2151a292c64d0a4a54a42238999116e26cc3e0859f135a14cc3a947c1888e0a1448b4525888e193429285b5088e306448b45258b6a306445b8df5031e15d42938525107647ba326c64d0b72111c60c87c1191226ca3e0c4470b72306444289990bbe196624483ad0cb1193643584470c9a54a44cc464d8346) (ReplayFast.packedGroup 6 0x55612c83cd0f7d0016955835702ae0554466800482ab096400081570b2207742d8851f102612bc12c80010716055c2c881dd079e0f442d887a510ae1c24331835702aa15c43b38bef0136057c0a0852f103e1adca7f851f10261734244913f116e052c238896a86af055c000859107a20f3c12c81dd0ac905560aa815684b3055c2d8825906ae1f64491890b255600040ab859103ba227c00281870be90d5e00081570b2207741e683cf01ae1a0428f87db0f890bd688a840500c60cb212cc71702ad08262ac834911ee4e54366862f0dfa058c7fa86850cee30ba0afc00103ba0f441e7875282af111c0af83ad0b7e1c4438986d30dba1a040ab89c682bf111c4944157800216740ee83d1079a0f3c2d9880302ae1cbc0c19297090d055e000859d03ba0f441e683cf0a1500564278c3c8003111c0008929088e00040ab89c3002a32244e38533134d055e223800111ea0f2c1e785a702ae24a48fc899302be2244a4c81f51bbe253404d89b906ae19bc22787d70ef2237c7e7895882bf111c00088f51252057c46181f706c24cf407d8c0b0779057e0008447002a057c22380010b01055e22380011252055c64489c682af111c00088f502d2230c0ab801482bf271c0abc53b134d04ae2de80cd040d000600a8001025623b429b88dc8257000436e8bf31191031e05a80c70045000600a8001025505560aa853f0a7223344de4155917a233429888be825704ac0aa88bd0a6222fc644889e82ab14fc29c89bd0dba2fcc48e412b8a5e04ac0ab81550e9e22fa0abc52f0a8614e44d181558b7e1b74259864d0a4504ae4888543113d001644f85391245000e1d680048003055400a815f1916059c10485e50876068c2c78001248e04ac1898987065e0dfc38b8c8d0f661fbc431400185d617a41e580030002178c73d8f5b02ae1ca441e86c0841300540aa815f263a026c64583950bca10ec1e586b70412318c12c88b3265a261a12cc58f07960f441e7884d10aa1f943e985c30891057e2f2843b04b21adc0af8605130e1c5c2f3415f8b1e0f2c1e7911b186a4cf404d82f510aa1f4c22784490cde126c0af42f5916630f449a42598bca14bc12c911b186a05a499e932b09de026c61686190b1e1c5c266866f1f1e24c212cc43b079625bc30289870e2e3d7c92387211f1d055600a84bf02aa1482104c04522f9055600a853d0b1e1c5c0aa814102ce25941e583d10d7a31248b484d282ab00542f2871706fe14c429e84bf0876068c2c783cb000600041e88209109a214c42a88590fd61f4c3da876909a60fc40aa85e71eb61f9c9238f1105ea09641dd45e78bce194631583e88bcf0f2c7af43f18bd20f2c2f385e30e961d3442088270daa194401487e70d5e3d7c31583f1297a1b423f3c3cb1eb645047c047698a7a163c1e583d1079e1af42638c310fca170c224809b263a2592104c4bf087600042f385e326161c1c62486b7098e373c9238e7504121da4413865122823a0a2f2c5e50fce1fb44de8537133d1fb6710891c8fcf14f429889a30a7a388448845218a4238843ecc8cd1215148630285208bcb30d499e85e5130637e430cc98d0a6e25f22f2d33d013607dc1b08c352236163c3ec935b0c3217923ecc5b10e2e05a425f858f0a5e1fb43f387d91822223429b88808fcf03ec0fb8361267a446c3f39461016a0f9c40289230b7e065410148058a6e05e448847ed87960f441e78c6309de1f946c647e78796245c9029181008a3d7a0afd11b03ee4cf4438815f11f51f664d68917110a1f260fb933d02bf0d8c1b080b9015a057a3a7c53711611cee29b89108a4b377c06085a928c2056c4034521931a14c44c344cb82ce0b9498e820d032201fc0e9401b80364d840b2815b10e912b624885cc81ef0e5c959401b831e4d6c9b0801b06d20d8407290b3294a083200ac0f7002a12b4265948d1319132e36e88cd099512b622385210e760f441e683cf0b1e1c5c2568525124646d45f980d7080a1a042d8848d19c61f22292c3cd079e232c34085b1091a1f62256c7170b1e12b4644886b122e0b241b08996895b26cc491888d095a14944de45218e9e1c5c29089231816035c4aa8681069d15962d8920e8a431b743f38cab0d02125429088110f1e15923f3c7170592232c1d5868112020d3e16a834e8e9f111c39dc9c70b0332244944565879a0f3c2d8847c8abf1b742dd8c9d17e62402290c7170b9d07560c7855302ce075226ad30b059a435a0c9c4bb032605848fb41c38d12232a07bc44711ea03dc0e1871711ad070e00a88cd11d903de464801511da0f348da8bf30a2e148484b4015802a232407b844711ea16bc1e691b517e6060c2028c670be903de00a84470b1e23d200ac73b01ee00541ab81c30c0a20fc2d784d510f6221438b848d07960f3c2e391551026159443844d58b5e0d5c1e583cf0abe260c24d84d50b8e455440989350acb1f441cb93290891135648584d50da6035c340880a8abf16bc1e883cd0e2e218443488110fe6527418f8502899b0f2c1e7858128bd070e3028447100a05a40b381c302ca05041ab83cb07a20f3c2d784cd130e1c5c90783eb18c513362d783cb07a20f3426687e70fd21fcc409949d0da613543a785c7093621da26ac71709972fcc48541c3888e26e44c189ad10de25aa00ac0f70e76005461a81f7267a)) (q (ReplayFast.packedGroup 6 0x9b406d82b70d02035c5a046198c3232845a946198146192a119c51f0c32044a000c001046517ae00085ea8d5f000439346ad80021c7a341c0011041193662a8ac88bc700bc30c85e316824e2c05187630e8a192c58e45e38c3200bc1bf864d17360b5406d8b9b073e178a326c59d2716028c3b187610ebe1d143e9878b0f5a192c218848f193e11241ed866302f21954a848fe117061c140a589708c970b549f546198c322d0430c837f163a00bc26982d516760ce403b83b319e2328a30cc39d06fe00bc30c86e115ad186616a80db0bc72fcc3698339076634543d544d3873e2c72089c11305bf43a428f411382262a6428f82df093e16dc2288e472a521a248ab86eb079d0b7e0178a87154a29a41d2943318aa29e2089c2df0226147c30c84d3093e128403e802f0bc61f1c32587630e8a00bc59d8b0f01424cca325c59d189a321c5af462f89e61a8a269c51f0bc6186403e802f09a60e3c9fa8e470dde54a2269cb1d16762c3c26980db00ee4fda30cc51f0bc643a43178b41005e0e9430c94330c9518be0178ccb01461d743c88619005e2c7462a8e470da62c3c495862e8c3316e41d2847128664a04069817b0c32376a325c0a116e918be58e8b2907420cd417092b4826704cc4774619829605345de45e38bc6147a301c5950d7a1c2a250c7c7071e19f413784a100861a922f1c5e300fa2af22f1c02f15f22af4218848f0b720e94a198ac918aa029456b926d251e0e3457086bd25022bf2089c2df0a3e2bac01790e9171a044c98a8bcc8227036c66580a3091e1d8c3a285e3022517d685b8bee85bf147c16f8b330dc2147a2f4c59d1899179e1ce91508bcb0e8482f427581d609d22f1c077178d170e04d83db0891160616a839f04da31bc60b451f8a3e302c8da83ad0b7e3b0c661457185c2529a2b2cc8719962dd228fcb490a3e00bc5998a690b62125438b858f127217322afc2d31719148638b893b1949147e5a484870a3d0b0e96891210585147ea4692c3005e2af458e880f161d142e1698e2c89a72c3c1678b1c80cb4c8c11b80651f9513362ad930c85bf4a2c93085a303be16dc2288e47239a372404987cd2636161a127d3cb263a02440ca40f3a4ea314206ec6db068900be06e82df146200bc4ff80f30dc1037612780dd144d093e16f8a31005e0cc417089ef0b6e440412740dd81ba0fc40bc89fe87e30e4c32a86cb043a19ec14c929b2a121a94020845d22f5037650689ef005e0fc451380dd05be28c419882e106fa07741ce82cd04da1c8a1f8c9ef13fe0b7c518802f0b6e4cdc50d82cd073a0eb406b817901e6433c344865513b60ce46148a3f093e0f3e05786a485bf00bc2db83a71c8e0b7c1e789ee85bf0b7c1f88a1a85bf00bc72383a70b6e0a8416f838f276a08bc9fa83470dd24a045138f230d7a290a16fca0d13fe00bc2dc807d250211c451f8a43250a289a017ca47005e1c5c51882df2586283216fca47005e1c5c51882df13de0e2c0ee858f128a28fc4ff8c0b02f2286c33c83a104da133451382e10f3a1d74626940d13b6290c1a585591d3513366058a1b047e05e434183470d96276c19d822f1fca1c147f34487874e1016346882307861b6c1e5c36519dd0b7ea0889fe81bb43a450d402f85be28c406e83cb13de121c1e589ef05be28c401780dc8797134c06e42df93fe0374a0889ef080a0f2a06ec0dd0b62291a06ec9ff05be291c2dc80dd13de50442d18a31075a46d49028603099a2832269c9ff282228c48da92050c0628342dc85a3075a13368749315239a1c4c50d8a3f0d2a0b34337904a87a3168c14240dd85be291c1e88a3101ba121e506859d13fe03cc4ed90e914360e7c6548a27071605e410e83392205037616f8a47005f00044ff80f313b60eb41c5859d03ba16e4874871314361a041cf82cd04da200472687430f561eb433686670ef61e743af82b3056e1ab49ea8bef01ba00bc0a18232889f155460c43d1880a0b7c52389ff0797283442f807d147d0b7e1e58a3113fe16fc1d6858f05be0fc450d83d1141a0e5c2278a3f095e204c427945f0cc6331c902444f87e2286c1e88a0d21820b7a1f8cc0b13fd0f461e58a3106fe163c1e843cb93fe504416f43bd8b1e0f2a16fc9ff07e20b7c51883bd073e27bc1c5858f088f0b448a842df85be1016a1a89fe87e3302c50d42df941a27fc06b89ef070e163c3468a1b05be28c41e8c39f059a0ef48a842df874209b44f783870b1e27bc16f83bd0b990b7e0ee881110261e743af884f05be0b849ea881f144e050435b8347071a0c421e7c7251bfd0f361ba826f07561a3441190fb27361acc325813121dd0f2e985910f095d0ef62488a3886af03d4720404d844649cc02642f58b3a1d7442688e917ed0a062c684ae84b3523c781424fa502290a079c55b01ae177c0bc869701e60cbc19887030d96289a079c5bf075a4f34605885b01ae156c2ef80f300122fcc3219115261a168451f8e4513de4a0452191b50d2e28e41f583dd214a093c728947b227a1ba41a48d21144d093e2df83ad049e51ec82c4221841a52120afc64905e9055e25c804a82ab08849be40058eba20444268bef274e1732000c001236a05545f9400182ae0d5c000873b124500060af8001000a242c1be82590abe0e7c140415f8002055c2c881dd07a20f3c3da85b10ae1) (q (ReplayFast.packedGroup 6 0xa6e9d2812a8087010c14d41b38356344a0cfc19f1a2634f40d98d448e4b078c3b5429580ea4d8a059c29b0c520a5204cc02301660262064c2710e7501a6064806919121c5c4fb471b81b60ad2385c5910a7a1c6a22fd0fd0e151156170814b26d906fe0a7853f037e1722064c7250b764cdc64482c9119621dc07a88810192125443c40c98cfa0dac1b085bb0d2e2fac14d8e3d0192117c22e84551c6a210420584250fb238dc02e8d02910316ec99b8c8901ea1c9443b85c1092a274239ec42d08423642392c71700d119de259854b0e7907a6068872480d301a49e7867703d2220464489f6910307a4644887d81ea21dc720487b91f21f7c60d487981ea38e443bc0db16291c961379229243e1a7481c87248cef31a406888770cfa19dc34e8653009521de9e78c6901a2259c438c6a30d42194c098486f862a542241fc6cb0caa1c0a0f4c86f00d220fc64481e913bd09ce1398672862b0fa43158cb880cf12cc2918067235507a69e7837d07261b741648e1f03860da41b5839b0d0a012c10e86cb237a478c18a809b065e05040f4486f8b1e13a440e87b5180111fe2d88431091a11fa431c2d5120512762c8849c8dbf0e74654449d8abe13a2034c83f0b8212742c780691456287c4f384910b621734409875f281a4da451789d30a9a1d7ca068a2f2a1a050442783831a2e1c1c71186b70b4a13bc25391331e1501a624e80690dbe1fb624889f88dbf127403485d1107e1b7c3d687528dbf1744437875f26d216f40f0848d0922218c4ea8a350966063c2d287ed0dbd21be24889e88ba312445104069907e127443880690b1e21ba034c58f13ea16c42e688130ebe539c2e881410136163c2d885cd1026213c9cb945f0d6e198c03484b30a9647542779133053101a6710806890e3163c4f2886f8b6221b62af85cc893b1274435c54b096616ec36e8c990a23387c86e8522893b1254435883f0aa605ec2e085bb0dba0b2463e849d0e1a3a2c1b0836b094e1a5434b825d052e0a6c7c2924308aa117c7af851108163db2435c5bb0dba0b243868f7506c20dac34a8697245e1be23f3c5270a4606448f546df8a96519c2a586df0fcd21a692182988e73063c2de8738893b05ec7ba849d1d150c9e117832690cf2c84598850f14c1127624e825c90c727a451b94431441211e423886308163e7a431cf65084a3502423cf4f1eaa106469f484183c64a7a3ecc7d9016e008a034c06913da27640a58a24907f20fc64490c10b82129c4fc84911ee920fe2e090c1092a129c7ba465d8cba025c21c4251875a19d433d8250895f3f848a684ae907b123451e4827891a275a403c80718a520862ba922c901719840254807a5ae4caa402c36f1901200e10e913b23791f663ec802280d7022c0354467a696313c2339066843f087c14c450f829e143a3f6d36b0ced1f9e259819704260f9ca8e47d99226454a3ebc57701311f3625c86b48977006425d92708ea70de442340c583221d4a059c0b301891f165e58c49174d0216042916100ae08023dfc36b279a244a3cfc58b0b1a2cfa3becfc50b991de635e8b3e8ed30cc435e899c8ecf08bc19247538316008a3a7c91306e91d362d8848d04511d2e2b388988e7702cc04c857707f51ca61688a108dc7154c3709361031e4ebc371919900c615d4011809107f51c9e009800702f903f60b1868901f906fe8a181be8e4b46e4162472382c65452368c53f229d031606280228d63060c64d464d829e06ea316c6b1027a12f22afc81d05d30de443e424f85d2157c04a802f049e18b416d8b0e8c5b0b645b443cd84de0eac1e6424fa2da093a2afcc0b049d03ae1d4826f072e1b8401a887301d606549eb90ca806b06240ad8034849f025401782dd005e157c04a4233870607b2089d03922e5025611990e90466044c04a862d005e156ca94824f0da22d02316c02f075a06b4004920501b24c54613855b02f2177c1f5865509123cac2fa8f311e66028c2108bd8812b08cc0898f37157a00bc79b8ad70ab654a457c864d0b6e0eb490281ad184e035c0bc85df23a2002404a8afd0d2a46f457983eb05322b841ee862d0d7a409a368c48f05bd08ce368823316911c7e1f384ee84671b44119802f02222f048da818326e2326a37ec3e7013637b2368c233005e0e7436846e1872e521a36acb290d7a2d12368c71706fe24ec1dc44b7869612da119c113255608ca357c34b22dd17ae35785ea8d671a341d5826f273648a2325c6550d3908ce1198c0b166518662c785cd221e4c2a119c2e90465178e3af8c1c85d34aac0894233966608cc089802f17aa2e342d8849501b60ba45b48389101e09b457591871756035c34083a105c21e142b2c56f0f3d0ba65c680db092a16c45f980d70da61a041d090c115d60ba41978349175608bc95442e98b1e08bc15a877d0f061d7c3f7873127aa172408c81410a5e01b40ed424f81b62c72119c11325562f345998bd5005e2e3462a8b69049e08cc575424f8936028c06d85f4846707841cb8bf3075a16fc90291b519861b5c0c4824f012a0ba2089c2330a3e044c0178565262a2a922b2ca6921d21b845438a570607036c24782d505bf028c2fa429d83be0e5c0658cf306ea0c0c14e423385be08cc98a851e8467044c017851f0bc608cc2b2875d0ec61dec3a287d30c322e6c5ba839f05aa) (ReplayFast.packedGroup 6 0x6f455982e1012506f60c385390b1a16bc2e488150eb2204c3af88f711420e3c9fa832f037a01ec59145c3891a16342e189038a862cea47fc81108621f942558b308ecf24d443f45c38b621d9c2e4417589521b340ba85c291b70b2c0c38ebe91a71af4a2e4161872e02fc0b048d18eb22482452c19b1d65228e408887e905f0cd446d46b38b5e3c1a2f2c05b161d083e1cb80bf041d14ae344804a802f228c00b43f182f21b2c33d86552a12321410e83f100064a6a12ac2550d6512be2df83ad23410a0606c82b4802f005c14083f981f60c5e6058cba858f061c2f24281858e005c14080fb123a14e424d85af11fd0b1e00b80fb0502247407d858d0a72126c2d785c910261d7c6658ab503be0e5c1e680fb10f90a0607d80b3049e14e496182c707220fe4411916f062e1bbc14043f98b1a14e424d85af0b92205c3a2891f00ea14aa163c0fb01a6234a140c1871df1005e00b80b305020b1c41743f787f20fdc257482f8502005c2c680b3166616bc29c85cb1026213c4524281a52a005c0598281291a20bc163c8d10b1a16bc29c85cb10221e3c90280d9058d23464988b68914b4c2c583482f905e005c140948d0b5e14e424688fe905f0a04a4680b316650a0600b80b3105e0a0445248ab8dde3df2140d20501b216fc1e38681050122962c688ab0b5e14e42e588130ebe213c4528ac09157244c575482f802e02cc417858d0b5e14e42e58813109e23ec481482f917a163447d8abc8ecf204c3af891a862b1e3c163cc930fb1083e8da92051ac2013c0f9409387421d9a00bc017252a083c2df81e102f2035c32a86cb0cf6087446095090d4a4a6c04984dd0629083e059820e84ab0eac978826f07260b1c96880e304aa014441782aa841f066c59981bb830e3af200bc58d01664b0c455839711a216bc29c85cb102a1d6400b8a1f030e19344fb8a2f075a16fc10740179192163459080bf0b5e14e42e588150eb20e5c00b8b310b4e07ec0a0818703752346455802f1666232605f8397236a52646b088d09157163449c88c9126e16bc29c85cb10261d7c45582a78d1a0a9a49cc24f13ce09f450f4937919216342d785390b96204c3af88110fe61e4449b8933830e14e42d78bf30da6142449983f5174924ce9b4905f07422b3a464c58d119224ca49bc5af0a72172c49ac8130ebe22aa499caeb189a2eaa2e1c5a703f6170c27849198a720a8a0b0d3cb187607cc2b9816110ea2462498c5b1077924b616e881a92570dbc1b2831092534c2c5a9492786b20bf2491d37313111d9e19d87669243061c487491f8c322c0a48ec0b3049d246e55e8c4d1651246610087370249245e07492fb1e91244e42f8b6891f723ec40942f58f560bd490c46d18b621b42488cc4d174d243e03a833b0379231e55c8c4d1649193619a864c850316c4463828083770cd40dd490b8b6224262af828081674cfc05940bd85b202f2483c49b0c31039e07180e70045240e9858aae92030dec55748ffa2aa2c1a47dc75f11ef31346158b04800b0e2c2c6800491eb1fbc3c148ef874208bca4848ed8a7a08a2473c26d059619bc1d0822f05c2085c64a828881e74c2c33780a901e502ce46680b291ab1eec1b5929511a9238661580a919910bc61c4866f185602a43ae876327a21e743ba82f091af150c46b48dd8596519246bc5b1114123561c880bf0396524c3dc448186761202469c8cf1be123468c181f2919f0294a6948c98b621f7c14048c7902223163c787d8918729742a18b16918319ec66248bf894e1a8a45ec5b10501227624a889c8133244c04c422180160882239c1c708e506b61d681ac8fb312343ec44558706115207ec5f701f920161c98804917714c477940178a6a005a45cc069049d00de02b8036916f0eb46a541c186fa243a09ac1c1026906061c5818091630e7445c48498b3e2122433c5910b91111e1cf8b188167111c059849119122cda3b5c58f0ed513562c8837d054511de19c84d485c712342488bc280030b8c00042b3856611dc1584447891a02ce2238717016520262d885c88167322453082c906d60d841b488cb0dba163c59781c30d0a16c44358b310a7e172440987890fa2219c3e6804b165a0f7496d88090cde026c0598b0690cf1adc44c8b21070a053c19a90e2895f2fbc5fb80a7013e199433585ea888f219c644844714ca163c458444790ce32242c68447095e2972223c44710cd22c649c90b4888f0e7c2c6837f0b62111a02dc39f00b5219e64485b10b762cbc30c8b0711961a2434286dd10d61c44433836b279e04c4025821d218522ae55a8c4d164122a62c6858b154522966158c4d16ad016e166866f00b5228e2c684af8b6212ba44fca6d10be29323ebc39f059a48622dec753159913561be8c8c832705345d4417186fe1352066c5bd032605c405c80ad10ea0334100456d8d7a0cd4170814f0ad905c62de819302e21fd406688750fad05c61ca817103e522762468a2c8faf432c1b587d71aa922669e786cb00951dae1bf82a286e7009c3b58372912f0ccc72448919026178e42785e285374c8c14d4069a58601a2446c5bb0059222e0bd8e8a8bc74afc2f1429ba7b20a6a3a7d4710e9d22168998c23052d0996132824b200d2206342804a90f308e496a86410d39210697f91788fb316c4956476b8cc6301a39dc573235d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27345f980d705a21b4c3408337045e0ecc3d5877b0f2232ba10dc2f102664b2425280dd043619ec33a81310f0a05e40b1837f03ba1e9c52e86c5279e448c168839f066e29a425483b30b660c463da8e868437037435086a50d0a19540b1804b24aa0da41b0836b284a0a5c021821b0d8a448ca79857506221bdc96747a78cea19ec06e817902c604c452f918924aa0b841b49101284a299a3c2c179149104ce17890e902651b9e24c8a628a8b1e9c1ff41338266151418b8a648a8b1514358c31714b9151618b8a5b18aa273214fc43101b6123c2d9878481bb1a2406e413385e21294982829f17e6035c98191b5240a4ac436985170d02167c0c180d901c214bc0998a9514ea2a0c5528aa3073e0b342d985058956463409dc5050ff61e0a099c0d70d0a481465691b517e6145c1d685b7279a07840bc86ef0dce520c6b08cf702760fac06a8375026652e41cc429f94ca2974530930514b619bc14f8a4885e31514178943514d50bc62a282f1154e29ec33785991c0229640548c2b0ec61f4c218844d09162a82178c54514d60bc42388a9085e329ac53d8a8904da1514553941114b207741d082f08a8b15146058a6a8a8b2a6c5538a8914d61ac42a28a7a82c303340b0454599121514548811113ba231e2b083f08a8b10c46448aad0b6605e433d865517e61b4c06b8681236a1a940c1848915421edc1fa85450f2d1ac6166866f053e29646448bf30da631544ee8561236a1ac45484601873e0cc4170860102e921fe83a90a1084636c23d3cce70d051d6ea7190a520811bfe5288a9702a22a2a341c645235a0b12220d0591c1a1104832466d8cda02940518a4a8cdb272c05489ce8c9b035c64485a30dfd158e36e83448a3f11cc1e98199002e02cc336868301ae2fcc60586810da6158c3d385610b1e061c29c87170a3d158e0cc8bf30da6035c05980170cda0f4c32685630b4e1bfa28fc5af1712227428f8a2c8dff16fc1d686fe8c9b061c29c8bf50eb61932341c017033211cc34147958caa012a2b1c717179511cea4683d388e6066400b83d30e2e2b9a1e9c1990e2e0f4a240c33905a2504c24043d3802e11cc2c880b310fe2fcc2b186d318162e241e9877f0f2a120243fc4730332005c341482f8e2e0b8a3d3c717174d1a0e38b8b2e8cdb1c5c5e64667890215ae95388ee8a3f036c2b585c888e711cc1d384650166005c5a085390b1e061c55c8b25046b0cd443f8c4c8333005c2e080b3009e147c29c81990b1e1acc40a8759103a1ed47f08921145906ee0c3819b1d79013e0278017016606640dd82350ac30eb42df820f236a4f349028ec31ac226d415d80d6846b2d042d785390cce2cba0ddc1bb0b1e066400b86b3103a1ed411a86b3103a1ed4408877b002e02cc7f083d381ae302c4178681171223bc5b242359fc22cba0ddc199002e02cc5e688d107a5066694a804f8166013c12785390b5e005c0cc81bb046a199c5d34235849e14e42d78187066a08d41bc839d0ea60a8c3d585610fe64dc42824235849e14e42c78a2d0d6620543ac94ef178506660cc94110166013c12780170b1e14e4359826313f506664638317009f02cc0dd85bf009e23248da89250306005c0599411033216bc29c82350ccf0ce41ce876a846b2e9c2c78b6517120b841d086b3070a09b440e8c7b0f4d06664d88bb9179a2dd45cd858f066a0e8462f89ab19220b3433686670d7208d43418c9a809f163c0dd80170166013c29c86b3102620743af87b503323f8446b41998b7e2494338823f236a50d47be8d61044606643778230809f02cc00b81bb15f22ee40a59205236a3a2c6b0804e837702cc0cd801703762d02463c0170166163c5a086b310261d7c46348f7867e0b6ca7d48e191c22b7c0a78af691c3052c0a68bb68eab1d5448748a391461d7246bc91115cd23462a18bd8918b0cfc1bc83b282eb0dec1cf8914802f005c38b81748ad715ac40848a38fe6437a43fc14b137505d60ba831702ea11cc05980d70d0a1a0460585bf075a07842c691b51d86358421c887f041e48149e68d3704f2036443a85a7136a04ec67c837506ee23442d788c5114523465c68b6917562f441d0826d0ad921fe0ba80b317e611cc8da81830da6163441788d10b5e14e443f881110261fcc3af850907ea2d8c6158ae491a32bac4a28b68905f302c1f882e3105e16bc29c85c91022204c3c887f30ebe24ca417caeb1756235c5e34767871619bc13688e08b870e3c9fa447381662fcc06b9205236a023441a86ed08e60fca131c8d1102906f60c3824e82eb02cc0de82630b8652340c385390b5e1634218848d0b92204440987f30fa20a4c2d783950b1a315c28181751661170ea468b3284c702cc0de948d1666061c29c85af0b1a098c41186d305c6172440887f30a120a4e1fa8b2c84c752340c385390b5e16345908b15091a0b842e488110f22024a0dec0b3037a4a540cd8b33030e14e4759829310461bbc3758ea91d56098c75a4293837a4a54059819b002e2ccc0c38c410a7216bc2c6848d0b923ac440888ff0f1e1b3475c8b15165a1c141fa8eb71d5e11fc34a8845052506f605981bd166614e42d7858d0ecd06f605985c30a7216bc2c681bd2586208c369887f102223ec3f9928d156d06f62468539030e06f4558882f162506f62c685390b5e17240c388110f22) (ReplayFast.packedGroup 6 0x29f41e983cf17e50ad618b813d009e2dfc2b08a7e84c7098c404416da36a06242df83ad279a48140f0941122ae0d2c1e3816d0cba16ac9e0413d8c260ad409e804f016246d4902818301b2388406b92ab17e61a045d58ba70da616bc3ec8ba50fba14dc1fa88c88c270ad4309920501b216fc09e948d078e4b0c340862907a6293c5378a8f0cde02a43ec918518a118a62df8bf3011a0f3e25183c70d12455c37683ce8c27013c09e8613123e0ad2309ca8b002e2e9a1f8c4a307e10ad609e8317056a18a2290c38f28d10ad609e804f0c2650d406d88b901ae1a04169822f056a1e0c3ea8f71174904de0f086e1072e00d49af87bf03e60dd429081368c27184c18b813d0c53013c9558a1e8c270c5c09e804f0c260c5c25b8317027a013c5ab83d718aa2e9a309d2ab16ae203c56d45e1846248549de413d827a0ac61a48179047e195441f91b503924ef209ec04f027a0c5a0cec3a1056104f609e8c89118d04f694a91b50306481406c83ad0b7e4f342b08a71191205e406b8a990d9635840ce868117e6000c09e86d311de1dfc3c1872d0faa2fd43ec8a97152a16941f384f08ac332242b0891f07a515de1ac80928a2f12342188feb23cd136624885370b8d060629885371789057624a80db1e362022027c517009e46d490280e1032a020411f81790caa0fca027c181009e29f40ae851e87e303046ef8003007604ba0c0c23f0e2e06021dcc39905dd06061178f26816346d490280e1032a02040c483ad0b7e4f3405885e082d703dc61d86e102b615dc3fa4155818619f4a7080ec809f013c28b815d00de05ac0aa856107a629320aac1e707a62a0c38b885f02aa29b20b5c16b016501be1d685bf00dd057648f8516809f145c38b804f02ab05841f8404f8b7e0eb4027806fa40a46d49e680e102ba06540bc834902a9013e48f804f016616c41cf856105a201bc52a8a4b066e05c2037c37f07721eb44b68141009e163c8a791510a5e122426c806f03022a8a26cc17917e602cc0af86cb0b7e07848da94ff1ac2195430984d9112a18a43524613907e0cbc1db87b30fde488c2e68613091a2a7248fc4a302f2195433c86a483a709c48a9416b8aa605aa0d4d0d5263a02e405681a882d7247c0b5891f031e02040e9495d8b1e24648a7837b13c124b697f918090071fbc2e443d7a36a06249028e210b7e07842d483d71e8e025c2c384bd0a4317c40bc4517862e145c2908a1110062d2c45c8495073a24b2401c517062e148450882db1912093c24a83d88a431c5c2908c890412093c50c8bf3117614c425586d3142a1ca640883f5293d14861a48c8902f2093c41f85af0a5e0b741ce836c8a2f0e7c29088b900d216bc401895d0b1e1c5c1bf823f17e61b4c0af872922a208bc28b84751fe5257606b86810e2e0d3a401c3170a4216fc1a481790d964d7c40145d185aa125440d4521873e14841bf895d140a163c38b82cd0b6217448a8495d8e2e257247ac8f50b91257618b8349073e0ebc0bc8c89049e20fc2d7852f169a0db24acd18729be4c724a3c93b10c524662c88ddc9013125440448578b5e0e741bf87170b1e0ce448c484d8946030c33e8de101d90bbe0f083ad01ae2fcc902894723690356096812509460352147c59d070202a4147930b109a215c3ce90bb05dd11be17083a128b611ba3e0c0af0f81255e34686a285eb167417a8d35263e51f24aac2e1074240fa48bc3a507860d9448b428f8cde02a4147930a92a3128ca294915922a3e8c327921524be4ef2236d19508d9253e7859317199d0a063cb8781050248123e0c469227e0f9c3e0493f8e7a24fa09fc363027d25360058007034109e613c839906e9251e15d94748e7b251c39e887e928f106c21384291b29250e7bc8d4903623a124a0cdb1298a10546cf493faa2236ba49cc04907d924de10b8b10926b2c4410b8b2a901700245fe469b8d361bcc37686530caa1c3c386836906d615ec2be86b5101513b6389870f0af615cc37484ec8cff18949a1867e926735848c944d186020f742a0878d0fc2134248fd36105ca21d20d4c1950aea15cc101820106d2039443a81a9027d247695387b684770cf411d46838d0644a2071c0e326cd246e57d848b15e9245680b92631f4511b6616931708d91b6629a86d88e731ce49b0491384de35923fac0bf10ea1fd40c68098922305940fa490da2160ca247fc33728fd23ee03f802282bb05740b5802291af2dac0548aec91a3036c52e48c98e5a14223fdc4310dce213215bc66f0ff64c2a09dc4ab02760ada3fdcc8f10a91fde8b287ab0ef61e4445b46e78b664ce2336c65501a10b0e34682c31045086e2d9843109162432099c1332586086a178c25d27a9086e099821b05e111462dc9280843743a43fb845114ea2a0c10d89d688a31fdca4680d30cda11443ff83171bce1b9c4e647f7a5621e1604686ef1c8d086ea4680d3059e52349c88a5482670bc487482f10266086c54a8a830f0a275c06d8a6506fe2a0c3d3cbf30da6145e68a85168f0b1294358817914c91ac632a867b0d49145e3d584a9873e0b449c0421b85e204cc10d84a9062e2982115c6bd045512a69648a5103ba1664530930317e64ac48da859f0da614bc0c18517152e10c454c85b309561fda10dc2f104361ac41bf831709520b542db80f501b600b471644a9873e)) (q (ReplayFast.packedGroup 6 0x16441cf82d507a91f5e484935515aa24ec3eb49098b5e28641cf82cd12ba14dc51b48f99912302c027828f12ca093a45dcc0b009d0bd617082f4851f22ec47c8909075e481407091b5032a020471088df051d242646f804f11f20e0c0ee88bb1c4224245bc8b9f17a20b841d082f586620bd2484c8f91176481407091b5032a020446f8e2112120a3e058828e9213237c02780b1125616bc4b3890916e5259e1cf85af0b220b347db950509222f5a495cb5112ce2e6247cc8bb158e25ac46f8ad5009e23a40588af69177481407091b5032a020446f804f1c42170447c940d0ebe1eb440988bb0ea602c445e892a91f3162c90280e1236a06540408e2111be16c405888f915920ef457c496ba5562ba24b3c39d066230924b2cfc5117525862d7891914590a3e4af85c102da013c0ee8b67171609b41d0828e92bf17040b68bca925705b45e648f98b6246d40c1920501b223e448c85c102da2b9a47cd1b50306481406c88f9123314c424684310b8e20443c787f309064e245fa48f9809e2b4c23c8ac491d30cc40b848c9a55628ba330c495045111e6166946c85db26243304213887246c20cec58f05d60bb405a804f033a14dc2988b390412192a0cec87d05d60bb409e88c904da192c05a85af009e172c4088813103a1dec3af884f0f6a1f5c1c4870926162cbc8c38209156a2cc40ee88e90dce084c11784790339232617582ed009e192c46482eb05da013c94a8b0706fe04f41cf80b50b5e14c4a51914e91930824586487da556192a1efc0db0a510db61fb847e85db192c176864b06da0f7c99b468f96ce14c45b4436d98160db45578c0b161a4cfc4118b0f0da62c2408e952b09561ca21b6c36d18161a3c4ef83ab0d1a16c41de887d15711a3e347858f1816192c1a485b10b96204c3af884f29fa23240a086b711f1240634686a091f324ac47ac3ab05851a3e60588f506da302c42f88f913fa2cfc25183ab0d1a1a3a47cc5310a7a4cfc59d48cf85b60e7490c436d919e0db4605935511eb2aec29e8ab6919f302c08e836d9816233c55787c7156a0b6c1ce836c919f1f1c46785b126ad234699f824e919f302c583864b06920cdc7a648c9903e543c55748c7919e35b458548c3857a1a72433c1c92369209e7ed8d7f04a6411a325c64b05d645b4149464b8c96147c43382eb05261f1c413889891531c5c54c48998e2e2982433c64b0a3e209c17582931132219c29793370af6305445448678c96147c2c7882710cd22a65328a5b10be292244cc64b0a3e209c45485b110ce22642988aa3077a29da44cc0b30b622a941de8a7890cf16c42e58813109e219a3eac7d514d12246533853114d1192e175864b05251a3e86784ca8c970eac3468823219e1b6c057868f0c961c8a43ed0cf0946132a433ca652616296a329c65315490e1e5328a491856296a15dc3871992541a155c2bb05550f3e1e7886690f70bac3e3829290c316442c68a548eb7538c3ad90a518da40ea413c2eb18160a4a402c413212520066e08d2f09fe3682158c53905610c4e378831284cb336c132946b20911fd630f91128367069c0d94129807a04a23efc495104d194e3298a568eff23444e64293a52a1dfc38b8292856314c429b8a9e85270a4c027877f016a16bc3c182b10fab14dc53142b1873e0ac23bfc293009e2982281c53715250a4e05a8783009e1dfc38b851f0efe13d40cd818705262cc464586cd156a3ae43828eb7165a19f4583880f092227dc2518eb08527061c2c785390b5e0a4c2e4849116590a4e25585390b5e20443f982930a051dfe27a81ba8e2b0b2ca4b465390be29e22f2d3b51fbd178e167918c89ab020447d40b5a52a02d2265c6a10d4610f632980ae816b1e0c02780b5087a093c59984d50bc60d242f28abd0e2e016c2658b0e8bcb304c2f245e3802e29a226ac04f016a10f45a044cb8726178c3d68dd2887b02d42b080b286170e4c1bf8813103a325c2f1415589aa0cbc3bf40b58f06013c05a81550e2e2cca0aac2c911960b94340852f0b1e055438b82138b622cb4583849111ea23ba0aac36b06c24a8c45c40b58f06013c05a8b3305a20e7c2c7837f0b6245442488b3a816b21ac05a411d961a14f458440b5809e1e0c185811d016a084c1cf84a30b1e0554a5185b10fa9084e109830b8a5e0b969e786dd0386232c34288990096195437c40b5887e02d2063c4a302a902d695e85a9072a04742c78069295a20043d987ef06160b941a4855302ce07ec05a80c7018a075c02e86dd275d0c2e21e84e929a9047659885b104e6047455a887b0ac2298208ec4cb14c223e4408877b1196047434088ef160d09ce43e89f684270e7c03494ad06d904762dd83951c96030425181df04e619f495180ed244e2304402821306d60c2c08e89b70d121c523ead14f123224023dfc19915310db62d8836c8f07013c589813d827a4aac027813d056a2c541bf82090ac22c6c58e88bb103a1ed419b8c8c8eff0e4c44888608ac30d240e185611196184e34288988ac3154c5a744cb8aa6132a09ec04f16264a54027813d056b1c5c58a413d809e04f452e42b1866e1daa09ec04f027a2c5455888c3073a0ce42d884d4827b2c5442b8fe1163a1ecc3f792010b6223e458d404f809e04f415a82b125562dfa1e7c7df26b10ad609e85bf062e0ad4238948d011a) (ReplayFast.packedGroup 6 0x1e0c5c242938346192a0e9c2eb052502d617580b4816f02dc0e9413d85d604f20ccc1a30331005e21d801687a7068c1e9449b870a15b20dfc58b037d111e0f184ba877b126c9a98cca86f730b493292731b850bfe3c1822f0596179215bcab3111e2ac2110c74b045102069558080823b1af4337821708bd03ce197808c81cf1b9c4084081823a039c0408b0681cf24c40ce811d01ce2e9c07982b7179a25945e58169238a465411042b786f62e9c5e587c50d7a214c3c581278702085c093411d81e6020415b80e716160bfc5878081033a2c140738b0b01e62c241bd811d092e2c347e285ce85ff02040ce8b050b1a259458681690c3a26aa143c927050d0ade49880e701e6067404082b705fe0dee0b48c53238a011440342ff964a2cfc25688530f161af41bd82d7042e0cf417f83530e8d0ade079854d02d2039c04083bd168207dc8e2836106ca026c15b82c316390ef62d783bd01e6153407380810b1e05a40ce8b250c322c6422382cd0e86187635b8dc3185a3e3a30cc3ab01e615340fb85c786ca0b0a2a6c0e701021e7c0ce854d0b8e2ca436a89aa8b8f12342d786188a9b2d045928965167d12b698588b30ef22c921eac79f0922452ca7485c681cf02041ea8b07095a0ed41ea80e7010227da26cc5af1456163c26c44ad87aa03cc040819d1026213c2568b21070231242c78707266a2cc2256c0e7049e03cc409884f07aa02040ce8b21070225942c787090e0e2cc435b81690ab213bc5968c2d0a6e085c7e443d587aa0ed42a643d5895a0f522a6c0e7095a02044f844ad81ce12b42c7854c8bcf162c2d8877c8a9b0b6c1bd85b1092a179a256c081033a16c44fa858f0fda21b217ac49111d9049e199944a81cf02040738b0701ce02040ce895104422c82073c0f3182202040ce858f01ce2c143b48b0c81cf03cc4cb83651bbe056ca3080c1033a128c093895101b2039c1108783045e46da110c2171e29049e8a988fb024d03ce040822105ea12b407944eb8d1a208c1f086db04ee33ba256c221010216c417a8591033a2c8458384ad0706128c59684910b9a204c3af884f2a0e1c2468b809b0cc6333a1afc783281a2e2a17ac081156a088611082f50b2202041af89f1116a15341afc22105ea1644040835f0f5a1ecc3af87ef269a16c43f685cc86bf0204110819d0ea6233c4fa422185ea0d7c0408221161622f41eac81d0f6a1532110c081044216442d887530f5a1ecc3af87ef18560f642e6435f85ea13141af808116060e7c0ce8b0506fa16442d89443161a0f544358331161e14dc151435f89d6164404085b106be0f52275c783059a0e7c1be8591010206742d884eb22a11536040819d0ea62c12275c49116451316251868d10461b5c265437783ba0dda256cb0726aa27da079cb0701e62cba1f0c68d0ab24cdc2bd85730e4619549b9869c87b3124459b43d583ba2c241bbc39d04e90d7e2af84ac85eb02040ce8ab30b622adc248858f10d90a3e346895712021874391427586fa0bd2110c19d160a217c592418d842e253a0b8cab5281a2cc2040c171010215641a5818c81030eb42df808102e2302c4568081033a0e64605920528b208845f9413fa67a04fc8e84221875a07848bf80d6831b3a6c0bc416d8ab205a42d3884b09d61b249d64081a36a48140708195010205c40c687c9033a1704058816d077106362a684b30e7105c6110828f1c4206341eb835f1816093c2d7941104ea0f541bb8385066205c450582d50fed0f563478a1884eb28f424a827486ef28bc1f0887284eb28f45b98bcb05b60f62110c18d06be0a3c1eb819d04e906361af828f07ae46d40c483ad0b7e4f349028e21031a21d4106804f02ca1ee41108bd107aa2de2110c28f075a16fc9e691b50312481443a822106ee059410687b9031a013c1af8661098a14dc3a68bc4898b1314147835f031a013c8da8189240a21d40b283ad0b7e4f3410687b904420ddc330874d10e726bc5b3474d86620b443fb44c5851e0f5c1af818d009e46d40c4920510ea0eb42df93cd04420ddc330808101c238845b984c512bd198614783ad0b7e4f348da8189240a21d4110837702ca08343dc818d009e0f5c2c7835f16a22e645c5866f06620e7416b92e086bf302c710835f049e19843a647d786fe22ba330c5310b5e1984027474d851e38841af824f282246d460583d70306481406c85310b5e013c2c589610e9a2464790946c8e9b280c4d78a1686bf0a3c71083d71816013ca0887d706be0eb42df93cd236a0624902887504420ddc0b280810b62312435e885310b21e2c3da887303b614bc3a6822909222f62439c32f10e64c445b4487385a24592262c331059a1fda1afc58b17362e345a9833106be24a4218848d0cde1d3426292dc8faf0a3c8da8189240a21d404083ad0b7e4f341068c0b009e14c42d78229091204ba1ebc525027e0f5a347cb51120e2e621f0d3070d1d09d65128b5d260e2eda09fd461027e062413a8194827f0ea4439820302b600d42bd813e87ab2e7c4748be2831b24947a480e90ae615f40c68189041a0f844888022851f0a3c1ea85af0cbf322412743d5851e23e4605804f07aa23243eb8b67158e0d2c2c88f4d0cbe009640980248faf0a3c47c83d511924d5447c896b07ab3224605804f06f223e4147824f0b5e1f5c5058ac716a2))) (q (q (ReplayFast.packedGroup 6 0x8d444c42a7909a0bba0a3c0c10436016c13c81d3009e0e142c881dd07a62a5453f82e10742051c5494279981609e211ac1870469013e02782b6845712ac115405b94a22ad402d83d282bf057c5f9421b8e2e086c0b780c1043613141538b15165a2c1c1368ab503ba0e2c2c785af0a6e12441fa85c910221fcc2d783a10f3a0b8415b8209166212ac62b83210a01086e10d83ab181613ac17b42ad84ee0b0a10dc71705f203041538209056e0e142c7821b165d051e24685af028d086e58a83a105c212340608ab503ba16bc59681478a6e051c1fa878f0f3a086c156847e85f3030415382f78e2e03042c785af156a2cbc59881dd0a6212ac28b42b78e2e2c82153c04f00a2063617583b8823b0e0408e40e58d7a19bc22f40c18e2e039425180c1031a265c1b1836106ca08b43398197228a1f020c6c4f50b8206342ae948d0a3203941f8819b1132061c759418d81ca0fc425185a9018252348c38c3b0e2e0632116c6db27e506365908b2d160e12440c640e5854e523411682a7291a13d407280d7236a2fcc902868103061b4c06c8717056d0a9e38b948d054e035c8da8bf30f92481434081830da6036415bc2e30b5e0adc3fc872f0fb212141fa8bc2856f06042d7850917ea0fd45e242a78b1e523459785af165a14dc24b85c91022204c3c787d10fd2086c34082a7166207dc0b683610af61c4a153c4ab07ba183c96d429380fe1954395427d842e181a13cc4c5045b12ec44c416d82da4cf2114c33f073e1daa06ac0d5028a08a41498005045a13144268b2104eb2c141d382fe845b215c06a4229828a237c027414581aa14e400285af09ea04f4175858f070a0514a4683f10b96204c42787090e0e198c6b4884d185a0d340cd81871d8e0bdc76e4145870a163c17580d50a72001425185af04fa172c409884f0e12198c0a286a10d1a21342c582b7155d05160028629070a163c06a85390b5e172c409884f0e0e1adc384866305d6001427a813d0b8205e432a858b069a18c438183e70ab90356002813d01aa13140f940d5800a131406a813d000a4424325884d0c520e1427a813d1492297452d81dd04da0e84170879d10221f5460640d581aa0014262813d03e5035609e80d514c2001409e864b109a131406a83790b1e16bc27a813d14ba296c1cf82cd0faa453a074cec328e609e206ac00507e2001409e805b8c96128c18a83b8800b0014a46813d0c96066402d8a5f14920e0c532858d113602cc5348005117a204c3af884f070e543411981450e121c1c98784450d7203f41fb83ff243a41c202dc00501aa00141d287bb000a04f40cc81f30c9602cc96191b5011a2fcc6b089330dd2088c7c74005800a04f40cc8a650c96297c4858a60800b237c09e819903e6001409e80b301ca08a2002c13d03320014530805b14ba04f40cc8a4914ca45b442f8a5a80b704f40cc8a4914ca192c52f839f044222f2002c13d0c960664002805b149e2a3c153885f14dd016e0748199027a0a9c346832d05f20c2c0c1822d1921001609e851f016606640f980050ca616bc185836d073e016c2af81dd0b9a123413a8a7486db227c541430b952a29c442f8a5080b7295402d8a4a800b04f490291b501b2060c002830b09120c563588178861706642d883850a3e1734185881110261e3c3af884f03d6051429e88a70cc2207c35c836d152900160cc85b11506293418a8004845304f40598199041e08a453c8a87153211e45544229827a02cc107920501b2066406b868107aa08a45518a9508f229d2114c13d016606642d885c1091a08a428c853111d229da114c22922aa29da06ac13d286a02cc7008f4901d2358476191a501a90f560cc8a8314da1f64893930a81cb169c8da92050b7e0eb476180e51a6e20cc92280d68617066452a819914a20e7c06b868117e61f6419882e10da6243217ac0e51f96016409641f383a6013c52f413da556039e073916d0101039e040816f010201440f982f50412158405a813d0b6216440ee830b165e2cb4598843101ce0f52185c591073e0c2c1ec42f5810201442f38b21165a0bd4598886b0ab22ccc29b83f5212e46a48d683ff0c7e09922f3c08100a207cc2c883d9103a1ed445843d987b242d229ec39f04410f6624683d884430e0c409943d103905561cf8154843f1b742a987e7119507ce040821f02b202fc09784892236304c0b581f31672179c59141f383e6020410f911b182605ac46a8b2105ea2cc20f9c081043e0e5c4cb911b017e07cc3908c1302d63d7c1108b2516460f7459342218102087c0b5911b18761624110876916710886040821f017e0e5c0f98159025e12240a082210102087c0ac80bf024a036461d858902d6446c1cb81f30282244c60989970d1e2cfc19892d90daa1f8c3da853c8dab11fc3ec83f50d02232c36a453d86f20b4497c421f810201449558ab5010201448b68ab105a23cf2028c179240a46d407280e10cf606240ca8051043d05be33e80ed0b16031c06184a3244e44fc6b8816f0ab253fa110c53d04411a3e58d8c490d7a214c3c5897085eb16c417a413f8a4a04fa330c0b30f7d187698283168c333cdc326420f82d6083a2f2c4951079165e2cb93de8b9f14bc39e458b909a2542239c1a308e515b62ca88d28a9b1f7c099451f87a6218225dc1a30a3d03f62f680fc895b) (ReplayFast.packedGroup 6 0x45bc36b86ed0d3a0ab405784890976163c0df88910b9106fe40987d1097629946508a5a8197013c08e88cd049e181406581bf0a7214c454241bf8b1e0474466804f049e202440987e914ba15b458d40cb8196047446685b1009e093c1c88605052616a40df8539112106fe24a858f0b92204c40b88150fd21d143ac829d095606fc1678969013607ec0a086bd099d06fe0df8a5a853b24845334293897615343bf8a6508f6296a065c04f023a03d4466824f074e18149da80cb02bb12ec0ae8a5c8197170406582b1011615746ec415d81ea12ec3bf850a823b0474027831702b908d6127858f046a0a2629c8262846b0e142f88a7f01b60e8424a82e1046a2a5433c828114e20a7413582d304f90a0606d826d059e09f62b29454846b163c2d789a90e5e205c281880882bb013c38b89f7009e04740ae933f049e066c1758899030e0cd410fc34d1d55057638b85b1023a163c24a804f11320ad425d8b2d0a8601dc450815d156a4304a4d41f18dba3f6208ec04f023a01a499f86dd0aa622340ab82eb03e1055e4658685038616ec32a8157043d07c637c927322c5047608e82350e2e07c42c78385009e093c06b868117e61b4c0bc8679181616bc027827904fa14dc5c38a2b045e07e4169828084fb05e42f685f10b92122415b42798bde17b440888130f221d7c0fc8acf06be07b4a8681970df907c6027824f05d607c48b68823266e15cc13c4235823a013c12782eb0b520f5c38b823522da208c99b82798afa11b49508b2d04fa2c1a11ac11d07ae1c5c0f8c04f049e07c429b8b2c83e3013c15a89f705a6163c0ae80791659047608e804f049e16bc0f88c0b17e6035c3698681046a14dc38b8b871456099e0fc822f05a61e5c3c0871a846b163c1c2804f0e2e22742e4881110261e443af94cf03f30ccc2b841f183e207e48b68717156a2cbc4a28b0683f3171402794b10e2e2ad459789f7014621dc2fa41f18b1e16bc0f8916d009e1c5c55a89f7160e22741e741f18b5e013ca5882b5066620bc1d0822f03f20b842e48811103a1e3c3c887b5064a05b427f8b2f13ee21dc23f416d86f20cf4133411d83be013c12782eb023a05b460581790b7e0eb411f82030be219542578cc3280e00241ba83970446458a0b6c5370e2e2cb208ec04f049e05b4605916d266e15ec0f8804f066652a42d7858f0b92204c40e87890f6a0474106855910962c1c35b8126823b163c170820d165e2c1c08e8b30841b0de49cc416d809e05b40f8c717113905b6027816d009e1704a5881f083f316bc2b8858f10061e620f8c4a71e5d05b60ef82eb02f216fc5f983ad040617c432a84af198647449028189280e002404b933d0ede0dd42c3839703e22d341118f031cee05b4a1641f5a32a49940fa416f8d220bb4391416da42e241481e8d7904be3e9a02dc65d0b0d013e0b6804f02de44241d388cd00b6128c31484c50b1e11944269453276a2ca40b88ad703232a1c4a58b5282e3400c587416f82da013ca4683d3009e23342e0805b14d223341d38465291a302c11f82f905dd05b6955804e81cb5014a8640b187020392027c05b009e4cfc26280b1097622a2058c04f07560ab4244933f098a4cdc2b9857b22da1c5c02d858f179a2da45e3866f18b62bac0b690d517a205bc1ee84b10c05013e02d80b5009e02c402d80b502e202cc64482c9109a0e6c43587170317163c5308b15160e2cc4136853f093505c6058805b11521c5c00bc017016a2f34426817107320a9c599417187e22cca058c05b016a02c4027416f8e2e2eaa058c717031602c402d8b3305920e6c435819102de0e1458a8b07156a1d940b8419180b602c40c58b3310d616c45988ab5165e12343858b2c83171c5c058805b0316265c1b082c91665062e02d80b50322154c2dd86dd0386232c164818b10421a141b093af0a4e30ec22381f9108a12e4a47820d0526012a0c8c0b100b62cca0c5c2c906c216ec0c58191041a07e42ba821e8163016c64480510162035c902868101b21c5c5c68b690b620b8c1658b8d179a2da413683a12179086e165821704da0e84170833305121c143d040c1871e128c061867d16b64bac3528617077d016e02d92ab10f60304961805a8183086c2c8805b074e4aac06085af046a245c26282ad07a6122417b85c90a6e2a745398d0118b508d610d859100b603f495580c10b5e08e411a848909460f4c17c82f704f10be606b92050d2e04841f942358436170427a805b01fa4aac06082ef03360be42c582ff047214e42c88235030e1e0c38a8b0485ff03f411c82fe856f02bc15b42ff94b629747e381f3042e296a17cc3d305f109e62e48537151a0e2c13c42f994b6251453242f790261d7c1c342ef81fa0e9c95585bf17e6035c0bc8629240a46d48ab808d0cba24cc37482b7120a34dc31394488437016c95580c105ee086ca1a884d05dd0bde9558917098a0bbe1e98a488437016c06080fd255613d411c821b0c52162c0cd8a49155e2acc55882ef11b50ab6156828e85df085c557421b87a6086c5278381149509e613c8a9c856f1a84352828d8d0a1e5213cca731a022a0405482e1074209b4165828c84370f4c52a8a4f1496239c52641938dfe064c0a3c14b029e2ba202dc7170436016c29b85391525016e060821b00b609e40e9804f0b22051c4268399054e)) (q (ReplayFast.packedGroup 6 0x602035c01f004a068c027831704e5019e00f85af0a7208a4558402580ce0034175804f003e00946448317000a05144268a9914ae0ddc53c402580ce0034027801f01ce035c0bc8c0b17e61a041c2802500d6127400f8081117225942c785af073a0cdc110947d05460edc0e08c5f0b9a1bd4221852f0f5a1adc3af950d028228d438f8a3680d7007c04088b912ca1b4c175806b0166156474d832f127617ec2de40b3803e0d3c56a406b864e278a012c179003e0204605823f17e61b4c006804f070a19ec32a80d70d02039c45c85af075a16fc2c7806b12ca02cc1de80b50ab23a6c364832f28f600943af884f2a1a1c1c17980cb04ad02d600f8bcb04f20ed2059c01f009e039c04088b902f2302c33d823f0322284c2ac86c9045e28ac8048537200101ae4f38267159d019e175801f00ce01ac09e8005098a213463d81710c022972035c067016601ac99f916d0b1e093c05a89cc8167007c04088b922da16c407a8e410b1e259404185591efa157c29b85cd0fda036c58b4083824e27f2034c4952099019e027801f00ce04f45304067809e003400f827322da02045388a5126aa274a006c01f00d2001403383f1028a1314041833f016600342d884d312061daa059c01f0106143c0338069000a0bac42684c507e22c3458d8601059a32f2041c01f00d200140a283f1027a020c0068a688107019c00f8069027a00141f884c505d621342c78a6702e2297435e82cd297d01a6075806900ce007c2c78083016621ac12780b5067e14e43598f4d1efa207437787b5104652b41dd40b58b62007c04081710faa298c16d87d707ea29742a28f6c8167007c041808100d2019c4e6886b10ae093a041c58f00ce007c45c85af010612544364083803e4304033890b13f501a6175801f010616ec36e8069016602042d488cb05920d8410c90b30e4e460c0be813923d614b2041c24f00ce007c04180810b1e25944fe8a67161a23dc274408380ce093c860916d0b5e0de400f858f12ca17942e6881d0f6a27f44318b1a80cf007c05a8005026e0034644818a801b1b742dd81df096644e42a58523086a10dc033800d01061914a638e4a831704dc00f80b5000a04f4175804f267e0b2442681818736062a09bc0b5002f007c002813d009e05142628017153103ae0758316816b060464481810b7e4cdc0c080eb009e093c1d6801f01ae05e45f986810da608d44e98a13016a1362075c3ad0b7e0bac00f808101d604da0c0c1df030206fc2dd86dd016612cc89c854b00ce10dc041883308c2445a0dfc04f003e093c0df8181003e02044a9916d009e007c44e85c101ea27dc43b84a71ccd0606027818100d20b241cd933f003e02040c54181809e007c1278181037f06ec53041818302007c86080808323007c4b28a2e8303007c02780b3049e25945984171803e020452d40b3803e02cc0348080816b204417083350742061c39a406b803e1dfc1ab404fa91a007c035804f0c520012027c06b009e0c5a035c04f119a21f41d3801f016a001406a84a3098a21342c79453276a01ac0b88ad7111e2b220b8c171032102d602788cd003e093c24380f50336390475e81870efd01ae00f8005018209d2027c01f2586020200fc71705120a7400f804f267e093c41186d30b1e27dc0358b210c9608245988b2d030212ac39481be803f0a74144804f13ee125414e828900d62c8405a81d304122cc429885af0b1e013c0e881fb165e1724408878f13ee21dc00f8b2c83f70a74144806b1642074c0b38395016a082459885310f06163c02789f7218216a4a4d823303f5074614e828900d62c8405a81d304122cc429883490b5e1e0c2c7804f13ee2ad42e488130ebe4f540a081d1045e03d443b8e2e85130a24149932d1c02074a144c29d00d6013c15382ad14be163c4668289049d0ab614e806b009e27d2153c60505270a7403582a72586192c58282a7053a192c149806b090e0ab43c142a7a52a0a741d3943300d62c1403582a70f060a4c14e82ad901e2aca153c3a70b8e1aba149c293053b01ac45d429380d6013c94a89f484e30cfc3da873326122312131c78f251215bc63c420d86620832119c09b12d21d2440441bf8a6e20220aed481292900d60f08397279a1b8401a874e824f036c58d411da16e08ca035c06b023a013c072d2ab062d033e14b82990c6209c4022845d019d032e1c182eb042a4874a9080e4817b15ac0fc406b823a0e9c202804f023a0e9c0359433017a27cc4f889df070a077410d406b809e0474466824f01fa02f41d3860503364ed403589f3139a27c41c2822f030e311c10d406b849e066c07a85c113e6273423981870a7208bc035855d1d9502f608e80fd074e02f434683cb239502f608e804f017a4b0c466824f074e06fa05ec11d0696032c2c7811d0b86013c07a83a7276a05745588b03269a02843b187610eea1e2c09387050179057606d8896819704741c883a701fa032c2d3815d10461a3499b916f0dae1bb434e857b05861bbc491415d823a1814466804f049e0e9c0ae81bfa76a06fc52e85390b1e098a0dfc04f037e14e4170818701271d5404941bf81ea1dfc52d8385045e308410d415d809e047407a80cb119a0e9c30280fd03364ed40ae806b816e33cc04183ff00d5032e08e88cd0b620e9c1c8860501fa032c8b688230d1a) (q (ReplayFast.packedGroup 6 0x30c33e9340876b0a641d1c49f22650e6e2da928287273ddc27c8f64800b0014a224391800a246a099c00502650e1e00288d686ef00142354373800a463a1b6c00528dd0d7e00293a886af00149f1434f800a29aa193c00514f50c960028a1c864300145aa431b800a2c7a185c00515110bfe0028a3285f3001438c42f7800a2fa2179c00517bd0bbe0028a4485db00145a342e3800a2aaa167c00517a50b0e0028ba0856b00145be42b1800a2f82156c00516910a9e0028b00854700145f3429f800a2f5214ec00516790a4e0028abe852300145a14289800a2a6a140c005179d09e60028bc884eb00145b04273800a2eea133c0051451098e0028a9084c300145df4259800a2f0212bc005175909560028a58846b00145504233800a283a114c005162108860028b76843300145b541fb800a2dea0fbc005159507ce0028aec83a7001457a41d1800a23c20e2c00515f507060028ae2837f001457f41bb800a2e720dac00515b106760028ba2833300145c74191800a2f6a0c5c005147506060028bb482fb00145cb4171800a2dc20b7c26107f505a60b489e9091627aa0b4c48f09262bba0b3d039180905562d190d5012105161be91db27cd04fe1b0921a827b168c6354127800a03a40888b3481d34bbc0888067000a4bbc0888abf000a04449778b49000a0444977946f024e00141ce859d0b6610c418d8b1122da2c7c19882d102da08bc07487aa824f0014a378126826f0014a004127800a2d0c262884d163e1804588411180a20ee2085c6bd0a6615e2075cfd5235a4042074c2e10f221f940fc84fd0649018e03190d2804b00541279361004a4d6a048c015049e154c04880e7802a093c710808105924cfc1b080af016a096206ac45d2491032e49f85cf019621fc20f907e819710aca7540c99ae6404c0858dfc818b00145b58217175902be057800519c902d60028934816700145b582d9146502be0028a33141e0b3450e4099800a2f2451d82d5172d010e3498042810345b400a824f0dba0202048c5b51bfd020600a824f0dc603d400a824f0aa61b8406480c505220e5c41090b301024ebc1fe81df0b76420c25c871102ae1be4098836b245d02060b2815b01310056048933102ce00541a48081015e4c748c390d50ae602cc1d490cb234625640ed86cb0de2034445f40b38102024498e918729f233441a4816717fe4fc2057c34905ce4d1a048cf37002a02440028c0b1655024600a83a3002a024404080050d1a302c99b88230d222c442b9857d280252a449b86d701662d0c23680af02de089c32a9419167a2d1c29983f51f621bbc7de40b3994231d41f14091800a00546058a00810345b400a4035870a166433793f906b2117a00acf37000a005401a84ad143a01ae0028110806b01ac93c806b002a001451483d7006a2eec62a8b6080d7001400a8067022201a60028a0080cf0014595402586c2337a00ac02507a2001400a8067171e0bac50e8025240a16fc1d6803516aa01a45d0933d027e24b2034c00505b61af42ca83d7173a4fe461e835d0ff500d61d685bf006a2fca033c4b700490056002801500ce009417584f503be0f5c8da92050b7e0eb406b81790306062406c91d10d0219742f88bf3267a12f436980350b0e16240348be518aa2dea034c39f095601a448e85e280d3001416a839f16ee1edc2d9829f08621e641ae87a4802b019c1cf8025000a0bac1eb91b50b7e0eb4520818323a22fcc1708331267a1b4c01a8a450652283c35e80150f25019e0028025096e0bac5198005096e0f5c2df83ad179e2fcc62a803516d5013e8da92051b9206b40e2809110a1009679b8005004a0e1427a915f163e280416a804f0b4e05a42ac82e10662446c588826d167a03d406d83f50926098c14087410d0207dc870836124b613b4729404f800a2c7c0128a0105aa0bac5a386bd009e2c4413693f9168616a407a80db03ea24dc721404f800a00945008005168e2c7c16a90c11686083425587ab0f6a1dec2d980db17e20d7429440259e6e007e9558017800a2cd2006c3610405001600688bb003e00140ce804f0c96039c1c9801704aa19f41b983cc802f007c002819d009e192c07388b9001a1e0c00b839f0ba20014012801f033a013c32580e72182005c0068783117216bc4ef820902aa14c44fe4025801a1e0c00b839f003e00140ce804f0c96039c45c802505aa01a440d40258b1e007c002819d009e192c07388b90b8227ec0348209117a10c44fe88110dce129c6764017809e007c002864b01ce09ca002c00d1176007c0128005098a007c01280d5000a04f40068783002e0e7c0f98b290b1e0dfc426886b160a2c9c16686d0804b0094468800d00d6297c42b8016804b0034027801f0f06005c03381b5128e0092035c01f010245b400f808100cf22e40068783002e0e7c2e88025801a27d200bc00d009e2c82006c01f004a066400b833f001a131499f8823049e3d3429c88aa801b007c012819903460034175804f00ce07841d680d719120c5c5f991b50d0a21340744067802e009400f858f0dbe007c012850f001a31ec00b819905d6019c035884d157a21ac56a8601158d01ae006824f119621ac34080b313d9005e00f80250332068c00b84c5267e302c0dd824e802f007c012819903460bac027806b109a005c64482c910d6) (ReplayFast.packedGroup 6 0x31a49e781e8841f0d3469e41918cfa0f4a0b5d2ff22b102f641f817881330ebc05e818b00d605ac048823506ee0a746448c0b17e6093c04c860a82d705a405e818b02d60b6c1bb8c870ebe1eb4106416b873a05c405e837706f20ebc198916d02fa02641d9829d0f562fcc3c886d30ae102f614e820f00de083c14e8181075e322415880e90f9214940b582f3032205c42ca84ab0d7a16cc33780bd18e219fc63b420f841e0ac4644829c841f083c0be8c0b0539083e11a8187053a2fcc369837f073a120411a40f7817e083c12880f705310976027861c83730504945825c829b14d40a681b925990bfe0c383390db1074e2d181d326190bc62ba951e85c70ffc2fc85f722560044009892e836717cc0d983d484c30d0c1a0825682a3001412a826302a20b8a002c00504c2070213ed52902d22cdc4fc8303162d074e2d193030b6e4cdc2a7861923fe14bc1bf8339073a27e458b82d507661ebc3ac890e82d3074c2db816914a609f456e838505e22bcc9408af104ba0b8419a856d0d7a4b8a13ec27d252a2b92178c27d119a2b920b4c16903a509f655b81d321d22b440b48a530b6e0e741bf83ad17e6080c3698183090105a68748ad1156e388490280d7184e4c5457980d90d022bc41d08aef0b6612ac2c984310ab64ac417889e902d21f6c3978c550f460d6c1a88ac306ba09f4a1a82d515c90bc68748ad1256254a44f489a915dd0bbe96493310101099e2d98bf084670fb441583ea843b079c17840bd88624b9461e40af8cf60874367929a80d301a4057943500d202bc05e916d064902f690280d9236a060c17f82a101ae1a045f984730da623fa057c38100d2302c19283a1191200bc2d983ad0b7e1c4436980d70d0205e411991b5240a060c06c80bd06920824996883f05de02bc2978504817b01a41d685bf0e221b4c06b868118160c9411980bd04cd100e0cd939c87af03a42a892b0870f0e1c14042ab83e60a0442f821882c308bc0da40cd872a0f5c0b080cd03c246d490283ad06f6035c6b08ec305550f8e1bf838904310f5e0358381862e01a21bdd1b500be48121aac2d303690d4e1a9825706fa07021a9c379070607ca180c0db06350bf646f823e854b04fc160428781b60662059c2dd016509a686782b682bb05741ba41ef8452504400e41d180ca09d2077c40301dd06fe69d83d71ced054e035896304ad042e08585a7059e0bfc03582570d7a0244144814f0b120b841c2833506021e343f09345053e052664480168217005c0f982ff00d605240a982cf04ae042c13c4149837e15cc2d28149050106fe2d9815399120a7a0a4c1f305fe0e2c49e87630e8a1d74051806b04ae07740a49337033105263c7928927d60a944d4411588be119c230846b1b41029675781a51cf9014e1119195007a04ba01ac48501f6024401a82570382535c1cf8067181612b201ac03503de085c16d83e301f6024424281ef050e085c16d83810ee61ddc3b883550eda1e2c3e587a90e621eb40df805305fa0d4c60b40538d761afc2c9821703a202940a981490992131c0e980790932112c217826908920454334863900a610cc2f54035890a07bc10b82db00690d5607d809103de085c16d843b04f6034c0528559009a37ca143c2db271630a43b183550eea303a0f7c27b01f6024424280a5018a02cc0f9859b03de0544167837b01f60244052827b018a02cc21d80d31be507be1c0828703dd1216035813683ab00540ea824e832712143de41478326051c56d44858516012486444839c2e4254222906888ff47942ed4261829a098223dc0a3014a007223cc22f171111ce1ab82ff05a20c92236c22f095904ae1c286bd029e134207bc12b01ed0cf619e8262848b11b47f882451f7d11b612f82531f2d11ae23384111b75119e22f8461084e103c6d14461885610a440242b3845e0e843bd87910aee0aca22fc941298a10b420b908a888f0cdc1998a8a888713dc27c8efc87fb0d849c6402187fa119c6278020886f3adc21b8d4887a323f41e84437834a3a1221aceb5034a3a0a202c18716810ff623383fd083e101c6d143fd9b2a104c83543fb873a005a120c6cd2191048609092048257011c00140b7a33a44a41ff80b7000e04aa0b2c2410b72168c26d816510ea35521fbd4af10d10fc608f8e2480cb01941f8801d07ee14bc2a78555161e08ac58643f7961200740a582eb03464ac42ef89f1093e034c4638ddb1bd205ec29d927f161d0fc6114806580ca0fc40b8853b19120ad21f8c0650a5e4ac42dc928100ca197c29a853b16dd07de2528a0680cb01940c689050119019600e814b05d6068c740817b08a200740a58e8105d60ee417581a302f600740a5804d0682019411980750eae4f52032c917011a01949c2803b2806473a00ec3f1155e07dc64485b9250200721f8caaf17e61b4c06b868103ee309c56383ad0b72080c0c190cb01b24d6c564855b099a177c2d08489158a10c42d984830fba2b0c3969378803b2b1c0fb807d158a2b0c1ee8ac902be0c5c8da8d61094a0fac00e42878ec61d843ba878b050d0f6673c8d3d07af4feca0443d58be6348c0d78e6c87a7127c35243d198662fb40d28c42879f06bc74243cd85c2052ca2340b18b2a02c21e5c0e906990efe31086270d490ef61b18cb287771b5c36290cf05ce1bec1b087f4876f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1a039c34b01f601cc0e391b5002d01ce0e391b500e60d24048407380d20cbc1498889045245b465893c306360c0466c406580e601921bcc42300c90dde212806486bb1084032407980f201921adc49900c90d6620f806486a31074032407180e201921a0c42900c90cfe29d8064867b14cc032433588320192199c41700c90c0e20a806485e7104c03242e58822019216dc40f00c90b262068064853b102c032427988120192138c40700c90976216806484a710ac032423b884e0192112c37904e1086e13c825c82a74e2c0a941f783ee08620a3c1470dfd07560d481d4816703ec05941f1a4920fda0b2c0cb0bf9056e0ad816481d30ebc0744091875e02420b6c2d102d9013e07d804e82ab03ec0aa41c381f602420abc51d0c59054631091668197032c2b1854f0dba4a4410d90dd104104ae20d8064819721ac64480cb02561b740148069053a16ec0e19337059203d4180836102a21c9c88e911f11d638a20a8c1492166389c2d4813300ce053c176414982f60544713412b819601a42dd86dd0aa64cdc0ab80f5060200b40f886f91c7a38bc1298ce9078a340a065d33f019503be131823b064d032e112812b10d6154c14e86dd038621340ab88cb059207c437c836106d603bc917867b0d2a4f74065412b991205241a7829d00ce0cfc1128c89053a019c170886b109a0bb4148812b00c90aae2458064844b0a7446682ab0aa64e8c09b814905620b6c19084ad042e24542a986dd0386055c07786f9044a354a16dc1490556154c9d186dd0386055c38086f901de0894a614149919a0522155c29d119a0d3414e85bb0dba070c11c88cb05921a141b485e10caa012c25c87cd0de20bca14ec5bb119a4f3c181829d065e0aac0e1933710d6322417288cb05921bdc340868506c20dac02582db07c6005c1fd82b885b74a8c098886e85730ac41d987ab0ef608a4477831a85630b5c168832085570c0c0b4429d85920d841b488cb279e1b7414e86fb0386184a14ec63b0c3e220214bc54100c90a26032852f2492011422e83ef0c42119a13ec9bf09f213dc769427988863bd427f90ac84d73b3c4df84fb20690976775909309f6426a10dc5b508fd01de03b8064821b124c03240c98192086c086425b8042494c351419f85b20b745b240f983b6067c09940198032004c07c40cb81960192128c62722cd08d61fa8064843b01ac03381a307f1051e0d181468437043c0848e08842b0ce4155407b80f601920dcc261067a0a2208ac11500c9062e1df83ee83031a5c0bec84700c90086010806482e31d6c032416980d601a20a6d00f028b0f7403240998a12159c2834065813201940a28bc719122cb20a2c06501322cb404c806504f205140b4838b075a035c5f986810da605c4515817d10ca4bbc2cf818315262f142d9814c82e305c40a2816900ca02641c5893d0eba1e3c13c90e9197e2e1a0bec09900ca09e49818a2a82e305c404c8065178609e42d084cc82e302640328bc31526026403285b3028a05a41c582790b6e2cb40c38bf30da605342278bc4829b228c9664065a52a053403292ab028a05a40b8821d0aaa2fbc04d818116b2062c6658baf02fa4a540a28169029a332c5d7849f00c9062e94a8065256228820c0c14d00ca05140b480a1185628849908bae82e305c40a681450bd205a20b8d29525562a34955817113aa05140b4814d281a2a7c0998065093e2fbc643809b14e605f633e92eb0bad05c695581330cb201920a6c17125560534546847114c5053603281710ec21fac955814502d205f494a8b2307160e9431e8451030606e40bd8bb1029a1b647458597065e1c141e083cf071e4c5c12d8e7482fb05c44668bb308e24aac5d9834723fe100a0b8c17100ca06040be84510aaa54a459b418185c205140b48333220105f60328bd700fa2ce20b8c14502d20b8403282eb0ec21e2c3ae8791255610ec099814b066a115488081710e0a222c95581330aaa4ac42288e4721d22334369824f058e2c5a0b8d2ab087604cc03287630fa61d743c88e4721d22334369817d08a21554958817082fb2e4c1638bdc82e305140b489f9014650ba032c06503164aac11a814502d24a540c08335119a0ac40c38075057101960a28169252a06041c18171255608d40ee829d122e50d4032821b02f905c60b8838d241a0a720b8c181255608d40a281690bd21d740a583c90cc61d843c581710b3a252a0b8c14502d20e0c955823503ba05c41c783cd042a0a5c8b6826b251205f20e9d30504b905160a28099291a074c12e8b2c83a74c140a2c09904f2504414e4099828a094404c839d03a605a41be82db068204cc19c827d0aaa153c12782ff146e2e4c9c78bd684fb026416d814503a60d04099833902d20df4128839d075e09f46448bf3049e1b4c0c394cb07661eac3d6877b0f221d7c194835906a2120450a435184a24e2c1ef8b90868302642db82510ab609f41d6817910b64f3411f865525fe021c1f942dba62a02620e9c099262a026479b81d30265051604c929905b602641ce92ef260a05a41bf814502663f8c531414584a20ce40a283b317261eac3bd8791116e2ce2192c6750d0a1a8216dc09925de0b6c12885b7260a175c0b4837f05a22a045c98ec105fe2e045ca83038a9e0b92179c6dd0a22149a16dc4a501310946874809883d3) (ReplayFast.packedGroup 6 0x3ec126824f067e01dc043849f1f36013c06981871a4e1bdc69740a1857e0282030c2dd0201013e018804f05ba0184080c2d321d229fa030c087009e040401880fb0212153c127807700c216e40cd81871a4502ae265866d015501862d0806082130404a94804e820704cc03b80fb0516093c19f8d44820300c419d813281ff0a5c1c940d3849a01f42bf40d18676111a055c25b0d460efc068408781f600c4045404f83b20d7a018c0ab0062021c02780fb21da3352055c08719a600c6080804f02d6076495580870156044c07d849f021e1a5c34c810301a603fc084839b01ea505415080311b2636f4222819f027e43ea018cd3f04f200c46d28da7088a470c30a8657105220b441891310c660f946d584c30dca36a2084d1ad246a0b146888d091a0a0aa408340d38206034c8d69235058a0d5c67a41038212040c0aa8379054a48d46ea41558212343470892350511043e055810f02120ed41188154876b0de412e8e12821f02ac07d83cf21d203d41ab810e87470a746d04393828a364a152c10906f20ccc70742898592385a118c10906ee38420aace19021236ea087cd0906ba343a080c04f255605540ec80fb009e43b403f816b2556021c05581010d2a1a640878289196208c2087c69901f643b4a608ccd11e60d5c087410181f6013c876816b0532530466682a506ae0e4a055c0ab01f652a41d1849f01f60a6408090b8851344dc1b09118815702ac1da815581f652a2089c113010e05ac144815507370e6c08183c082ab0554144816b24420f121e0cdd907360ccc0848dd682ab0a24089808703b24aac0aa804f078203fc1ab82c50ffe0a96479826f05490f060b583928737376406980ff1a1609e4684428983b20e6c2fe411383b2013c07d90e901e9034e67d8cfd04f233fa043c1d92556055402780fb010e044c0ec849f03b205ac2ef408783b24aac0aa816b01f6034c01c80872a5240e2087c10f1cb2397c14e8e68821f043c72a835d1cc1043e13c83031cb5041e0c7814505ba2e22069c10f03b24aac0aa816b009e03ec0699039093e3e6a069c3570d06041c08180fb01a62feca5981151b3e09e46c88045051218841f68457057608f611a824e81a703ec24f80d3047a35141c0cd4104f234fa1abc2dd10ed043e0ec92ab02aa05ac07d8d03021e0d5c24f903907020f041bc833304ba39548978e5a878339641bb82c91cd244bc72f4381a47e20342f69129070239a419a8e5e87030ccc12e8e6086af398c1bc833304ba395c72e8e65008a47ec1269512847b09bc22e888520720d8411e42df85a60b64190428585b200720ecd2ab01670d5c8b680b282d74aac0b54015802a093a0d6cf6f06ee3d420c4cda904e236d2080d479020105ae2ad816a82ff00e401e83bc82d7013c16e8016809f0f342ad817f079a302c07d804f02d630da027c2dd02fe01fc60583cd196203ec2dc8189049e306402782d3159e2e2405181ad02ce46a411a8e07049237ea0d6c5df0799063e07d82dd070106261e6817f031e0f020bfc17f079a16e40278c0b01f6156c60c8285184e15d416f8739049e0cf41e788411bd505fe60583cd009e156c0ed85df184e07640c485b918321c8404680fb035a035c0bc8009169a1a5c34a950902fd0f3e6a281091bd10f369558c0b06ad0c7669184ff1a810b7e1a580fb05ba0e041a590e9059d0aee2da91388567154c3234175800e0fba08cc10d0231046e19f880081bb074419340a18d0e263a04ec29700f60272041c0dd167e00b44fe848f01422cc417690e916360e7c041833706fe0b741d982df0f622aec3a28155194601d453340dda62a0bb2050c0a12556299a050c0a1167e0374586866f02ea523455d40dd805a27f403a81a301164aec58d82d327a64c8c0418d0681430bb401689fd093e545c5338075014219f4250887901164f4c58d40a1805a27f4176849f2a2e299c03a8b0d05b2523455d80a1190e1d8c06e811a82eb00b44fe82d90b3a02844a582bb164e09b43e38b1a81bb00b408689fc805b0bb4252802d161a037459887850bbd00b617690e9163616dc25292c3064a2cc416882b302ea032c97786b102c600b40cd831c85670bb49618b3121d22c6c98282d1073e2aec2ce8b2707ae188c533417585da4b0c59890e916360b442db80cb25de160c0168b4514ce08bc0c38ec881bb0bb48748b1b059a129406e80cb25de2d14533819b030e0ce40ba87ab07fe0acc11a8ee687130e2c1c4801c8793522c75c436b84320a043b38198839f02a4337844c839b16dc034405ba36a035c5f9920502ae016a0e3c36b285204fa03fc073038e073c0e692b12a5201fa1e2c3c51eca3ddc13c8f5480ff0f048d4824f16da1ba4376884900fe221c1e2c3c506060d747a743c59ec60a747a943c1a55e15d4410927712910e4e71d8e3704f238d21c6c2c516990e16812902f04f240f21c1d0230606407a1c0cb8b05a628ba03fc3931d6901ce1a5807300d201fc0ac834906fb032c093407f80e601a403f88df002e0d2403f807300d20734065933711ea0f2c2b990f280ff01cc034807f038e073c0e68349196248541be82b1070209d4190822f1d923f5c7468f9305f63f6c3748fdd09f6032c15a43818702085c8da806687033e9c75f8f9306463eb43768fa906063e9406586db22290df610c8199018a)) (q (ReplayFast.packedGroup 6 0xec05f803700da02e407b80ad006607e48f740338b4642cc10881fd006503de46f80f6806f00ec08680bf11be00dc07bc2b103a900dea0885a3006e03da086d41100d2015407bc0d1041d00ee30c9411007601a401884a7021a3cba01dc1332822237c01d80f704c207541588060807716e42d1925d10a235541b080e1042200ec9744037806e048c10291ef026a42ca0fcc11f0a8d07ce0f981f880b335d46bb829d1af5015e8088d73066a405a02ac05700b201549e3885080af16e48f7820300ae0d849e441d5a822237c0ea81a90199075610c81990596095c0628f0324c607d4939921524be169c41386bd059d020607b81d50101024e049806e845b0ccc18182791a763ccc8fe8f2a81ff03fc83e421da05240dc13c9044841b0e041bc83331e9d081e807901104f240520fcc1f920ed07fe8e092a083f342341648db283e707cc13882f31b2d07ce83683591b4907a67988f2f05b63cb20e7c14505563d42031c6a300c6008208dc93909ba00462f6811b002244a20e2cf791a9209741bc83331efe3d5c46c8f66838334fc1a88d46836b34741728d18835b06d40d6835906a2362a0dad0531b0e0ddc83141ad9b06094c82b419f86b23d520c8ceef06b23b8a0c6c18d1b79063e37b8312831b0bcc84a4189831209c41798d9c831336b41ac9070823b04748478db5059241e20b5d0a706b237120b0c35106ee36ca0aec15d02c20c0c19a8dbc82c3369412e909482bb37148558333213105566a78f5f05923db20a9c1531b7a365c1ae8dc482a7054c840825d2109054e1bb8379215504f609e8da51b7a09e46cb413d827a4204199906c827b0de41649094823b047483782f31b3104761ac8188813b0d0c04e411b8bde0f9c21c4117835a350a089cf5f1eea09c47b6410fa492221c09741018202043c7aa82711ec9043e1a882e51e9d03b616781450501036e158819905960862067c85f0641024e0a5821c80df00741494051819e030c5ad401d812601bc00e80d717e6032c48f80510d021b4c15382550b66061c11a833f01da07142188235072211f204cc235067e0262049c03500d201ac0e0806f003a07cc8b681b505aa0a4c1068bf30f561b4c3c881f880df0a4c049806911be06d413d80d717e6032c34086d3054e036c0e0806f04aa061c33340db806a0632049c29300d6070401a81f30662302c06b81b50d02036a01ac03500d2024c0da88df0525024e01a8069012600741508293021e247c0e24093a86a0a4a01ac093257601ac046834b006a095204ad06320a60a7482d4035803a07041428075042e00d4781409380d60704955825505260e940da82e101f60d540b080750126025414d8d6323c22fe2049c187067e024a087c1b5087610c4149847101ae2fcc90291b5011a070434086d301b2060c19783a105c211bc19485690f2e0e4497641098b3207cc21881ce820f166c615927b039d040e814903705923602080cf611ea20a747b740ff9b720b2484840eda6ba026206dc0db0b01034e0559315026502ae055834e819f0edc076822d094609a490e40c9a06640c43829036816707841cc815c815704cc48f831681470e141c1829d06ba40b2030c34d1e5100d698b9273242a35f2007c00f02d20d4c03481bb01b61e9c148400f82d201a4244828104ae07cc01a859b0146018408e826f01b2005c1d4800f05821a2c92781fe806b086401a828080c305a403480610502095c143859b023901860b4806900c21d1408b80d9240a0c02030c7630f62054c139816d0375017e03581c2809f0b4c18d40318062021c0278061026601dc69e80ab06b6017a055c0b3006202ac0308133009e0b745e58ae70716027202fc031010e017c030813300ee350a059c031069a02cc043805f1f36018409985470b4601dc6698d43027a17641ad8243080a348a055c03101f602ac0808169069902ae043803100c204cc03b804f041e1554043805f1f3600c4030813300ee013c07d86cd015603246c48cdd067e480412740ab8aaa167c02f806101f60c1c05585d9049d02ae0188061026601dc04380fe80bf021c01880610202034c02f8555069a02ac36680ce81ff0cfc7cc8d59235a47c4376811a819f04cc07d824f067e01dc08181871b7e42e46b08d2e8157155418386cd0b3e03ec12084b3240219dc0c98611060a49a4067819f0d3a11ec3ff405f85ba017c087803101a601840998077010e03ec0558b4d03e2041c2a793a301fe11e46b5410780c203ec0558b4d03e2034c018813300ee021c127816505a6041c11a8d8e815743a4069405f821e00c4080834d01a601840998077010e063c16e82d916ce07c402f854f02123fec6c98dbb235a0e8a02fc26f026601dc07d824f0a8a061c11a80831a5616e40558d5f00be47a2087c03100c204cc07d833f0196093a084c0fb0d3238540f44101809e00c4030813300ee021c69e40d380c203ec2534061809e021c01880fb00c201e40b4820e81570ea497d820680c3021c24f8f9b00c2494c126862e80c303ec0438061169a127c7cd80ab009e02840438f9b0bf23384018834d05ce1b140698021185e0b7416c829514e1034e37b86ed05e21ad2030c087093e3e6c027803100c20d34126819109e602867a08f4305e634f2030c49f0d4e064431d80871f3600c4358806100ee034c5f680a081a7) (q (ReplayFast.packedGroup 6 0x6404b822901ae08fc090869704c9025e25280830032122433783a7291a00d404480a90b7e035c865869507e102262cd8229086249ba041d48d094a128c04188df0521020e252803503ba128c00c822103760e9c14885bf08e22fcc10182730da602340c1832f08dd01b62528004804b3804037401b91ea1a4400d84a511be01b413b80050196065c012406d894a09dc1f0800480371a341d584a5000a006425182bd0bfe1c4c2bd857300da09dc4c486250c4e13c41f0801a80db0eac3468cee8037128c93383ab0d1a0064252947701461a6446f801a803345b400c402d9a7a1bdc6a24019894600648d6927d046e32c443c8007217205f200cc02d252a00b41c780190246071c1e1402d805a048400c402d894a0064036802d002e0c6c1688cb4803312940448019017e020c65380048107003425280668033022400680bf010600b41758125072e02fc405801902dd02262518083011204cc03d93c48113022401684a50636020ca1a834d277a1a5c06b4089a52a1294037802d0716128c0418133033202741a182c30196067419f81871ffe050405781790635020e252808129320012040c4a525560014104837c807b0824002402d8d1a0c3a012c37303360f2475e401b83360dcc7578eb5053a3ab2002c025000a01a4065801b005a07642ae8373114900b60658005005a157400a806f003605a40128081049d00b600d800502d20094065824f005a00f400a806f0103020c1158066807b006c00281690196093c055808300ce165435e945d029e08943f8402d8036005c01280cb000a093c07e83ff046a40b2012c0cb000a093c00d833d010500160658025000a009c251802d06325374051803d0a5e20fc0448081056223d434682770e4502062978207043a08b47dc403d803600140168319002e0cdc0658025004e128c0518005005a537418c803d053e03b411a9050807b025c040803d0196009401384a30146001401694dd1e8202b434683ab01c64cdc411857b0dd652dc26a817c81470ffc8f995131185025e0408005005a00f401384a329ba009406581c90802028c04b8f41015a208c375817c815b08d415a82f7033a0a8c166814c8147006c002802d0632005a04bc0970762055204bc103007639441648d3a81030014016831901123d1479883b11ef900f60028027094600b4a6e83190196006c2ae837303363b4477c8edb1dc20ec4076402d804e128c00280cb00360d242c1837302661574016803d00f634ba01ec297067e0bda016c88723523abc75982791d59009e0028025004e00b41dd86a10d4a1a24146402d805a009401e8389065e009c00d808107f61a6c00b8681057102060138900807b009c480948d000a032c00d83490b060202013c027000a009401e932d0776014404b82b70d12132a04bd4af004a006c04482b105220bb40a282ab2041022600d8016807b001494a801b0196066c1b9802706be3aaa013c005004a032c00d832f06920d1c2c180ab06e60f8c013806f007a3aa4158805191ea196c1474027800a006c0658583068e0d243318027072a014404083ab0f860a3a040c01b004a032c1b9801705623aa2028c005004a0d1c1a480cb00360dcc2c1836f11ea3ecc754402da52a0016002948d0036005c012801b005a08a4033833105c202d416b8f030162162c148403ba0223ee481b402d803600b200fc19b06e6087a002c0cb0036007c05583730336001200fc0cb01d2006c00f40258036032c8b68051004a00ec18d819b06e60bb400b82ad05220dfc16884ab0b6612a46258310800b05ec0028e6c80770094055916d0036032c0cd8373074e523423280fd01e601bc0bd8005047239c40db824b1cdd009601292ab0196006c028812706920a440f8803b002d0186192805f8a5621c201dc2ed028a220a012c0cb017e30ec0ac80c70ae604bc0928ce703e20604389870d027e1b5c36d81308037016c18b91b503064814012805b00d205a40e1806f03b216fc1d681e118162fcc66184af23a21b4c0ab8097016600ec08585ab0036326c256405ba40a03845f991b502ae035c34285bf03c2003448f821280b312b4166827480ab2304158403d859e256c14f402581ca247ca0885bf03c216ac02d401b81f60a8433e81e700360eb42df80252556170c1e382990d122fcc92180b70dda24140458170804b079c33e803d004a11a201ec0fb02d219f4a1040258542006c06b8bf30c860eb433e8697016e0a6492180fb08e6028c03c8059007a32dc4338088803703ec0b4830101ea05240ec8e30801b00340e9801b087e05a200dc1d3001a504400d81b9004a430407b8060807716fc2c3403784c6085c193403384fa09aa012c00d03a6006c01294110699009600685a9218207d4a0881d300d200c400d8f291e06098407780c48037504429280e6801b00cc00d82ef0b72168c012815b10a242cc05c80ad032a003200dc0332822020402f801b01ee01a200dc0332822017c03488df03aa1f240d4801b18ba00dc79a803b044207ec13a8321056a12ac0b687b504cd00ee33782730c0206ea01bd31702f20bf432a9162806719340668133006600dc03b80fb00aa50440188d3a806f50440198031007604ca019c033006d00ee1308060806f50441a680d11e5100ce01981d300d100ce01d80bf01ee00cc0fc82048067) (ReplayFast.packedGroup 6 0x12037c345000901b62fe800480d701f400240698a920012033cf950009018e613800480c34a04002405f90a2001202dc205000901662da800480ab174c00240538aae0012028c5510009013e2a78004809b167c002404b8b720012023c49f0009010e2ef800480831774002403d8bb6001201bc5d5000900d62d18004805b168400240278ab60012012d19b0009007e2aa8004803b4ac40024017802e00746db83511b8d00761bb83592151005e8438d9b04a641ea007c005093e04ca006c20d1a8a3d8c1648f52800b00140348001006a0094006800f002e04bc05d80c30266007460491fb00f634ec69c8d3f1a860924095802c803b00341f9800500d20004006812f002e00d442288350042118c34f4017801a001403480010259003e065803d004a007400280690002007c093400d806e009400e800500d20004006802701960c94358816300821b0ca12836306d20dbc0bf870f001e010c0e586fb0796005a020c6b100c100de012800500d2000401383250d62058c363805e804b009400e803501b600140348001001a009c065820906e6066c069807b1a4a32c4764822f0635009600e803501b600140348001019600946168223242a04a49318062804b003405a8f02803b00140348001004e00741d3846501fa52349558001064a03041c786b1032e058c02591450ce212d41b780250ae62214278401da91a01bc1c583a708ca00341b680352556034c079831b00ce007405a814b04da255201ac00500d20004480800500d20004028402f846a3ba200fc0bf02b204ba00dc03f003500360028069001a016c645806f071611c400088df0d9a082418a80cb02f2247c5f9815f0caa0efc352802106be036c184836b073a0ecc3d6875f27aa050444a84ee801b0034002806900020c52006c00d000a01a400f8111000a01a446f801f01b604dc000834d2026245401b802f01d611d4727402f800a01a446f80db001a01bc2ce80c5073a188c236401fa5560014034800100a6237c17a8237001a023419780dd003e12b48b182cb225e1bdc0f4401f801a01bc00280690b3a237c46e821711260c2a007d2c5284e1a92002c005001e50d400f81d90069007e00292ab005d003e00292ab00d6003c00280fb01a6024c01a838f251e013c00f4035800a472c1b2802f11ea0b7a017c00f01a6024c03580fb003f01d40df400f800a5044007830101f603d40278e30801f3804002c079000a034c035813700623ca40398d3a800b001400b806b026e003407d81a300ea024c1a683d8800b032c1ce806b01f60014018813706fe0ecc3d6875f003e0034605817902be01bc18b86c90caa4e2c9ea85590e06050403f84ef022a0f9c007401f80d604dc06580fb005e01bc048801e805f00c41bf839d00d604dc1d987b10e8a2224114916d060201e408c40258e4a05dc0238041077900660c480fe800727ec00c8003026601a40e989eb17e61b4c8748a17030e02643fe879b058e288c94a8a2d071601a417f92991479000e0018a2d00d20eb49ad801513d646d40c19255184e1b4c51e855b004a288c1a480bc804b0cc417087b70f0e320a001c0030a422822001c003255628b2001c069073a0ebc13d91b503060eb442d80d926b6093c2dc90e917e6000ca6d8a170da61c4c51e826d0b661a0419e813a803701140974019819600ba001c59f0aae4c32000c4a5004a01bc0ee84a31f82006400183e300021224002801b019612fc01a821905020e1c17c8199053e005c218866f0212217413685b302f249b491e87cf10724a2430686ab0d8100d601a84a500360154026831a80ab000c0128019077100d6251803502660ce4252802500de006c001839d1f8200641f1805500b207aa02ac4a509460094037801b00060e7400c8fc107c601540f680598ebe1eb415883b280ab129400286cd094600d409980190196028c012801b00de026c02c80d7024205e434b869500aa015c0648d7d120a06c419a903c80b308a40548290806b0204012c003094a00d40028025002d00d62528035000a006c012831a806b129401a804d8542129425180190196028c02682b5046a0ac4796404d8032128c25280cb01460b3462e8f2d046a180412c403599160012012d20506f6047c41d401d83de08a40f3847103a1000e95584a5291a00d400d84a3003212240018321037610c40834003874e11942518133094a00740018066803b128c09984a5291a00d40ee8fc100320e242448003052208a41d082e1015219bc13684310f3a1f3c2264003819603f41ff948d094a0014000801917e6035c0909205011a074437486970d2a047c377804d02ba1c1414140018006129400c806d004a006c114800104ea0b8407d81f706620784190839f07c648148da837b075a2fcc08f80e1030651cc3698833065200741cc879303ba507c1ba40018006129400c84a300da009400d822901f607dc190839f04421664645801d1fea04cc10a84771a6a51f43d587ad0cca19ac053809f0f221d7c9ea8143236a2fcc0c186d3065600041944003894a009403684a30912016414084310b3219bc98588550fa60424226809b238a05cc001801680b3006c252839d00da128c00c80830376033c2cc866f261601bc726885919160ba402c4083859a3cf2012c4a500321224041809711be02240124097894a)))) (q (q (ReplayFast.packedGroup 6 0x46002804f2352004402a8039003200140138133009e007c1718c6103562fb2008c011007200640278005004e04cc02492a1037a00f400b40398802001201ac04f000a20948ad80270266007c01a915d0365006602780192a260012008c011000900660028049009e007c00c806900aa00dc62182e28033001402791a8800b001400c80490136011401c802702660124728833920b1011601c8005004e04cc19c80511e8100e60028049011a013c00f8039179a073c5e84039804e061c09940058092001401c817c800b0004027824f004e01243788699011600140aa823501110066024804f00320004127803902fa1bc434c809080730004010c0270115006601380190116006402787370032009c0998049011a007c01c8045246200840c7805f0096051c4708f4108823944028c2711e85012e74c8e9504e23a5a01cc01900723cbc024808d004e007c0808e7f24620084089818f00be012a01cc01900920234013801f0202014491880210226063c02f83b1028e39f41388e7a804300e48d340198032012401086eb0d2601ba00cc04900420064378811d0e0a0012025c3b1028d012603d804f004e007c024801d0096015c0238133110e06ca02bc03700aa16b41f783eb00a717c422981048097012402a8001009e009c00f804b00ee5362025c0270092000402a804b00f6007400f80d500be116c0099243011a013c02980570012001c6b08f5880af012401b8027003e0fac2298c65236a0deca414053a1960cb402d806706d20ff46b08c39169a034402b404b807e0212024c027009e0124025805300d601de6b0820104060ea497f406b803e01dc02440538092007c035810e8093004c00f9243011a009c02481512376063c06880a0809301f40138013010200fc024805301a5020600f818a80fb013c01385ad003e536403c407b803e490c02780270b0a07840cd836706e20c346218c3318b21c746304017835a01a418f801680a701ec0298e73034a06bc1798ed680a701ec0298e73034e34c41728d2a80f702a403d8ea105e63a9203dc0a90146094c74f4079809e01c400f80271ac2066c03bc06b07d501c6200810080d3025c0c8837704a63b7a032c11704a6067a02ccd4705ca3502029cd871b0a0b946c54045808a0252028c0011e5e3cb41388f2a807b017401e4045808a09c41a8905c809b3cfc1388f40808b415c1729050807b00048ad8025a1a61a8a002c03d000a00940f9804d228200b4a6c804500a10136012804d00a60bcc199801f2145014e0268005004a42341a0801f031901360028da5004a36cc16d818d007a07cc0268045003e5362026c04d005a0094028d2eb00810136002802503e600f46d28db305b6063400f9140807b0094002803d1b4a36cc1728dc4807b00f412982f3213100f68538335211900960028025007a013200ec03700aa490402484e108ba114c22c85870be2007409c8051097901367b383351efd00f6002803d027a009c012804700f604ca01ec04d0c42007c01e404d9ef2009419980051ecd00f602383e8804b00040028da5004a04f40ae8dbd007a1bcc3768dcb1f120134354863709ee490ca6c8d5d0092186c68f84c705f61b043048836809b3e2403484f7049d00f60128005027a0574023861101f1009600080051b4a013c11e401d809204e440c94f2800b31cc00283db003a054c0128055006e011c027806105c5009600e800502c205aa00ed51300b2004401e802d038900460279512800b014c008802500e200148d69005003a1004421804d1df500768d69005005a31cc00e90ab0682429c22980651f1201dc92d824f09f63bea03bcc7300b2161c28d83231df50016038800500a501c60298011210a0204a89405398e63d5c2608059013e01f400480072252238c2f683e909c601e2012c0111b2e3714310863f000a18d41f640058c4231cca89912f000e0fbc0028453004900460088d97002636f411d8db318e6014c7c4822700ca1924950809f2252001c03e4065805a114c0ff4053802636f411d8db3003a31cc029802d08a646b46b7806500b2161c28d83231a650196127925b09f634ca029c64f226646b41234013809e02aa008c2531eae00440298065098231cc009809d09c23a9c0d284011de10196008825318e614540569241086d014e7ab825d002201dc038806504a6428c029805918e646b47fe808f1286027e08d8720811f016412e82530162428a029c4e51ffa496c2608ce723e63bdc22e8e6b215e386c157808f013d004612e8053002213947fe925b254202ba026c3231f11004612e825300a6428c639805901660134259858708a600441f68009000e238a059c751235a3ff402c80b198e600b422985872382146c057cf8906463bda029c25318e6014c056c0130156144c28a8f891de246b41918ff68157007c04ed12b07fe17b40ba40538266014c1594013806e0154229809d0b0e143489583ff002652ea054c1b51a35029e0538dab0606371a053c33304ba426a051c33505ca346a017c33f005d027e0c2820b0d5a1cfc06f409d809a015426b4091846a024204dceb11d5e09c4756409987a204ca04bcd2d1a520d44698409389ce076a048cf671eda02263828f688107051419e8f52800b0aec0024081849a001203ec233000901e60c9800480eb05940024073a532) (ReplayFast.packedGroup 4 0x5c00c87010e064a8404981708033005c065801900da05c200cc0170196003c000824f008e130400c801b00e60faa00dc6f92266001c8908235048a007200cc4c122661ba4315865107da018c4a6821b09be006419a83031001006610d801904be368200cc0a704ba13ec695401780fe003c0238703002e00fc96b4017819646a41e240138c820e32008c2351e3e37942228f66801f010c002c04f0026003c00286f70022005c02e80248023001437b80110027003c00286f7003e006c00c801300b20bcc1298f64803b23946ab4019804e0064069401b84a21a9200cc00f000a1bdc352800f000a1bdc03c801f25ce003c027801b037a3ac200bc11700ca0702008c101001f013c013801f00aa00dc00791a9008e44ac00382e303ca077c0f1809922ba008a007c001000a1bdc013800f004205f42c2801c801f0004013808b00220014377802900021bdc0278027049e0c7400780a5066a10d2008c001000a1bdc0278027003e00440be803700aa35840cd83ef07d607840294011809e00aa002c005008e0014008804f2a261bac378802d0092023401380410af61cec21e912301a201347a1401180920044013807101a6005c03440118092013c8d48100800b012402780270266001401c8019002200dc01a91a9002f06b40d581c11a85)) (q (ReplayFast.packedGroup 3 0x2c8fe86110196544c00681a103ae1bb4019400d8d2e00049558013138a2d32001d2ab003600c400680cb001e000400a804702ce005ca8986970d32000c00c90ed0021006600780470002000c00680cb002a059c00c80170d2e1a640318067075248846ad90fb04fe020c5054019801a0064043801b8196003c00b9513008e00847964019803a003400c80cb00fe003c00b95130d32011c00080030036007c01d8021845a3cc200fc019001e005c34c8001169a0a6409f8d5b240652c2006c0cb002e544c006401d8196003c00b95130002005402381670019006e0e6823500c2120c19e8a2e803301fc04640178196) (q (ReplayFast.packedGroup 1 0x40238003026600140658075049e066c0c3802e8007001400780010196093c0078017008e000c8fd800900024504031800701e21a64899923f0532) (ReplayFast.packedGroup 0 0xf000a000c0008316800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32075 : (runProg 6 (evenMask 217) (s32075,get4 s32075 0) p32075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h20 h27 h39 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7615,(R u1 Z7 1)⟩,⟨(R Z772 u80 80),(R Z4779 u15 15),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6034,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2516 113),(R Z6976 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,(R Z4011 u100 100),Z7749,Z178⟩,⟨Z1108,(R Z4969 u100 100),Z1108,Z1108⟩,⟨(R u39 Z2000 39),(R Z6354 u88 88),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2787,(R (R Z7195 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4199 u15 15),Z357,Z357⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨Z2210,(R Z6730 u128 128),Z2210,Z2210⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7398 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z511,Z4518,Z511,Z511⟩,⟨(R u29 Z1505 29),(R Z5511 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z6828 u88 88) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3540,(R (R Z7476 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7644 u88 88),(R u65 Z32 65)⟩,⟨Z929,(R Z4828 u100 100),Z929,Z929⟩,⟨Z1832,Z6117,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,(R Z4056 u15 15),Z7797,Z261⟩,⟨Z1148,(R Z5016 u100 100),Z1148,Z1148⟩,⟨Z2071,Z6426,Z2071,Z2071⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7259,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,(R Z4230 u15 15),Z386,Z386⟩,⟨(R u27 Z1376 27),(R Z5236 u15 15),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2235,Z6761,Z2235,Z2235⟩,⟨Z3320,(R (R Z7419 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u91 91),(R Z4564 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5567,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u109 Z2357 109),Z6849,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3593,(R Z7500 u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3850,(R Z7669 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z4871,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1937,(R (R Z6233 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z288,Z4102,Z288,Z288⟩,⟨(R Z1195 u88 88),Z5091,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2146,Z6497,Z2146,Z2146⟩,⟨(R Z2970 u60 60),Z7311,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨(R u20 Z1427 20),(R Z5279 u15 15),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2257,(R (R Z6784 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3392,(R (R Z7435 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z593,Z4654,Z593,Z593⟩,⟨(R (R Z1655 u80 80) u128 128),Z5638,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2435,Z6867,Z2435,Z2435⟩,⟨Z3641,Z7537,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,Z7705,(R u65 Z126 65)⟩,⟨(R u20 Z1006 20),(R Z4926 u15 15),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1968,(R (R Z6306 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2731 u125 125),Z7139,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z328,Z4155,Z328,Z328⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5121,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨(R u127 Z3037 127),Z7355,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z491,Z4428,Z491,Z491⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z6805 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,(R (R Z7453 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4753,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R Z5774 u100 100),Z1735,Z1735⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3686,Z7581,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7626 u128 128),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R Z6054 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2520 113),Z6984,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4022,Z7769,(R (R Z191 u84 84) u100 100)⟩,⟨Z1117,Z4974,Z1117,Z1117⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7200 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z365,(R Z4210 u15 15),Z365,Z365⟩,⟨Z1348,(R (R Z5212 u15 15) u100 100),Z1348,Z1348⟩,⟨Z2214,Z6738,Z2214,Z2214⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z539,Z4528,Z539,Z539⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5533,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2329,Z6832,Z2329,Z2329⟩,⟨Z3564,(R (R Z7481 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R (R Z7651 u88 88) u128 128),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z4833,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1836,Z6138,Z1836,Z1836⟩,⟨(R u113 Z2555 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z4078,Z7806,Z267⟩,⟨Z1155,Z5036,Z1155,Z1155⟩,⟨Z2083,(R Z6450 u88 88),Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4235 u15 15),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1383 27),(R Z5241 u15 15),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2239,Z6769,Z2239,Z2239⟩,⟨Z3326,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z569,(R Z4572 u100 100),Z569,Z569⟩,⟨(R u93 Z1593 93),Z5601,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6853,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3613,(R Z7506 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R (R Z7677 u88 88) u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),(R Z4904 u15 15),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z7096,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R Z4123 u15 15),Z292,Z292⟩,⟨(R Z1199 u88 88),Z5096,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,⟨(R u124 Z2986 124),(R Z7320 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z469,Z4348,Z469,Z469⟩,⟨(R u124 Z1455 124),(R Z5298 u15 15),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2269,(R (R Z6788 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3399,(R (R Z7439 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z600,Z4676,Z600,Z600⟩,⟨Z1659,(R Z5712 u100 100),Z1659,Z1659⟩,⟨(R Z2457 u16 16),(R Z6873 u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3652,Z7549,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u15 15),Z7734,(R u65 Z130 65)⟩,⟨(R u20 Z1010 20),(R Z4931 u15 15),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1973,(R (R Z6314 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2744,Z7152,Z2744,Z2744⟩⟩,⟨⟨Z334,Z4164,Z334,Z334⟩,⟨(R Z1304 u91 91),Z5141,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨(R u124 Z3082 124),Z7363,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z498,Z4434,Z498,Z498⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z6809,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3489,(R (R Z7458 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z692 u16 16),(R Z4758 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1759 u100 100),Z5838,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2502 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3708,(R Z7587 u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7634 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4813,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z6070,Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6994,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R Z7775 u128 128),(R u65 Z221 65)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨(R u39 Z2035 39),Z6394,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u127 Z2831 127),(R Z7231 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4215 u15 15) u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1356,(R Z5217 u15 15),Z1356,Z1356⟩,⟨Z2220,Z6744,Z2220,Z2220⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7408 u16 16) u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z547,Z4534,Z547,Z547⟩,⟨(R u93 Z1529 93),(R Z5542 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6840,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3572,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R Z7655 u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z946 20),Z4853,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6173 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2574,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z277,(R Z4083 u100 100),Z277,Z277⟩,⟨Z1169,(R Z5059 u15 15),Z1169,Z1169⟩,⟨Z2107,(R Z6466 u88 88),Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4319,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1414 27),(R Z5261 u15 15),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2243,Z6773,Z2243,Z2243⟩,⟨Z3337,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z580,Z4597,Z580,Z580⟩,⟨Z1624,(R Z5610 u100 100),Z1624,Z1624⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6857,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3617,Z7513,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,Z7688,(R u1 Z92 1)⟩,⟨(R u20 Z998 20),Z4910,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1950,Z6262,Z1950,Z1950⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7111 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z296,Z4138,Z296,Z296⟩,⟨(R u20 Z1206 20),(R Z5105 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2160,Z6550,Z2160,Z2160⟩,⟨(R Z2997 u126 126),(R Z7336 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨(R u29 Z1471 29),Z5424,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,Z6793,Z2275,Z2275⟩,⟨Z3418,(R (R Z7445 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R Z612 u80 80),Z4738,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2461 u16 16),(R Z6882 u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3672,(R Z7556 u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z150,Z3991,(R Z7740 u128 128),Z150⟩,⟨(R u93 Z1076 93),Z4955,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1982 39),(R (R Z6329 u16 16) u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2757 u56 56),(R Z7176 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4169,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1316,(R Z5150 u100 100),Z1316,Z1316⟩,⟨Z2187,Z6654,Z2187,Z2187⟩,⟨(R u124 Z3092 124),Z7372,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z502,Z4446,Z502,Z502⟩,⟨(R u93 Z1494 93),(R Z5468 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6817 u128 128),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3528,(R (R Z7463 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z716,(R Z4769 u15 15),Z716,Z716⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3715,Z7599,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7640 u88 88),(R u65 Z28 65)⟩,⟨Z908,Z4819,Z908,Z908⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z7016,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z4052,Z7782,Z244⟩,⟨(R Z1144 u88 88),Z5006,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,Z6406,Z2043,Z2043⟩,⟨(R u120 Z2878 120),Z7240,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4220 u15 15),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1362 27),(R Z5226 u15 15),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2229,Z6755,Z2229,Z2229⟩,⟨(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R Z7412 u16 16) u80 80),(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩,⟨⟨Z560,(R Z4555 u100 100),Z560,Z560⟩,⟨(R Z1552 u126 126),Z5552,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6845,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3578,Z7494,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R Z7660 u88 88),(R u65 Z62 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4862 u100 100),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1920 u103 103),Z6202,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,⟨Z1173,(R Z5064 u15 15),Z1173,Z1173⟩,⟨(R u109 Z2121 109),(R Z6482 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2953 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4332 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1419 27),(R (R Z5270 u15 15) u100 100),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2249,(R (R Z6780 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3352,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z587 u16 16),Z4603,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1630 u16 16),Z5619,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2412 109),(R Z6862 u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3633,Z7524,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7696 u128 128),(R u65 Z116 65)⟩,⟨(R u20 Z1002 20),Z4916,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1961,(R (R Z6294 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z7130,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4148,Z300,Z300⟩,⟨(R u20 Z1213 20),Z5110,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2166,Z6574,Z2166,Z2166⟩,⟨(R u124 Z3028 124),Z7345,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z483,Z4403,Z483,Z483⟩,⟨(R u29 Z1477 29),(R Z5433 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2284 124),Z6799,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3434,(R (R Z7449 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z616 u80 80),Z4744,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5755 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),Z6894,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3680,(R Z7572 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4006,Z7745,(R u20 Z160 20)⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨(R u39 Z1993 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2772 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4194 u15 15),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,Z5159,Z1323,Z1323⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7382 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z507,Z4452,Z507,Z507⟩,⟨(R u29 Z1501 29),Z5488,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z6822 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3534,(R (R Z7469 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4774 u15 15) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1783 39),Z5994,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2512 113),(R Z6959 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3721,(R Z7611 u128 128),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R Z7617 u128 128),(R u1 Z16 1)⟩,⟨(R Z773 u80 80),Z4799,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6042 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2517 113),(R Z6977 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4012 u100 100),(R Z7753 u128 128),(R Z188 u84 84)⟩,⟨Z1111,Z4970,Z1111,Z1111⟩,⟨(R u39 Z2001 39),Z6358,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7196 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z359,(R Z4200 u15 15),Z359,Z359⟩,⟨Z1341,(R Z5208 u15 15),Z1341,Z1341⟩,⟨Z2211,(R (R Z6733 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z512,Z4519,Z512,Z512⟩,⟨(R u29 Z1506 29),Z5515,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6829,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3542,(R (R Z7477 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7645 u88 88),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z4829,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z7026 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z4062,Z7798,Z262⟩,⟨Z1149,Z5022,Z1149,Z1149⟩,⟨(R u120 Z2072 120),Z6430,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7264 u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,(R Z4231 u15 15),Z392,Z392⟩,⟨(R u27 Z1380 27),(R (R Z5237 u15 15) u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2236,(R (R Z6764 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3323,(R (R Z7420 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z565,(R Z4567 u100 100),Z565,Z565⟩,⟨(R u93 Z1581 93),Z5572,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6850,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3594,(R Z7501 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R Z7671 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z4883,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1940,(R (R Z6234 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z7083 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z4103,Z289,Z289⟩,⟨(R Z1196 u88 88),(R Z5092 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,Z6498,Z2150,Z2150⟩,⟨(R u124 Z2975 124),Z7313,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z460,Z4343,Z460,Z460⟩,⟨(R u20 Z1430 20),(R Z5280 u15 15),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2260,(R (R Z6785 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3393,(R (R Z7436 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z594,Z4655,Z594,Z594⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5708 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2440,(R Z6868 u128 128),Z2440,Z2440⟩,⟨Z3642,(R Z7538 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,Z7706,(R u65 Z127 65)⟩,⟨(R u20 Z1007 20),(R (R Z4927 u15 15) u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1969,(R (R Z6309 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2734,Z7145,Z2734,Z2734⟩⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5122,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2179,(R Z6597 u128 128),Z2179,Z2179⟩,⟨(R u127 Z3042 127),Z7356,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z492,(R Z4430 u100 100),Z492,Z492⟩,⟨(R u93 Z1485 93),(R Z5454 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R Z6806 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R (R Z7454 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4754,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z5796,Z1736,Z1736⟩,⟨(R u49 Z2493 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3688,Z7582,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7629 u128 128),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6986,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4023,Z7770,(R (R Z192 u84 84) u100 100)⟩,⟨Z1118,Z4980,Z1118,Z1118⟩,⟨(R u39 Z2031 39),Z6378,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2820 120),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z366,(R Z4211 u15 15),Z366,Z366⟩,⟨Z1353,(R Z5213 u15 15),Z1353,Z1353⟩,⟨Z2215,Z6739,Z2215,Z2215⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7403 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z542,Z4530,Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5535,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R (R Z7484 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R Z7652 u88 88),(R u1 Z38 1)⟩,⟨Z934,(R Z4849 u100 100),Z934,Z934⟩,⟨Z1837,Z6146,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z7067 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z4079,Z7818,Z270⟩,⟨Z1158,Z5037,Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z6454 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2901 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4236 u15 15),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 Z1384 27),(R Z5242 u15 15),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2240,Z6770,Z2240,Z2240⟩,⟨Z3328,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z573,Z4594,Z573,Z573⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5602,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2381 u126 126),Z6854,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3614,(R Z7509 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R (R Z7681 u88 88) u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z4906,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1947,(R Z6245 u88 88),Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z7100,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,(R Z4124 u15 15),Z293,Z293⟩,⟨(R u20 Z1202 20),Z5097,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2157,Z6538,Z2157,Z2157⟩,⟨(R u124 Z2987 124),Z7325,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,Z4350,Z471,Z471⟩,⟨(R u124 Z1458 124),Z5418,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2271 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3412,(R (R Z7442 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z601,Z4733,Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5718,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2458 u16 16),Z6875,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3654,Z7550,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,(R Z3983 u15 15),Z7735,Z139⟩,⟨Z1042,(R Z4932 u15 15),Z1042,Z1042⟩,⟨Z1974,(R (R Z6318 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u62 Z2751 62),Z7153,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z340,Z4166,Z340,Z340⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨Z2184,Z6622,Z2184,Z2184⟩,⟨(R u124 Z3086 124),Z7364,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z499,Z4435,Z499,Z499⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6811,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R (R Z7459 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z694 u16 16),Z4759,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1760 u100 100),Z5954,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2505 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3710,Z7590,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7635 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4815,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6995,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4032,Z7776,(R u65 Z227 65)⟩,⟨Z1140,(R Z5002 u100 100),Z1140,Z1140⟩,⟨(R u39 Z2037 39),(R Z6398 u128 128),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2867 120),(R (R Z7237 u88 88) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4216 u15 15) u100 100),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,(R Z5222 u15 15),Z1357,Z1357⟩,⟨Z2223,(R (R Z6749 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7409 u16 16) u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z551,Z4535,Z551,Z551⟩,⟨(R u93 Z1531 93),(R Z5544 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3574,(R Z7489 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7657 u88 88),(R u1 Z43 1)⟩,⟨(R u27 Z953 27),Z4854,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u45 Z1880 45),(R (R Z6174 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,(R Z4084 u100 100),Z281,Z281⟩,⟨Z1170,(R Z5060 u15 15),Z1170,Z1170⟩,⟨(R u109 Z2110 109),(R Z6470 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 (R u20 Z1415 20) 27),(R Z5262 u15 15),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2244,Z6774,Z2244,Z2244⟩,⟨Z3339,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z581,Z4599,Z581,Z581⟩,⟨(R Z1627 u16 16),(R Z5611 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6858,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3618,Z7516,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,Z7689,(R u1 Z101 1)⟩,⟨(R u20 Z999 20),(R Z4911 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1951,Z6270,Z1951,Z1951⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7119,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z297,Z4139,Z297,Z297⟩,⟨(R u20 Z1207 20),Z5106,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2161,Z6554,Z2161,Z2161⟩,⟨Z2999,(R Z7341 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z479,Z4386,Z479,Z479⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2278 124),(R Z6794 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3420,(R (R Z7446 u16 16) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R Z613 u80 80),Z4740,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2466,(R (R Z6886 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3675,(R Z7565 u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z156,Z3994,Z7741,Z156⟩,⟨(R u93 Z1077 93),(R Z4956 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1983 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2763 120),Z7180,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4170,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1317,(R Z5151 u100 100),Z1317,Z1317⟩,⟨Z2188,Z6658,Z2188,Z2188⟩,⟨(R u124 Z3093 124),(R Z7376 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z6818 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3530,(R (R Z7466 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z718 u80 80),(R Z4770 u15 15),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1765,(R Z5982 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2509 113),(R Z6947 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3716,(R Z7604 u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7641 u88 88),(R u65 Z29 65)⟩,⟨Z926,Z4820,Z926,Z926⟩,⟨Z1829,Z6090,Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z7017,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,(R Z4053 u15 15),Z7785,Z247⟩,⟨(R Z1145 u88 88),Z5007,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2045,Z6410,Z2045,Z2045⟩,⟨(R (R u120 Z2887 120) u128 128),Z7248,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4226 u15 15),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1368 27),(R Z5228 u15 15),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2230,Z6756,Z2230,Z2230⟩,⟨Z3317,(R (R Z7413 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z561 u91 91),(R Z4556 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6846,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R (R Z7666 u88 88) u128 128),(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R Z4863 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1924,Z6206,Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z4094,Z285,Z285⟩,⟨Z1190,(R Z5066 u15 15),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z6486 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2956,(R (R Z7305 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u65 Z446 65),Z4333,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R Z5271 u15 15) u100 100),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨Z2251,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2251,Z2251⟩,⟨Z3359,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z588 u16 16),Z4604,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1631 u16 16),Z5620,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6863,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3635,(R Z7530 u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z7697,(R u65 Z117 65)⟩,⟨(R u20 Z1003 20),(R Z4922 u15 15),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1962,(R (R Z6298 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z7131,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4150 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1215,Z5116,Z1215,Z1215⟩,⟨Z2170,Z6578,Z2170,Z2170⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7346,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z486,Z4404,Z486,Z486⟩,⟨(R u29 Z1478 29),Z5434,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2287 124),Z6800,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3439,(R (R Z7450 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z617 u80 80),Z4745,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,(R Z5756 u100 100),Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6902 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3682,(R Z7575 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4007,Z7746,(R u20 Z161 20)⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨(R u39 Z1996 39),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2773 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z353,(R Z4195 u15 15),Z353,Z353⟩,⟨Z1327,Z5160,Z1327,Z1327⟩,⟨Z2199,Z6721,Z2199,Z2199⟩,⟨(R (R u124 Z3100 124) u128 128),Z7383,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z508,(R Z4514 u100 100),Z508,Z508⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z6823 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3536,(R (R Z7472 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z722,(R Z4775 u15 15),Z722,Z722⟩,⟨Z1789,Z5998,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6962,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3722,Z7612,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7618,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4800,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),Z6046,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6979 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4015,Z7754,(R Z189 u100 100)⟩,⟨Z1114,Z4972,Z1114,Z1114⟩,⟨(R u39 Z2002 39),Z6362,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7197 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z360,(R Z4202 u15 15),Z360,Z360⟩,⟨Z1345,(R Z5209 u15 15),Z1345,Z1345⟩,⟨Z2212,Z6735,Z2212,Z2212⟩,⟨(R u62 Z3169 62),(R (R Z7400 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u27 Z515 27),Z4520,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5516,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3543,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7646 u88 88),Z35⟩,⟨(R Z931 u84 84),Z4831,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1834,(R Z6122 u88 88),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z7030 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4070,(R Z7802 u128 128),Z263⟩,⟨Z1152,Z5023,Z1152,Z1152⟩,⟨(R u120 Z2076 120),Z6434,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7266,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4232 u15 15),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1381 27),(R Z5238 u15 15),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2237,(R Z6767 u88 88),Z2237,Z2237⟩,⟨Z3324,(R (R Z7421 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z567,(R Z4568 u100 100),Z567,Z567⟩,⟨(R u93 Z1582 93),(R Z5598 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3595,(R Z7503 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R Z7672 u88 88) u128 128),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z4884,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7088,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨(R Z1197 u88 88),Z5093,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,⟨(R u124 Z2976 124),Z7318,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,Z4344,Z465,Z465⟩,⟨Z1451,(R Z5292 u15 15),Z1451,Z1451⟩,⟨(R Z2266 u60 60),(R (R Z6786 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3395,(R (R Z7437 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z595,Z4656,Z595,Z595⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5710 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2452,Z6869,Z2452,Z2452⟩,⟨Z3644,Z7546,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R Z7711 u128 128),(R u65 Z128 65)⟩,⟨(R u20 Z1008 20),(R Z4928 u15 15),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1971,(R (R Z6310 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u62 Z2742 62),Z7146,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z331,Z4162,Z331,Z331⟩,⟨(R u93 Z1286 93),(R Z5138 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z6606,Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R Z7361 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z496,(R Z4431 u100 100),Z496,Z496⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,(R (R Z7455 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4755,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,Z5797,Z1737,Z1737⟩,⟨(R u49 Z2496 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3703,Z7583,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7631 u128 128),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4807,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨Z2522,(R Z6991 u128 128),Z2522,Z2522⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4027,Z7771,(R (R Z193 u84 84) u100 100)⟩,⟨Z1119,(R Z4981 u100 100),Z1119,Z1119⟩,⟨(R u39 Z2032 39),Z6382,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7215 u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z369,(R Z4212 u15 15),Z369,Z369⟩,⟨Z1354,(R Z5215 u15 15),Z1354,Z1354⟩,⟨Z2217,Z6741,Z2217,Z2217⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7405 u16 16) u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z543,Z4531,Z543,Z543⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6836,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3569,(R (R Z7486 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨Z1838,Z6154,Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z4080,Z7821,Z275⟩,⟨Z1164,Z5042,Z1164,Z1164⟩,⟨(R u45 Z2095 45),(R Z6458 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2902 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4314,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u27 Z1385 27),(R (R Z5258 u15 15) u100 100),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2241,Z6771,Z2241,Z2241⟩,⟨Z3333,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z574,Z4595,Z574,Z574⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5603,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2382,(R Z6855 u128 128),Z2382,Z2382⟩,⟨Z3615,(R Z7510 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R (R Z7686 u88 88) u128 128),(R u1 Z89 1)⟩,⟨(R u20 Z996 20),Z4907,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1948,(R Z6246 u88 88),Z1948,Z1948⟩,⟨(R u113 Z2617 113),(R Z7106 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z294,Z4134,Z294,Z294⟩,⟨Z1203,Z5102,Z1203,Z1203⟩,⟨Z2158,Z6542,Z2158,Z2158⟩,⟨(R u124 Z2988 124),(R Z7332 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,Z4351,Z472,Z472⟩,⟨(R (R Z1460 u84 84) u91 91),Z5420,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2272,(R (R Z6791 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3413,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z605,(R Z4734 u15 15),Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5719,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2459 u16 16),(R Z6877 u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3656,(R Z7551 u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u15 15),Z7736,Z141⟩,⟨(R u29 Z1044 29),Z4952,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z6322 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u62 Z2752 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,⟨Z1310,Z5143,Z1310,Z1310⟩,⟨Z2185,(R Z6625 u128 128),Z2185,Z2185⟩,⟨(R u124 Z3087 124),(R Z7369 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z500,Z4442,Z500,Z500⟩,⟨(R u93 Z1491 93),(R Z5464 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),Z6812,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3510,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3510,Z3510⟩⟩,⟨⟨(R Z695 u16 16),Z4761,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1761 u100 100),(R (R Z5970 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2506 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3712,(R Z7596 u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7636 u88 88),(R u65 Z26 65)⟩,⟨Z883,(R Z4816 u100 100),Z883,Z883⟩,⟨Z1826,Z6078,Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R Z7000 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4050,Z7777,(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z5003,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2039 39),(R Z6401 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2869 120),Z7238,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z376,(R Z4218 u15 15),Z376,Z376⟩,⟨Z1358,(R Z5224 u15 15),Z1358,Z1358⟩,⟨Z2224,Z6751,Z2224,Z2224⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z556,Z4536,Z556,Z556⟩,⟨(R u93 Z1532 93),(R Z5545 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6842,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3575,Z7490,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7658 u88 88),(R u1 Z44 1)⟩,⟨(R u27 Z954 27),(R Z4859 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u109 Z1905 109),Z6182,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z4086,Z282,Z282⟩,⟨Z1171,(R Z5062 u15 15),Z1171,Z1171⟩,⟨(R u109 Z2115 109),(R Z6474 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2942 u125 125),(R (R Z7301 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1416 27),(R Z5263 u15 15),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2246,(R Z6778 u128 128),Z2246,Z2246⟩,⟨Z3341,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z585,Z4600,Z585,Z585⟩,⟨Z1628,(R Z5612 u100 100),Z1628,Z1628⟩,⟨(R u109 Z2409 109),Z6860,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3619,(R Z7521 u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,Z7690,(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z4912,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1954,Z6278,Z1954,Z1954⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7128,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z298,Z4146,Z298,Z298⟩,⟨Z1209,Z5108,Z1209,Z1209⟩,⟨Z2162,Z6570,Z2162,Z2162⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7342 u88 88) u128 128),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z480,Z4399,Z480,Z480⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2280 124),Z6795,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3432,(R (R Z7447 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z614 u80 80),(R Z4741 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2472,Z6891,Z2472,Z2472⟩,⟨Z3677,(R Z7567 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3998,Z7742,(R u20 Z158 20)⟩,⟨(R u93 Z1082 93),Z4957,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),(R (R Z6334 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2764 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4171,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1321,(R Z5152 u100 100),Z1321,Z1321⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R u124 Z3094 124),Z7377,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z504,Z4450,Z504,Z504⟩,⟨(R (R u93 Z1499 93) u125 125),Z5475,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z6819 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3531,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R Z719 u80 80),(R Z4771 u15 15),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u39 Z1770 39),Z5986,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),Z6953,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3718,Z7605,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7642 u88 88) u128 128),(R u65 Z30 65)⟩,⟨Z927,Z4821,Z927,Z927⟩,⟨Z1830,Z6106,Z1830,Z1830⟩,⟨(R u113 Z2549 113),(R Z7021 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,(R Z4054 u15 15),(R Z7786 u128 128),Z255⟩,⟨Z1146,(R Z5012 u100 100),Z1146,Z1146⟩,⟨Z2048,Z6414,Z2048,Z2048⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7249,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z380,(R Z4227 u15 15),Z380,Z380⟩,⟨(R u27 Z1369 27),(R Z5229 u15 15),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2231,Z6758,Z2231,Z2231⟩,⟨Z3318,(R (R Z7415 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u91 91),(R Z4562 u100 100),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5554,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6847 u128 128),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3589,Z7496,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R Z7667 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4869,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1934,Z6210,Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z4095,Z286,Z286⟩,⟨Z1193,(R Z5067 u15 15),Z1193,Z1193⟩,⟨Z2133,(R (R Z6489 u88 88) u128 128),Z2133,Z2133⟩,⟨(R u62 Z2965 62),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),(R (R Z5272 u15 15) u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2253,(R (R Z6782 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3375,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z590 u16 16),Z4651,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5632,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6864,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3637,Z7532,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3888,Z7699,(R u65 Z118 65)⟩,⟨(R u20 Z1004 20),(R Z4923 u15 15),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1963,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z7137,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4151 u100 100),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u20 Z1218 20),(R Z5117 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2171,Z6582,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3031 124) 127),(R Z7352 u128 128),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨(R u29 Z1480 29),Z5436,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2290 u100 100),Z6801,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3451,(R (R Z7451 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4746,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R Z5768 u100 100),Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6932 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3683,(R Z7576 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z163,Z4008,(R Z7747 u128 128),Z163⟩,⟨Z1105,Z4966,Z1105,Z1105⟩,⟨(R u39 Z1998 39),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2776 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z354,(R Z4196 u15 15),Z354,Z354⟩,⟨Z1328,Z5172,Z1328,Z1328⟩,⟨Z2205,Z6722,Z2205,Z2205⟩,⟨(R (R u124 Z3101 124) u128 128),Z7386,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z509,(R Z4515 u100 100),Z509,Z509⟩,⟨(R u29 Z1503 29),Z5494,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R Z6824 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3538,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z767,(R Z4777 u15 15),Z767,Z767⟩,⟨Z1811,Z6006,Z1811,Z1811⟩,⟨(R u113 Z2514 113),(R Z6971 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3724,Z7613,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7622 u128 128),(R u65 Z19 65)⟩,⟨Z776,Z4802,Z776,Z776⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z6983,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4016,Z7757,(R (R Z190 u84 84) u100 100)⟩,⟨Z1116,Z4973,Z1116,Z1116⟩,⟨(R u39 Z2003 39),Z6366,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2817 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z363,(R Z4203 u15 15),Z363,Z363⟩,⟨Z1347,(R Z5211 u15 15),Z1347,Z1347⟩,⟨Z2213,(R Z6736 u88 88),Z2213,Z2213⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7401 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u27 Z522 27),Z4527,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1508 29),(R Z5532 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6831,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3563,(R (R Z7480 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7649 u88 88),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),Z4832,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1835,Z6126,Z1835,Z1835⟩,⟨(R u113 Z2554 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z4077,Z7803,Z265⟩,⟨Z1154,Z5024,Z1154,Z1154⟩,⟨(R (R Z2078 u100 100) u103 103),Z6438,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2893,Z7267,Z2893,Z2893⟩⟩,⟨⟨(R Z401 u80 80),(R Z4234 u15 15),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 Z1382 27),(R Z5240 u15 15),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2238,Z6768,Z2238,Z2238⟩,⟨Z3325,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z568,(R Z4571 u100 100),Z568,Z568⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5599,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2362 109),Z6852,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3596,(R Z7505 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7675 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z4889,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1945,Z6241,Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R Z7095 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,(R Z4122 u15 15),Z291,Z291⟩,⟨(R Z1198 u88 88),Z5095,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z6518,Z2152,Z2152⟩,⟨Z2982,(R Z7319 u128 128),Z2982,Z2982⟩⟩,⟨⟨Z466,Z4347,Z466,Z466⟩,⟨(R u124 Z1452 124),(R Z5293 u15 15),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2268 u60 60),(R (R Z6787 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3397,(R (R Z7438 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5711 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2456,Z6872,Z2456,Z2456⟩,⟨Z3647,Z7548,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,Z7733,(R u65 Z129 65)⟩,⟨(R u20 Z1009 20),(R Z4930 u15 15),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1972,(R (R Z6313 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u62 Z2743 62),(R Z7151 u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,⟨(R u93 Z1287 93),Z5139,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6610,Z2182,Z2182⟩,⟨(R u124 Z3081 124),Z7362,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z497,(R Z4432 u100 100),Z497,Z497⟩,⟨(R u93 Z1487 93),Z5457,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z6808,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3458,(R (R Z7456 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3707,Z7585,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7633 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,Z6066,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6992,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4028,Z7773,(R u1 Z195 1)⟩,⟨Z1120,Z4982,Z1120,Z1120⟩,⟨(R u39 Z2034 39),Z6386,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u127 Z2828 127),(R Z7227 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z372,(R (R Z4214 u15 15) u100 100),Z372,Z372⟩,⟨Z1355,(R Z5216 u15 15),Z1355,Z1355⟩,⟨Z2219,Z6742,Z2219,Z2219⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7406 u16 16) u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z545,Z4532,Z545,Z545⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6839,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3570,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z7654 u88 88),(R u1 Z40 1)⟩,⟨(R u27 (R u20 Z941 20) 27),Z4852,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1840,Z6162,Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,(R Z4082 u100 100),Z7823,Z276⟩,⟨Z1167,(R Z5058 u15 15),Z1167,Z1167⟩,⟨(R u45 Z2096 45),(R Z6462 u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4318,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,(R Z5259 u15 15),Z1413,Z1413⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨Z3335,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨Z1606,(R Z5608 u100 100),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6856,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3616,(R (R Z7511 u88 88) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R (R Z7687 u88 88) u128 128),(R u1 Z90 1)⟩,⟨(R u20 Z997 20),Z4908,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1949,Z6258,Z1949,Z1949⟩,⟨Z2628,(R Z7107 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z295,Z4135,Z295,Z295⟩,⟨Z1204,Z5104,Z1204,Z1204⟩,⟨Z2159,Z6546,Z2159,Z2159⟩,⟨Z2992,(R Z7334 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z475,Z4352,Z475,Z475⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2274 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3417,(R (R Z7444 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z611,Z4736,Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2460 u16 16),(R Z6880 u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3671,Z7552,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3990,Z7738,(R u20 Z149 20)⟩,⟨(R u93 Z1070 93),Z4953,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R (R Z6326 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u62 Z2754 62),Z7175,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z347,Z4168,Z347,Z347⟩,⟨Z1315,(R Z5148 u100 100),Z1315,Z1315⟩,⟨Z2186,Z6630,Z2186,Z2186⟩,⟨(R u124 Z3088 124),Z7371,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z501,Z4443,Z501,Z501⟩,⟨(R u93 Z1493 93),(R Z5466 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3527,(R (R Z7462 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z696,Z4762,Z696,Z696⟩,⟨(R Z1762 u100 100),Z5974,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2507 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3713,Z7597,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7637 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z894 20),Z4817,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1827,Z6082,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z7002,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R Z7781 u128 128),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),Z5005,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z6402 u88 88),Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7239,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4219 u15 15),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1359,(R (R Z5225 u15 15) u100 100),Z1359,Z1359⟩,⟨Z2225,Z6754,Z2225,Z2225⟩,⟨(R u62 Z3280 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4553 u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1534 93),(R Z5546 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6843,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3577,Z7492,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R (R Z7659 u88 88) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4861 u100 100),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u109 Z1906 109),Z6198,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z4087,Z283,Z283⟩,⟨Z1172,(R (R Z5063 u15 15) u100 100),Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R Z6478 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R (R Z7302 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R Z4331 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R u20 Z1418 20) 27),(R (R Z5268 u15 15) u100 100),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨Z2247,(R (R Z6779 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3351,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z586 u16 16),Z4602,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1629 u16 16),Z5618,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6861,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3620,Z7522,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z7691,(R u65 Z115 65)⟩,⟨(R u20 Z1001 20),Z4915,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1957,(R Z6289 u128 128),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z7129,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z299,Z4147,Z299,Z299⟩,⟨(R u20 Z1212 20),Z5109,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2164,Z6573,Z2164,Z2164⟩,⟨(R u127 (R u124 Z3026 124) 127),Z7344,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z481,Z4402,Z481,Z481⟩,⟨(R u29 Z1475 29),Z5432,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2281,Z6797,Z2281,Z2281⟩,⟨Z3433,(R (R Z7448 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z615,Z4742,Z615,Z615⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5754 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2482 u128 128),Z6892,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3679,(R Z7571 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z159,Z3999,Z7743,Z159⟩,⟨(R u93 Z1083 93),Z4959,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1987 39),(R (R Z6337 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2770,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z351 u103 103),Z4172,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨Z2197,(R (R Z6716 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3098 124),Z7378,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z506,Z4451,Z506,Z506⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z6820 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3533,(R (R Z7468 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z720 u80 80),(R Z4773 u15 15),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1782 39),Z5990,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2511 113),Z6956,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,Z7607,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R Z7643 u88 88),(R u65 Z31 65)⟩,⟨Z928,Z4827,Z928,Z928⟩,⟨Z1831,(R (R Z6110 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,(R Z4055 u15 15),(R Z7795 u128 128),Z256⟩,⟨(R Z1147 u88 88),(R Z5014 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2070 120),Z6418,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7257,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,(R Z4228 u15 15),Z383,Z383⟩,⟨(R u27 Z1370 27),(R Z5230 u15 15),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2232,Z6759,Z2232,Z2232⟩,⟨Z3319,(R (R Z7417 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z563 u91 91),(R Z4563 u100 100),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1555 29),Z5566,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6848,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3591,Z7498,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R Z7668 u88 88),(R u65 Z65 65)⟩,⟨(R Z988 u91 91),Z4870,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1936,Z6222,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,⟨Z1194,(R Z5068 u15 15),Z1194,Z1194⟩,⟨Z2136,Z6494,Z2136,Z2136⟩,⟨Z2966,(R Z7308 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1425,(R Z5278 u15 15),Z1425,Z1425⟩,⟨Z2255,(R (R Z6783 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3384,(R (R Z7434 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z591 u16 16),Z4652,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5633,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6866,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3639,Z7533,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3934 u100 100),(R Z7704 u128 128),(R u65 Z125 65)⟩,⟨(R u20 Z1005 20),(R Z4924 u15 15),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1965,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z7138,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4152 u100 100),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1254,Z5118,Z1254,Z1254⟩,⟨Z2175,Z6586,Z2175,Z2175⟩,⟨(R u124 Z3033 124),Z7354,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z489,Z4427,Z489,Z489⟩,⟨(R (R u29 Z1483 29) u61 61),Z5437,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3452,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4751 u15 15),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1734,(R Z5769 u100 100),Z1734,Z1734⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6933 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3684,(R (R Z7577 u88 88) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z172,(R Z4010 u100 100),Z7748,Z172⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨(R u39 Z1999 39),Z6350,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2785 u126 126),(R (R Z7194 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z356,(R Z4198 u15 15),Z356,Z356⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨Z2209,Z6724,Z2209,Z2209⟩,⟨(R u124 Z3102 124),(R Z7394 u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z510,(R Z4516 u100 100),Z510,Z510⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5510,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),(R Z6826 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3539,(R (R Z7474 u16 16) u80 80),Z3539,Z3539⟩⟩,⟨⟨(R Z771 u80 80),(R Z4778 u15 15),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6014,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2515 113),(R Z6975 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3726,Z7614,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32075 ok32075)
