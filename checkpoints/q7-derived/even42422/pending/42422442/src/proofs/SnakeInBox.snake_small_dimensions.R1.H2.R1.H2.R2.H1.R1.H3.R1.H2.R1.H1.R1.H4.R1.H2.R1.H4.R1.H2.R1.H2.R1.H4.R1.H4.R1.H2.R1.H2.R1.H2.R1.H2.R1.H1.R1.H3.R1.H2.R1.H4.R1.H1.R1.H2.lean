import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s26709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9371954879332323426328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 8781289765007005958152) (lf 14430036103) (lf 14430036103)) (lf 1080992019110461640)) (node (node (lf 4899086345) (lf 1080943082922598416) (lf 4899086345) (lf 4899086345)) (node (lf 12953444525) (lf 1080987063388209180) (lf 12953444525) (lf 12953444525)) (node (lf 16040648847) (lf 6051207674188580175886) (lf 16040648847) (lf 16040648847)) (lf 16175194345)) (node (node (lf 1140957193) (lf 918839888039215168) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 9371846814931498893376) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 7305658340891777351716) (lf 5973401685) (lf 5973401685)) (lf 140753864851676)) (node (node (lf 48929945329673) (lf 8264952072126085890064) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 1062934734143586324) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 1153040263003439142) (lf 141302345490649) (lf 141302345490649)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 918829986595848220) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1044936277746974728) (lf 110514274869385) (lf 110514274869385)) (lf 62129722466349)) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 1062977064938602510) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1108019665060905138)) (node (node (lf 7748434236364146507923) (lf 963882476215304259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 918844280784126024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 9076626836764408348708) (lf 123159866687688) (lf 123159866687688)) (lf 1153061708849987774)) (node (node (lf 972861642219094152) (lf 8265042144118633463824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1040447) (lf 828753601303609382) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 1071984267011932216) (lf 1876131) (lf 1876131)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 900819985864507420) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 8707502790911056789516) (lf 1679563) (lf 1679563)) (lf 1957999)) (node (node (lf 81000834017453136398098436) (lf 112163272884252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 93091568025198314593337380) (lf 8855446057362144362542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 1044953870738587668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 113039213249465437307715638)) (node (node (lf 83572884127876) (lf 1144037461594194016) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107974297) (lf 9371954913417183887446) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 972867685371740196) (lf 1826971) (lf 1826971)) (lf 3227907)) (node (node (lf 794649) (lf 783709901133414424) (lf 794649) (lf 794649)) (node (lf 1153027620231151800) (lf 1062957274601717828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 972886377069412422) (lf 6778560549) (lf 6778560549)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 963880277192015900) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114897932) (lf 7231952416195958210572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943791)) (node (node (lf 3154239499) (lf 819750800632234030) (lf 3154239499) (lf 3154239499)) (node (lf 134702322458773) (lf 7379562420672666271798) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 9076536757075279380502) (lf 119311441748119) (lf 119311441748119)) (lf 206716105818200)) (node (node (lf 963853893275631750) (lf 864770297587531792) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 738667312957390860) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 8781713118765142343716) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 1351717) (lf 7896017195049270280216) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 17181769883) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1071986469256413292) (lf 6912794663) (lf 6912794663)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 864785690750451740) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 8707529810309797806088) (lf 48933166964805) (lf 48933166964805)) (lf 7449976939)) (node (node (lf 110510650499207) (lf 83567380234264) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174817455) (lf 8264952087519248678956) (lf 16174817455) (lf 16174817455)) (node (lf 130855441318030) (lf 7305649321597894688782) (lf 130855441318030) (lf 130855441318030)) (lf 17248952557)) (node (node (lf 79724190736521) (lf 107215269298240) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 8855355995265201438784) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8707610890496253411364) (lf 53332287332425) (lf 53332287332425)) (lf 134156258083004)) (node (node (lf 48932092846089) (lf 8264961079325340647440) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548469) (lf 1062934734277804054) (lf 1548469) (lf 1548469)) (node (lf 140752589668572) (lf 9076861025044543668262) (lf 140752589668572) (lf 140752589668572)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 1080959575597105180) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906181) (lf 1044943974328483848) (lf 128107668906181) (lf 128107668906181)) (lf 132507057873101)) (node (node (lf 11476787339) (lf 95662008287260) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 6789140490831622602772) (lf 7718215763) (lf 7718215763)) (lf 7852564533)) (node (node (lf 29139004497941) (lf 117653516222531) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 8265105225299742343240) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 7969876235535350530084) (lf 778333) (lf 778333)) (lf 17249067233)) (node (node (lf 1269907) (lf 7896125277042280857616) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 127554490163238) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9003074058645175894072) (lf 1892515) (lf 1892515)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 15906218155) (lf 1008906378532012060) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 6125057699778824273932) (lf 1663115) (lf 1663115)) (lf 69826438324271)) (node (node (lf 95117487743109) (lf 117653516083228) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 7527136372163099492404) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 9076861015148939018260) (lf 48934106587207) (lf 48934106587207)) (lf 140204310323383)) (node (node (lf 98966248267908) (lf 684626310076760080) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717040857240) (lf 698139315229851656) (lf 101717040857240) (lf 101717040857240)) (node (lf 999920077649821850) (lf 1098968476817162276) (lf 999920077649821850) (lf 999920077649821850)) (lf 3482023)) (node (node (lf 4362313753) (lf 900803493189877784) (lf 4362313753) (lf 4362313753)) (node (lf 680003) (lf 1062958374113345606) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1108013064970485830) (lf 15638241445) (lf 15638241445)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 112155823800348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 8781478918390379118604) (lf 121509793800333) (lf 121509793800333)) (lf 17114718383)) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 9371810780636921724982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9076626829067826954262) (lf 119311441649815) (lf 119311441649815)) (lf 206716105588792)) (node (node (lf 963870385950048390) (lf 963849490866077712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 85221547048972) (lf 1564827) (lf 1564827)) (node (lf 1040479) (lf 1153052357497307172) (lf 1040479) (lf 1040479)) (lf 3277079)) (node (node (lf 125906229502117) (lf 7527136356769936703512) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1108015261108060268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1108016365787070574) (lf 15638257831) (lf 15638257831)) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 963864884028997660) (lf 3825524773) (lf 3825524773)) (node (lf 48933166964745) (lf 1044925282630533128) (lf 48933166964745) (lf 48933166964745)) (lf 16040943819)) (node (node (lf 110511187370117) (lf 864780748853870616) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174653585) (lf 7896071249239915102252) (lf 16174653585) (lf 16174653585)) (node (lf 53331750395977) (lf 8781388847497343172622) (lf 53331750395977) (lf 53331750395977)) (lf 7986913395)) (node (node (lf 79724123619464) (lf 1008911876090257472) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 1080969471202066496) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 7231952429390097743908) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902398014)) (node (node (lf 101715094462601) (lf 7527136352371890192400) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 747687706351681572) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 1153029269094957112) (lf 876645) (lf 876645)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 900818886352863260) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 1153040260990173192) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057823949)) (node (node (lf 42333143932939) (lf 107214597963804) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308920467) (lf 8265006131814288850990) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 7969732111551181389844) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 134706416615604)) (node (node (lf 46731190509573) (lf 139646433132611) (lf 46731190509573) (lf 46731190509573)) (node (lf 466999) (lf 9372026963314640552008) (lf 466999) (lf 466999)) (node (lf 1007699) (lf 9002893903664964468772) (lf 1007699) (lf 1007699)) (lf 141304358772929)) (node (node (lf 188431) (lf 1080943082922999824) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 882806692436803640) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 127556502814788) (lf 1990851) (lf 1990851)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 12684992653) (lf 918839882200645660) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710789) (lf 738667310071709708) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735787)) (node (node (lf 774698310208405636) (lf 123158389325852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 8855301945472603127860) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 6789140491931134230550) (lf 65426915254295) (lf 65426915254295)) (lf 1144050111280365750)) (node (node (lf 5838921751) (lf 684626313834856464) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 828747552714588168) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 8707836070477622345764) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 10625756967207180632080) (lf 1008889885857382424) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1728707) (lf 127557845606488) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 134155988795472) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 79169333723152) (lf 13355901063) (lf 13355901063)) (node (lf 12819226791) (lf 1144026463994478620) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 1153040261258608652) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 202317723713644)) (node (node (lf 783705509597364358) (lf 1008905279020490804) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 8265105215404137693238) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 1044953870872805398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007723)) (node (node (lf 48929945346069) (lf 7379472327789397770256) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295240175770) (lf 747682759824424974) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 8707691956389057855526) (lf 1827031) (lf 1827031)) (lf 3473693)) (node (node (lf 1026919682631049378) (lf 8855301930079440338968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504451858498) (lf 5239505895649074839560) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 9076897092324469669996) (lf 16577781959) (lf 16577781959)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 162731479318564) (lf 810743593928343580) (lf 162731479318564) (lf 162731479318564)) (node (lf 12101460473106039095364) (lf 8707610875103090622472) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 62129722712141)) (node (node (lf 900803497552822404) (lf 83568521404440) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131953073684624) (lf 8855337969871575646252) (lf 131953073684624) (lf 131953073684624)) (node (lf 62127843418129) (lf 1044926382544830478) (lf 62127843418129) (lf 62127843418129)) (lf 16443662515)) (node (node (lf 10134659219) (lf 1144019866924638272) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9371909865326282195008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1044936279626022948) (lf 123709622509769) (lf 123709622509769)) (lf 141304358953183)) (node (node (lf 119307280490633) (lf 8855301925681393827856) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 127554355945508) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1071957873766563896) (lf 1892581) (lf 1892581)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1008905279020367900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 140753058725896) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676909)) (node (node (lf 42334217805837) (lf 107215269134364) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 8855337970971087274030) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1044936278552281108) (lf 64327135043605) (lf 64327135043605)) (lf 8523800663)) (node (node (lf 83418980840616371656237060) (lf 1080987063388209187) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 9371954907919625748556) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 1044943976207532068) (lf 1810635) (lf 1810635)) (lf 141303419248833)) (node (node (lf 532509) (lf 8855446040869469945872) (lf 532509) (lf 532509)) (node (lf 17248559295) (lf 1062950677531951160) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 1071984267817238596) (lf 7852630117) (lf 7852630117)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 1080969471201902620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 8781388846397831544844) (lf 59928820162573) (lf 59928820162573)) (lf 17114734831)) (node (node (lf 918828891447050372) (lf 139646432993308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 918833285667848244) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 7969732112650693017622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913369)) (node (node (lf 100615582834823) (lf 774698303697944592) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 1062934733338279944) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1071984265669754916) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 1351843) (lf 8264916047727113371672) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 129757942603884) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 1108013066178445400) (lf 7449927751) (lf 7449927751)) (lf 3260741))) (node (node (node (lf 1140924423) (lf 864780748316999696) (lf 1140924423) (lf 1140924423)) (node (lf 16040583343) (lf 139646433132572) (lf 16040583343) (lf 16040583343)) (node (lf 16040681671) (lf 140753058758668) (lf 16040681671) (lf 16040681671)) (lf 132507192107241)) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 900825484228100160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9076861016248450646038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248919773)) (node (node (lf 48929945346057) (lf 8264925050528321617936) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575901) (lf 698140415546802196) (lf 4362575901) (lf 4362575901)) (node (lf 6510321753) (lf 1044942876830105638) (lf 6510321753) (lf 6510321753)) (lf 3440927)) (node (node (lf 1368103) (lf 963853888913047576) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1044912088490803208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132506789404873) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 783720896249823260) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 6789068426640514777096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108541542600)) (node (node (lf 4899151881) (lf 1080953530431176720) (lf 4899151881) (lf 4899151881)) (node (lf 11745468561) (lf 1144037459110920220) (lf 11745468561) (lf 11745468561)) (node (lf 16040845455) (lf 6125057700878335901710) (lf 16040845455) (lf 16040845455)) (lf 17248952559)) (node (node (lf 44531361882121) (lf 918841539252813888) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 918839882737614912) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 747687703466000420) (lf 6510288983) (lf 6510288983)) (lf 140753864851644)) (node (node (lf 3825410057) (lf 7379517363785671557136) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 738672810515529750) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1062977066549215270) (lf 141302345474265) (lf 141302345474265)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 95663149137948) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 8707691939896383438856) (lf 128107668906183) (lf 128107668906183)) (lf 13429734148749317144620)) (node (node (lf 9597722763) (lf 1080947480969371672) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 9371954890327439704108) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078722576) (lf 9076861011850404134926) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2007157)) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8265060189303468556360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687640) (lf 1153022670682914852) (lf 123159866687640) (lf 123159866687640)) (lf 1153061708313116862)) (node (node (lf 972878684850667668) (lf 8855337954478412857360) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 828753599156125734) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 1099005864776204344) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 918834384642424860) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 6051198665889813790732) (lf 15772262603) (lf 15772262603)) (lf 62129856929839)) (node (node (lf 95117487743115) (lf 10939432988) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 9371954891426951331886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1062977065341255700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310421719)) (node (node (lf 98966248267922) (lf 1144037459110920259) (lf 98966248267922) (lf 98966248267922)) (node (lf 106115288719513) (lf 9372026976508780085344) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 127554355331108) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 532497) (lf 810731499300290584) (lf 532497) (lf 532497)) (node (lf 565315) (lf 1107993270875504708) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 127556637032518) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1008916274136809500) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 828739302619283468) (lf 130305886871749) (lf 130305886871749)) (lf 17114718439)) (node (node (lf 3154239495) (lf 864786796906020910) (lf 3154239495) (lf 3154239495)) (node (lf 6936804533563976614036) (lf 7896071254737473241142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1153011674626949142) (lf 122610110881991) (lf 122610110881991)) (lf 206716105818168)) (node (node (lf 963870386017198226) (lf 900799095143366672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 9003074047650059616292) (lf 794719) (lf 794719)) (lf 3195157)) (node (node (lf 3557138469) (lf 8264952076524132401176) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 17181769851) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1099008067020685420) (lf 16040927463) (lf 16040927463)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 900814488306286620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1044917586049024008) (lf 40136939708425) (lf 40136939708425)) (lf 109412288176133265261412394)) (node (node (lf 110511187370119) (lf 107212584484888) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174669969) (lf 8264961094718503436332) (lf 16174669969) (lf 16174669969)) (node (lf 130856783528078) (lf 738668409583337486) (lf 130856783528078) (lf 130856783528078)) (lf 17248952553)) (node (node (lf 9731956877) (lf 963875879145463872) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 9371864829330008408128) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 9002758795676143108132) (lf 6510288981) (lf 6510288981)) (lf 2089087)) (node (node (lf 84122774184073) (lf 8855256889685120040976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548461) (lf 140747891458070) (lf 1548461) (lf 1548461)) (node (lf 140752589668568) (lf 882806687403638840) (lf 140752589668568) (lf 140752589668568)) (lf 3375401))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1144009971319816220) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 127552476282888) (lf 119310502109321) (lf 119310502109321)) (lf 15906726093)) (node (node (lf 7453250302387237781643) (lf 98966985670684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7379562416274619760686) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 7231862348601457147924) (lf 16309215443) (lf 16309215443)) (lf 7852433461)) (node (node (lf 46731190542357) (lf 123151745450051) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 8855401035659521736776) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1044942876695887908) (lf 761939) (lf 761939)) (lf 17249067201)) (node (node (lf 1269899) (lf 8265060158517142978576) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 1062940781927301158) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 9076861034940148318264) (lf 1990891) (lf 1990891)) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3309943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992677) (lf 1080963973643681820) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 6789140486433576091660) (lf 1679437) (lf 1679437)) (lf 69826438291503)) (node (node (lf 112709673787525) (lf 117660831105052) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 864790090139303988) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 1153051256911921172) (lf 52232775721031) (lf 52232775721031)) (lf 140204310192311)) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 698140414741495816) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 1107975676206120996) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 4362313745) (lf 918817891967795224) (lf 4362313745) (lf 4362313745)) (node (lf 1614019) (lf 140750776918086) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9076861042636729712710) (lf 16443613413) (lf 16443613413)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 963882476215304220) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 9076626823570268815372) (lf 130305886822541) (lf 130305886822541)) (lf 9372026984762366017710)) (node (node (lf 11745239183) (lf 819754099167117364) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 8855337975369133785142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1044942875756363798) (lf 135804250415255) (lf 135804250415255)) (lf 206715971371064)) (node (node (lf 1253401) (lf 1008885487810871312) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 127553751842828) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1153056755543883812) (lf 15101321431) (lf 15101321431)) (lf 3375389)) (node (node (lf 125905692565637) (lf 864774696976515096) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 1099009161364930670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 140753462165614) (lf 16577847527) (lf 16577847527)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 1008900880973791260) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 8707601867903835865096) (lf 48933703852101) (lf 48933703852101)) (lf 16040943787)) (node (node (lf 110511187435657) (lf 864774695835664408) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174817425) (lf 8265006130714777223212) (lf 16174817425) (lf 16174817425)) (node (lf 62127843418185) (lf 9002749776382260445198) (lf 62127843418185) (lf 62127843418185)) (lf 111830139851395719213236274)) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 1144019866924777536) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288921) (lf 7305739405685070168100) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 119307280507017) (lf 864770298930003984) (lf 119307280507017) (lf 119307280507017)) (node (lf 532543) (lf 828752501791981604) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1044943977549709368) (lf 942181) (lf 942181)) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 918833285130780700) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 1062977064535949320) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175177933)) (node (node (lf 24740957921293) (lf 105557411520540) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 8855301942174068244526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1044925283435839508) (lf 64327403610181) (lf 64327403610181)) (lf 2023543)) (node (node (lf 46732801187861) (lf 1008923977362178134) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 1008918473160163404) (lf 4362543157) (lf 4362543157)) (node (lf 12765696389844770111562) (lf 9076680879959936892964) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17248952545)) (node (node (lf 1288081174635397134) (lf 8265105194513416765456) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362575929) (lf 101165472284728) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 140750642348100) (lf 1990819) (lf 1990819)) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 105558753935388) (lf 15906349229) (lf 15906349229)) (node (lf 51132727140421) (lf 7969732107153134878732) (lf 51132727140421) (lf 51132727140421)) (lf 16175194347)) (node (node (lf 918813498284261508) (lf 131952334995484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 9371810779537410097204) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 7231862349700968775702) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280234678)) (node (node (lf 84023517546404981246148614) (lf 7895891089861657165840) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 85221278613512) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9002983975657512042532) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 303139) (lf 1080947480969052184) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1062968269717995608) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 135255500439632) (lf 16443547813) (lf 16443547813)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 107212047613968) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 117653516222492) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464460) (lf 1062977064804384780) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1657386792662171728)) (node (node (lf 1187857) (lf 1008913530995081268) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1153040261929697302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248985325)) (node (node (lf 1677910025) (lf 8264916043329066860560) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 828747553117241358) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 8781478932684030279718) (lf 17114587351) (lf 17114587351)) (lf 3490077)) (node (node (lf 1026915284114751620) (lf 9371810764144247308312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664485213765386246) (lf 6051162634893771505672) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 1153055660864077932) (lf 16577781927) (lf 16577781927)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1333096278577676296) (lf 819750793317302300) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12101460473106039078920) (lf 7231952413996934955016) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 62129722712109)) (node (node (lf 900803498022609030) (lf 963853888912908312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131954281660560) (lf 8265060173910305767468) (lf 131954281660560) (lf 131954281660560)) (node (lf 62128917192777) (lf 8781397854696597929998) (lf 62128917192777) (lf 62128917192777)) (lf 16577880275)) (node (node (lf 14161191059) (lf 1144021520621748288) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8855446067257749012544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509721) (lf 8707691955289546227748) (lf 123709622509721) (lf 123709622509721)) (lf 141304358887615)) (node (node (lf 119309428007061) (lf 9371810759746200797200) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341879) (lf 1062939682415673380) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1107986671322398776) (lf 1925349) (lf 1925349)) (lf 3408175))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 1080962874132037660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 9076861008551869251592) (lf 1663051) (lf 1663051)) (lf 130307497500845)) (node (node (lf 80999653353768227677749252) (lf 109955995164700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 8265060175009817395246) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 8707691946493453205524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800631)) (node (node (lf 99516071190675) (lf 1080987066810892384) (lf 99516071190675) (lf 99516071190675)) (node (lf 532537) (lf 1080987063388209236) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 9002902910864219226148) (lf 1810587) (lf 1810587)) (lf 1157564758318907584)) (node (node (lf 794653) (lf 9371954874934276915216) (lf 794653) (lf 794653)) (node (lf 12953559225) (lf 1071957876786708536) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 1108013064836268100) (lf 7315693637) (lf 7315693637)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 1144019866924613660) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9076536751577721241612) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735727)) (node (node (lf 918828891648401540) (lf 139651063988252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 8265060178308352278580) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1044925283570057238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986913337)) (node (node (lf 118207768879239) (lf 783705503086903312) (lf 118207768879239) (lf 118207768879239)) (node (lf 11585104751533025017898) (lf 1098963530357309448) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843421) (lf 1099005863434027044) (lf 1843421) (lf 1843421)) (lf 3260685)) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 130857454231662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 140753059381336) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 1140924421) (lf 1008895936393117712) (lf 1140924421) (lf 1140924421)) (node (lf 16040452239) (lf 1008923970718318620) (lf 16040452239) (lf 16040452239)) (node (lf 13624729743) (lf 9076861010750892507148) (lf 13624729743) (lf 13624729743)) (lf 141303419363565)) (node (node (lf 1140973577) (lf 900825489529700416) (lf 1140973577) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 7896107289032050409536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1153052356557783062) (lf 1777753) (lf 1777753)) (lf 17248919741)) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 828747553519894548) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 127554489548838) (lf 6510321745) (lf 6510321745)) (lf 3490079)) (node (node (lf 3691372583) (lf 1008889885857841176) (lf 3691372583) (lf 3691372583)) (node (lf 14430052551) (lf 8707493781512778776584) (lf 14430052551) (lf 14430052551)) (lf 132506789388489) (lf 3375445))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 810742494416699420) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7969660047360073564168) (lf 1646665) (lf 1646665)) (lf 131957033582792)) (node (node (lf 79791760533807327459983364) (lf 1144003925214478352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174669997) (lf 1144046255204073500) (lf 16174669997) (lf 16174669997)) (node (lf 130856783528134) (lf 6789140487533087719438) (lf 130856783528134) (lf 130856783528134)) (lf 141303419347177)) (node (node (lf 5435957261) (lf 105564055699520) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 7896125303430559924288) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 7969741127546529169444) (lf 5973401673) (lf 5973401673)) (lf 140753864720572)) (node (node (lf 5972893705) (lf 7527091316375616405520) (lf 5972893705) (lf 5972893705)) (node (lf 1581245) (lf 828747553654112278) (lf 1581245) (lf 1581245)) (node (lf 123709958095064) (lf 1108013062823002150) (lf 123709958095064) (lf 123709958095064)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 963865983540641820) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125705) (lf 9076626821371245559816) (lf 119310502125705) (lf 119310502125705)) (lf 110016382146554406048989228)) (node (node (lf 11476770955) (lf 1143997876692082712) (lf 11476770955) (lf 11476770955)) (node (lf 7717969971) (lf 7084360467899201519662) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 1153052356020912142) (lf 1728595) (lf 1728595)) (lf 7852679253)) (node (node (lf 29139004465171) (lf 1144026463994478659) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1008916274136907848) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 7305793448880598712356) (lf 119311374549144) (lf 119311374549144)) (lf 1148553160883421374)) (node (node (lf 972878684850667656) (lf 9371846788543219826704) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 91269867634726) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1108013064030961720) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 100061195714588) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 1044916486805815308) (lf 13758980235) (lf 13758980235)) (lf 62129856897071)) (node (node (lf 112709673787531) (lf 5637693468) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568007182266614972436) (lf 8264961099116549947444) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400518164) (lf 1108013061615042580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204310421687)) (node (node (lf 810731505810817156) (lf 1144037463741677664) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 698134917183275016) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1062939679261327396) (lf 1728667) (lf 1728667)) (lf 3326211)) (node (node (lf 794641) (lf 819738698689249304) (lf 794641) (lf 794641)) (node (lf 581699) (lf 140750642700356) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1044953874094030918) (lf 16443580645) (lf 16443580645)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 1080973869248479260) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 1044936278015410188) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452463)) (node (node (lf 9961448974183116652550) (lf 1008901984982138926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 8265006136212335362102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1044926383081701398) (lf 122610110881943) (lf 122610110881943)) (lf 1693418338862694456)) (node (node (lf 7896026202252887867526) (lf 918813493921284112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 828747552983023628) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 9076861023945032040484) (lf 8523604055) (lf 8523604055)) (lf 3277077)) (node (node (lf 88255274414894044026257412) (lf 8264961083723387158552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878649893058) (lf 1071986464089030764) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 1108015266275442796) (lf 16577798375) (lf 16577798375)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 918828887084204060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 6789140484234552836104) (lf 48933703852103) (lf 48933703852103)) (lf 16040960235)) (node (node (lf 84122371432581) (lf 810731500307120152) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953428113) (lf 7379562415175108132908) (lf 12953428113) (lf 12953428113)) (node (lf 130856783495310) (lf 7969732108252646506510) (lf 130856783495310) (lf 130856783495310)) (lf 1153054011731837160)) (node (node (lf 9731956873) (lf 963877535526600768) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 963875879145603136) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 9076545771971115532324) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902529118)) (node (node (lf 101715094462613) (lf 9371765723749927010320) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 140747555692566) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 1044942878038065208) (lf 140752589652184) (lf 140752589652184)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 819754091852234780) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1062924286098538504) (lf 128106595131529) (lf 128106595131529)) (lf 15906726061)) (node (node (lf 1155085) (lf 98960543219740) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 864786791604420654) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7305649324896429572116) (lf 14430134419) (lf 14430134419)) (lf 16443662517)) (node (node (lf 46732801155093) (lf 123158389325908) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 8855446071655795523656) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 8707745998485074772004) (lf 761931) (lf 761931)) (lf 141304358904033)) (node (node (lf 1946329101) (lf 9371864802941729341456) (lf 1946329101) (lf 1946329101)) (node (lf 17114325167) (lf 1071947981182058534) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1153051259327840312) (lf 1925315) (lf 1925315)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 1144014369366392860) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921925) (lf 7231862344203410636812) (lf 44535388921925) (lf 44535388921925)) (lf 13503584177088541573222)) (node (node (lf 112711552868493) (lf 123156241842204) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025331) (lf 7896071253637961613364) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1153052356423565332) (lf 65426915254343) (lf 65426915254343)) (lf 135805189939383)) (node (node (lf 3691192343) (lf 7084234350616960499728) (lf 3691192343) (lf 3691192343)) (node (lf 105565532881048) (lf 738675560167014408) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 140748494864420) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 4362280977) (lf 83568521084952) (lf 4362280977) (lf 4362280977)) (node (lf 1630403) (lf 15570526288) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 127557845057616) (lf 15906676933) (lf 15906676933)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 734170311808974864) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1008918473160097820) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464516) (lf 1044942875085275148) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1974385)) (node (node (lf 11745222795) (lf 864790095440904244) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 8265060179407863906358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1044943975268007958) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 1677910037) (lf 1080943082922541072) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 1062934733606715404) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 828753596270444582) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 125906229436549) (lf 7896071238244798824472) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 1108016360619688046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 140753999036534) (lf 16040911047) (lf 16040911047)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 1080958476085461020) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 747672310303211528) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458493610)) (node (node (lf 684626317392527492) (lf 878307490654584856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105564794618000) (lf 9371810775139363586092) (lf 105564794618000) (lf 105564794618000)) (node (lf 44535388905489) (lf 9076536752677232869390) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691)) (node (node (lf 1543675923) (lf 1080969474624847936) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8265105220901695832128) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 828752496758816804) (lf 5973286937) (lf 5973286937)) (lf 115457101795695841518534718)) (node (node (lf 119309428007063) (lf 7896071233846752313360) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523358271) (lf 90170356006948) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 127555697508408) (lf 827459) (lf 827459)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 98961684070428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1071984263790706696) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175177901)) (node (node (lf 42333143965709) (lf 105564055535644) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 9371810776238875213870) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1044926382947483668) (lf 48933972254741) (lf 48933972254741)) (lf 7986896983)) (node (node (lf 83417800140907063963435012) (lf 1080981565829988419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 8265105227498765598796) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 891802891542118436) (lf 1827037) (lf 1827037)) (lf 17248952513)) (node (node (lf 237593) (lf 8855401004873196158992) (lf 237593) (lf 237593)) (node (lf 1441187619047702584) (lf 127555698122808) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1044953873959813188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 963875879145439260) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 1044925282898968588) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735783)) (node (node (lf 7527046280383705464964) (lf 131948912074780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 8265042163909842763828) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 7305649325995941199894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1112522164304265398)) (node (node (lf 100615582834835) (lf 8264825971336519286800) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 972862740790706184) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1153040262869221412) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 319523) (lf 1143997876691763224) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1071975468972752984) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 17181769808) (lf 15369543845) (lf 15369543845)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 783715955024183312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 123151745450012) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 1071984264059142156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 202317723713616)) (node (node (lf 9346855575561) (lf 864791194952532022) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 9371954895824997842998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 1062977065475473430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248985309)) (node (node (lf 5972893719) (lf 8855211853688846254096) (lf 5972893719) (lf 5972893719)) (node (lf 4362575925) (lf 127553751859214) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 9076626837863919976486) (lf 2089183) (lf 2089183)) (lf 3522845)) (node (node (lf 1026919682161262724) (lf 8265042148516679974936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 7231754255613330292744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 1153056760375722092) (lf 15503777959) (lf 15503777959)) (lf 3178833)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 162731479318536) (lf 864786790262095900) (lf 162731479318536) (lf 162731479318536)) (node (lf 119310502125765) (lf 828737103596027912) (lf 119310502125765) (lf 119310502125765)) (lf 62129722662989)) (node (node (lf 900803498022609028) (lf 1008895936929988632) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131954281644176) (lf 1008900880974118956) (lf 131954281644176) (lf 131954281644176)) (node (lf 62127843385361) (lf 1044936278149627918) (lf 62127843385361) (lf 62127843385361)) (lf 16577880243)) (node (node (lf 12013723795) (lf 1008916280780783688) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9371954901322555981888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441666201) (lf 8781478931584518651940) (lf 119311441666201) (lf 119311441666201)) (lf 1153061708850118878)) (node (node (lf 119309428007049) (lf 900799095949033488) (lf 119309428007049) (lf 119309428007049)) (node (lf 516143) (lf 1071946881670430756) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 8707836081472738623544) (lf 1990885) (lf 1990885)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 1144013269854748700) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7181279307) (lf 6051171644292049518604) (lf 7181279307) (lf 7181279307)) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 112161125400604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987297813) (lf 1008901980485746734) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1044943975133790228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986667575)) (node (node (lf 99516071190661) (lf 1080987063388209219) (lf 99516071190661) (lf 99516071190661)) (node (lf 466969) (lf 1144037459110920276) (lf 466969) (lf 466969)) (node (lf 1827027) (lf 9076689887159191650340) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 204817) (lf 9372026932528314974224) (lf 204817) (lf 204817)) (node (lf 17248559293) (lf 107762542051396) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 140753059217476) (lf 7852564549) (lf 7852564549)) (lf 3440955))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810447) (lf 918844280247222300) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 6789149493632830849036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718443)) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 8855446060660679245876) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 8781388851895389683734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986683961)) (node (node (lf 118209782161559) (lf 810727101253779472) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1107970729612066824) (lf 1564861) (lf 1564861)) (node (lf 1810637) (lf 1108013062688784420) (lf 1810637) (lf 1810637)) (lf 3326221)) (node (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 134155989114996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 9003074076237361938520) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 1677795333) (lf 1008885487811190800) (lf 1677795333) (lf 1677795333)) (node (lf 131403384938639) (lf 1080981565829988380) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1153052355886694412) (lf 16040681615) (lf 16040681615)) (lf 16175194349)) (node (node (lf 44531361898505) (lf 900825483422752832) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 8265042170506912530496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 6789149506826970382372) (lf 53332287348821) (lf 53332287348821)) (lf 17248788669)) (node (node (lf 3825410069) (lf 7527082309176361648144) (lf 3825410069) (lf 3825410069)) (node (lf 4094074909) (lf 972862741596012564) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 1071947978161913894) (lf 6510288977) (lf 6510288977)) (lf 3244321)) (node (node (lf 6912598055) (lf 8265105198911463276568) (lf 6912598055) (lf 6912598055)) (node (lf 15503794375) (lf 1044913188002447368) (lf 15503794375) (lf 15503794375)) (lf 1080992019110461640) (lf 3391829))))) (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 819749693805658140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1044916486537379848) (lf 44535120453701) (lf 44535120453701)) (lf 131957033566408)) (node (node (lf 84122371432583) (lf 89620398440472) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953444497) (lf 8264925065921484406828) (lf 12953444497) (lf 12953444497)) (node (lf 122059348295822) (lf 7231862345302922264590) (lf 122059348295822) (lf 122059348295822)) (lf 16175177961)) (node (node (lf 5435957257) (lf 105558753960000) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 8265060184905422045248) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 1044926384021225508) (lf 5973401625) (lf 5973401625)) (lf 140753327849660)) (node (node (lf 5973155865) (lf 7896026197850478526480) (lf 5973155865) (lf 5973155865)) (node (lf 12685058221) (lf 127553751924758) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 140753058971686) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 1008901980485435420) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 1044942874816839688) (lf 128106595147913) (lf 128106595147913)) (lf 16175177963)) (node (node (lf 13624254603) (lf 95668450738204) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 8264952088618760306734) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 6125057704176870785044) (lf 5839167571) (lf 5839167571)) (lf 7852679221)) (node (node (lf 46731190509587) (lf 117658683621460) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 1080973869248577608) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866572952) (lf 882795692287361060) (lf 123159866572952) (lf 123159866572952)) (lf 17249067249)) (node (node (lf 972878684850651272) (lf 918813494458548240) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114341567) (lf 972868789379727398) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 140753059119160) (lf 1892547) (lf 1892547)) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 963870381587218460) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 6051207673089068548108) (lf 1925323) (lf 1925323)) (lf 69826572574767)) (node (node (lf 112711552835723) (lf 117658683621404) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 7379562419573154644020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 9003074038853966594068) (lf 1761367) (lf 1761367)) (lf 140204310323415)) (node (node (lf 98966046916740) (lf 1144046255204073539) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 698136016694919176) (lf 105565532897460) (lf 105565532897460)) (node (lf 1663131) (lf 1071946878650286116) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 794689) (lf 864774695634042904) (lf 794689) (lf 794689)) (node (lf 614467) (lf 127556637646918) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1153040265150922822) (lf 15638241477) (lf 15638241477)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1144024264971190300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 8707691942095406694412) (lf 130306960629957) (lf 130306960629957)) (lf 16040911023)) (node (node (lf 9731956875) (lf 1008901980485607470) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 8855301946572114755638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9076545764274534137878) (lf 135804250415303) (lf 135804250415303)) (lf 1693418338862694456)) (node (node (lf 963870386017198214) (lf 79170474573840) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564843) (lf 882790748511567884) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 1153051257985663012) (lf 778327) (lf 778327)) (lf 3162391)) (node (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 1099008061853302892) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 140753327947884) (lf 15638257863) (lf 15638257863)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 94563637493788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 738665111048454152) (lf 44535120453641) (lf 44535120453641)) (lf 15906726091)) (node (node (lf 110510650499205) (lf 819738699561877528) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174817453) (lf 864785692092792876) (lf 16174817453) (lf 16174817453)) (node (lf 1071978770662473870) (lf 1044925283033186318) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1990771)) (node (node (lf 9731940489) (lf 1008911880586788928) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1008911876090396736) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 1153012775078117412) (lf 5973385241) (lf 5973385241)) (lf 14093884496544902529086)) (node (node (lf 119307280507029) (lf 7379562399781945344016) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592311) (lf 747687708499165220) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 8707746009480191049784) (lf 843877) (lf 843877)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 864790088797028380) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1044953869933281288) (lf 128107668906121) (lf 128107668906121)) (lf 16175177957)) (node (node (lf 24740152582155) (lf 100060054863900) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308953267) (lf 7896071250339426730030) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 738671708118220820) (lf 16309182611) (lf 16309182611)) (lf 16443547829)) (node (node (lf 29139004465157) (lf 139648916504660) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 9371954905720602493000) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 8781532974780047196196) (lf 680011) (lf 680011)) (lf 141304358904001)) (node (node (lf 10478164998020038557708) (lf 1008885487811330064) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1144019871287656622) (lf 140748629434406) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925283) (lf 1044943978355015748) (lf 1925283) (lf 1925283)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 900825483422728220) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162635) (lf 7305649320498383061004) (lf 59928820162635) (lf 59928820162635)) (lf 13503521126143666995246)) (node (node (lf 112711552835717) (lf 123151745310748) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 8265006135112823734324) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 6125057705276382412822) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365782)) (node (node (lf 5838675991) (lf 7379382255796850196496) (lf 5838675991) (lf 5838675991)) (node (lf 516157) (lf 747682759421771784) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1044953871812329508) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 6510092313) (lf 963853888912588824) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 129752774836304) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 129757942218832) (lf 15906676901) (lf 15906676901)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 89619861569552) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 1080976068271767580) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 127552744718348) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856946257)) (node (node (lf 11745222791) (lf 1008905283517022260) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1008906378532257846) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 127553415806998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007731)) (node (node (lf 13745439023113) (lf 1143993478645252112) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1044936279760240678) (lf 17114603743) (lf 17114603743)) (lf 3440925)) (node (node (lf 810742502000967812) (lf 8265006119719660945432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 140753998405750) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 9076870070726705397868) (lf 16040911015) (lf 16040911015)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 1144008871808172060) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 1044926382142177288) (lf 48933166948361) (lf 48933166948361)) (lf 1941613)) (node (node (lf 900799099506311300) (lf 918817891968114712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660588) (lf 8265042159511796252716) (lf 131954281660588) (lf 131954281660588)) (node (lf 62128917192781) (lf 1153011674090078222) (lf 62128917192781) (lf 62128917192781)) (lf 16443662547)) (node (node (lf 3422740499) (lf 1144019869408149568) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 8855401031261475225664) (lf 135801968320663) (lf 135801968320663)) (node (lf 103971162662587912732344344) (lf 7969822192339821985828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304358953199)) (node (node (lf 101715094446217) (lf 8265006115321614434320) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 972867689868099620) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1062950674377605176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 963869282075574300) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 1108013060809736200) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15906676941)) (node (node (lf 42334217707533) (lf 105557613084700) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 8265042160611307880494) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 7969822183543728963604) (lf 64327403610133) (lf 64327403610133)) (lf 7986896951)) (node (node (lf 83418980732527781374738436) (lf 1144031961552699459) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466997) (lf 8855446073854818779212) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 7969885242734605287460) (lf 1810643) (lf 1810643)) (lf 17248821441)) (node (node (lf 237585) (lf 9371909838938003128336) (lf 237585) (lf 237585)) (node (lf 12953575609) (lf 127555697860664) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 9076770969544670511172) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 1008911876090232860) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 8707601870102859120652) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343)) (node (node (lf 918828891648401546) (lf 139648916504604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859493557) (lf 8855337974269622157364) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 738672807629848598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1144050110474928310)) (node (node (lf 118207768879251) (lf 8855121781696298680336) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 127553751810056) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1062977066414997540) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 417827) (lf 7084324427007554584600) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 140751984877656) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1108015258624950352) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1122313) (lf 819744752043212816) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 131948912214044) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472097415308) (lf 1108013061078171660) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 202317723697232)) (node (node (lf 1140973581) (lf 1008906378532118582) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 7527172407557188288576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1071984264730230806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248985277)) (node (node (lf 31337759301641) (lf 7379481334988652527632) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 1062934733740933134) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1153022670817132582) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 8265060162915189489688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 630578719991365640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870068535266164902) (lf 3244369)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 162731479302152) (lf 900815587817930780) (lf 162731479302152) (lf 162731479302152)) (node (lf 128106595147973) (lf 7969822176946659196936) (lf 128106595147973) (lf 128106595147973)) (lf 62129722662957)) (node (node (lf 1138699) (lf 1008889885857701912) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 1044953870335934478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16309182643)) (node (node (lf 14161207443) (lf 112163272949836) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9372026958916594040896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 9002839860469435924516) (lf 123709622395033) (lf 123709622395033)) (lf 1153061708850118846)) (node (node (lf 828746454143238280) (lf 7896107262643771342864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341871) (lf 140748495216676) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1062977067757174840) (lf 1876163) (lf 1876163)) (lf 3506479))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 864791188308672540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175328511995280900106) (lf 6789041407241773760524) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 8855504637150434525356)) (node (node (lf 81000834017446539126980612) (lf 112155286855708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 8265105211006091182126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 127553281589268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69826975031351)) (node (node (lf 810731505810817156) (lf 1080987068958376032) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 8855446079352376918102) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1153030367264423972) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 532505) (lf 774702701744455704) (lf 532505) (lf 532505)) (node (lf 17248559289) (lf 127556503429188) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 9076861041537218084932) (lf 7852564517) (lf 7852564517)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 109956800512028) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1044926382410612748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773485231)) (node (node (lf 3154255887) (lf 1008913530458210348) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 9371954894725486215220) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 9002749780780306956310) (lf 119311441748167) (lf 119311441748167)) (lf 7852466233)) (node (node (lf 819738705199775878) (lf 819734300642738192) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548467) (lf 140747891343368) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 140753058955300) (lf 6510338135) (lf 6510338135)) (lf 3162383)) (node (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 135255500742774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 9076861052532334362712) (lf 7986798631) (lf 7986798631)) (lf 3211591))) (node (node (node (lf 1677860873) (lf 1008913528579162128) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959233624260750) (lf 1144031961552699420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 6051198666989325418510) (lf 14966907023) (lf 14966907023)) (lf 141303419363561)) (node (node (lf 5435957263) (lf 900827140743299136) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957927) (lf 8855337980866691924032) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 7231871364596804927524) (lf 48934106603593) (lf 48934106603593)) (lf 16443613373)) (node (node (lf 5972893717) (lf 810727103401459728) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 127553751908372) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1044953871946547238) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277089)) (node (node (lf 6912663591) (lf 8855446045267516456984) (lf 6912663591) (lf 6912663591)) (node (lf 15503909063) (lf 8707502788712033533960) (lf 15503909063) (lf 15503909063)) (lf 131957033582820) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p26709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16842cd85c70b8a349c79b8d4b1a921a4468185e103aa0f146a283dd07be116c25c8c51195e02942cb8f35105102966a28b950c12351c3408d4d007e09e41df834d054e0b541918371023202940124f378faa3cd642d8f309e6735142ff86811a8e18241fa8d031e0a3cbc6a585e103aa01541e28f3110b620a42cb86911e2e352416e817b195d3cc63ef8e9c9e5f0c34796c17319ad3c1678583f51a06015477fcf0301091a3e2ce868f0bfe1d862cb86811e091ad66a586811a8e182435a859687eb01541e281db0bd2393c1068cd705de0c2c6a58edb09a61f743f18859106a1d3c3b483f51a8205e4001c0850006054a1fac0551e1605cc04240019a6a01541e282151a06076c2f4820b1dfe09cc12d8d47191617641fa87dd0fc22164424874f0ec20394000818301093cae2e185fe9e53170c7904f278dba352a792c41f0bf93c8e185820c9c83131c2678cd7031a3902784c3cb1e113c862ff86858d0a353278fcd4b0db23b5c6a44f1d8b8e180a36bc3c3005e0f7c77184b50dae352416e8cae9e371a043024f1984660dc2747ce8f0fa91b5e0178ee31a92171436b4f178d1e1a446a485c50d613c5626386ce9e13011c7844f138bd21a2c2ff4f118bd2393a787c7171a993c360ed820c9e17009c0178d270796171c784c42907d53c1e26386d49e0b18246a34f038eaa1f0c3f38e9c9e030f142ee84cd07ed3bfe13a8e489dfb06c46454efb85de0d2a77cc251048e0dc277bc25f1a8d3a1e1008e870f113bd63e187e69de70b740a24ef180c2322c03181b119ad3bbe1df8d4c9ddb14fc2364eeb8bd61c5c75384e58b5619aa270c4e509c21522774c30d1a953b9e13b8eb29dcb094475e4ee3878616f425983de9d0f1f0c3f3871a89ef0f342108e8689eb13d429e84f69dc31a542e885b49dbf3b6c767cecf02a5380e1e58e029dbb00b40148c509d9f3b3c3f14edb8bba134c1fb4ed983260c860318098863f0c7c1b283209d6300dc0848eb09daf171430147858f0a3b5642487609da716c42d28ed189d2100a0afc00f0016057a767c8350ed10bb6217809c85d30bb41af82e89d9b15c41fd84ee9c4701cc7114ecb8ada1622764c5750cb21c72716c3ad1c593b1e29a816787561c820b1c167002e058a762c1d9008207ba761c441090d3b062ad87330b111e5642087949d7f088c13341f78baa07da75ec0a301a13aee1d483189d7304640b04e119c220dc275bc5991d6b166c3354dff84ce1bb46ff4eb3814603c2758c0a301a91b5e34a86b08da71b4c2d286d69d5f11ac1f6420f8be6083a756c5591cd13a9629a8539090916360e28ea48b17163429a858a8f8321ac1ad87d10f813aae17c8ea990ca1ec642987b09d4f17ac38b86d09d4b06f40db89d09d4707140de81c313dd3a860e181bd036e271a74fc1ab01a52d6e4a481bb12a92d565ad86d916a93a762f0871b878a0fd21f2c3cb07c909e613c871b0cd53a6e15383709d330bac1a64e978326396274ac04702813a4e08f84e109613a462b684868f031e04747c85b0ea11fd673c87f49d1b1f7442c874e90bf217c43087fa8fff214c3ff4e8b8cd203c42434e89879610ac743c03d07d53a164cc8e83837225b2740c5b50d36152273fca81036e26e273ec5e30bfd21461c883b48e8f1d1c4284e7b87860f721f8c3c507e139e642c87dc9cef06d45134e75837607044e04e738a76151c2374e71949e06fc4e4494d837225325bcc06100ce121a5a4cb79169605b45a44b7982f605cc5bc41cd839a279a737c073090d39b60bf84b513f539ae12483709cd315b42c246978d2e152206dc1190281035e06b800d01b5399e2b986cb0e41398e1d3856f0e621c842f583850ab61c1c306814888c315bc731445d88ba14b42304e658a9a14242bf4e638e6239861d387229cbf38843bc4e5d8aba1c1a72dc4470aea197439183670c29052638287070d2a172c2da41438286003c0a4409d813a002c04d4e5980c6026a72bc04707cd39566fc881a9ca70eb43924e518b8e0f92727c1db06120832726c3ab0e3d392e27384029c93076c2f4820a9c8f1a2c722c5c50bfd0abe15783709c870a9c18d4e418232059271fc3cb03b201240124e3d90b61d8a71dc5d500920fa271cc6950da902ae0d580aa84e309c41358370901f20d44074e378ab238d6220846e9c6700740b44e318be60832717c669091538b62ba86690e451f5e0ed85f5041d1d663eb88490eb138ae3ec8e29906a1d923d5c55908dd1d363a687aa9c4f156c1c487069c4b216c3ea4e238bea0832402c86110091e4642e8790901720944054e218e8e202270fc80b104a1ed223ac55d08e938763d288530edd386e2cb8827904e1f4a70cc83f0ce5181e42f88610f41181630285990c0d385e41e8676907f217c430883a8e931d2441f49a5836e269270ac32306d609fa709c1dd03be0dc2708c11d0049383e1c5863d0e1138360d082cb03491db642e876c8f4721743d14e0b879e0f442a44e098a02129c25f4e07894e13624a7c2a7045708ac1c38370839b253c0e481cd12c5253e4a781cb1391381615082f89c0717441f547cf8e9a1f3a6ffcdff0e2538061338dff90ce1e76420879c9bfb20ec3ccc8610f311dde43087769bf721a43bdc8250ef537e6430885e904f2164413477390be21843e2474b8e961dca6fbc4470909) (q (ReplayFast.packedGroup 6 0x17fc6a2866d0d161a042dc8d471a921a542ed8cd7061a1b4436a85731dce1c8a03ec2151a2a34d402a8b9500fa352c1158cd7032a177c16a8eb307520c041368ef906e20eec14e85f90399177e2db8f2e80fb16dc03e45db899e0fdc3f288191d6620dc12d864e80fb179478386031a8a10a42dd8d2680f7110424540799e4e01ec0798e6b1a06075410a8d1500fa179c78b8d2700f2352c2ef82d701f6322c2ed8eef0d69176e6a08d4b04f6351c79783c30b8a170c6a48d450d223b8c3048e1a84a31a046a3407980fa3c5c6938e6b1a06085468a807900ee3c1c3428d451a821b5c3ed881910561e1c1288e4a84ef0c0c1838ef884a33bbc3428f171a4e0f0c2f381d501e6094412d827704f6351c2ed868f04020bbc1a3834b0daa20e42768e0c84a303cc35a407d9cd6340c10a8d1500f203cc03b8b951a6a03ec64580a300fa352c1158cd70c9a353434583bf0c0a3c5414e829b0866169c2d4824784a2091c13b80431c211ad6782829a8c9b34d46a5822b19ae065416a8d351a9608ac66b85e1078a07545ca82ef06020c1477c8eb304b609b410083710f061e241dd885b0f860a7441487e70d0e0fdc35a8d44845717841e281d505e63b6c3f288190f0e080412d8eb280fb34d410a8d1500ee17947838d45045635043268f150d161a0403e82891d6501f610a8d15061a1794759827700fa20e278ac5ff0c0a171c2194839972a3be479a464d8bca17841e281d519ae20e426783f70fbe1f9442d881910521f5441b868f0dae1b44693864d0b8e17fa115cf071a8a179410a8d15172a20e411583bb077e0edc759827b04da3cb2115c2151a2a2e5478a83471d6609dc1158f359e0a0a72796c37100fb1a74368807d0da908ae2f282850456181434e851d0da920e65ca82ef06060c1c77c883907760dc41368eb2907317942f083c503aa20e278ac2151a2a0d2c177834d054e17841e281d5172a179478383071a8a3be441cc295053a096c10087830f12216c3e188290fce20e434783f70c9a3c52793c10118a13b462f383cd08463b42792c2731c913c762d385a9004939ae72482731c9703ec6454e41803a003c068484b8b8e3c92360c4b91a911a161e685e50846392a2c9c5d90e3501f62b987228003350c03e85b70002179c78b86850bfd00067208d4b0002340c10a8d1500a616dc2c780771a6a164c79486870b4e181473582151a2a164c34386050852349c2de8d490c471bcc6a645939a96014c2db85930b1e35142dc85bb1a92349c79785a51e3a350478084cd0fca1f7440c885910961d3c3118f050d81188e6a5805305de0bcc3118cd7010a00ac65782dd031a0d22360c6c10e1635341df873b1e43156c7344f1d879610a430286b11ca21a2c1c48e5c9c83000468182151a2a014c2db85950b1e179478385ff0c06351434586810b7216ec6a48d270d2a10a420f8d411a6a3cd471c86d1098e15cc73083f7068e0d2c3ee82dd02d62164657874f00560212000c5b703b617a410685ff0c060bbc78e8d4b000234547278cd71c821a1669385bb0d0a3512720c429083e35047208d3480033c9c6a0842300013c762f481db041a3c1c1858d451a2a16ec0008f171a4d3b762de8d489d5f0154780407d80fa350a747c17900a23a3a720c1790bba000a03ec07d0b8639042f38f209c8301f47838d4b0b8601dc69a80550bba3ca42d385a30bd2340c10a8d150d0e18147208e6b9a8210cc78087e50fba206442c87870e9e39ac777834b02d602140138eaf1db939ae6a081d505de080412d8eef052e095476e8f1c9c83085468a8e6b0c463902735c6870c0a10a46938f0b03aa352c2ee8055078a170c5ca82ef1c823cb412d83a904021e0c3c4885b0f861f543f383dd1db6112c66b863f0602094c7354f2d9e5a3532799c85b1052165a37fc63f0dfe39aa796c16b172a0efc14b834d04a609241538371060a3cb2783c5c30bca0fd634385fe80fb01f42f383f51a823c1c6a58f050bfe171436c8d489e0f3c5c693802f1a823c1c6818053042a345436b87d510b61d4478ec18501093c1e2f381db1e0e083278bc5e7083e3c72783cd4106160c5c68a8cd70312014478385c70b8a349c6a48e8f805e3b8c74780849e0f3c4c6a643f580fa0b5e21180a59e0a181203ecd3500aa35140008d1507ea340c05285a50b32178c2f28d470c123c1c03e862305ae20c60c28d408c4705ac16a42d79a8a178c6a386090bca352c2d385e103aa0f141778e9d0fbe1f9442d8819106220a43ea87870b2e080412d825f19160b5c69383dd08b6314478b810b067e0a6c14a866d046e188a16bc6911a9210a43028f171ca21a2c16b8e5c9e0f352c2f081d500aa0f147208d411e021f7c3ee885b10b220a43a78597010a1a440158d49195e0b743584e4180aa3c2c77f40a59a8a02946a0818500aa3ccc1fa8d030bc23cd40ea8055078a3c1c042802b195e39041fb87df0fca216c40c8829106e1a3c368864d005e17fc2e38d268c9b1c2c33686811a8e18243264f07878a1d443aa885b0f8620a43f3868f1e0e0fda79ac18505de01540018cd7061a3cce6a58f010fba21643a78085005e349c2e38f2f8bfe3c163458d4c800701541e284cf07ee1f743f18859106a1d3c3b48002814b3c140b580a505ab3bbc1a540a59e0a05ac78583f51a0601547978f330b3e) (ReplayFast.packedGroup 6 0x31440798f0b00fa01d466b81651a6a340c2f0809b009a002c00b820d098e04540a08cae822b0f141fb87e3106a1da43ef885b0ec604540a981b705de04d415a8348841b17946078f0b02ca34d403e8d030bc2075404d83c50032002c00a8b95041a3b941f98307060609dc1b880ef052a0a6411a83bf0d0e16ac72d86ce87e7006400a834906961b5416583b70b563be41b8826d046908365ca8caf041a0fca2dccc0f1e1601f469a8d03009a3bfa259c6950d9d05960b58d35181e026c026816500d206540ad8159031a322c6a08caf01f600ac04287550f861f9c78085931a96351c78786d282cb34d403e8d030bc20754607809b078a01340058cd700ea05946a084cf07ee1f9440c878709660f7607983dd1a960bcc2cac2011a9a096c1df868b053512ce6078d350bc235040b5800380060bcc6a583dd8bca3c1478a416599ae05ac1e28f0b033632bc08a8f03010a040462881651a96134c76d82f31d9d0596079819b195e17840ea83c50bca0f741f9851b0a3a180c0e2816516490fce2f28e390daa35242ce86030bfe10a43438d271a8a12e42de868f104e0f7a1eecb95041b09dc75e41658b8e17143608d2680fb01bc03e41178bbe164a058c0b10109026e2ed809a80fb01f466b40b18eaa1f0c3f380af878a0fca04dc09b00de340c68a8215181d026e68a8c0f19ae0854681807d80d63bf2003c5c70b8a349c7478d488003350c0008c0f000e03cc04d85e7084e01f476b809d012e35240b58191033a065c01e803719ae35046578d2718a20594715821a8137001c0798001181e350c69a83c5015e0834176809b012a3504216800f004e00e401b8d27195e314425a80b11e22045c681805f0bc20fdc3ef885b0faa05941ed8d4908b6188c6a240b18002303c6a18007015e03cc1068095007232bc04d842d1a4e0bb46a08cd702e202c2106cd430002303c00380af01e605ac0c8819d07ba025c216820c87bb00046078d43000e02bc0c8819d02d603cc01e820d8162349a057c0f31a2a02bc2dc809a815f345469a85b91a2a02bc66b81930b2902be0798097007232bc08a803718a200f4693802700ba0f14302866d01ee322c34386811e4a35146a38d0308b616ec30481d507ba1f6c3e9881910b220cc39e8625015e0022003c001181e350c1068006858b076c71142518f0a0392106c5e7079a109c201820d1da213b478f8d40841b179c2138cd700fa3b5c78b86030b6e083404c8039006e32bc16b8d4102e2193a106cd27078635240b5819d032e350465784b3006a26741ef87d9106a1d940d8821b19160424628407d9a2a179c21386030b8a352403e86df1a8101f66a48d150d0a01f20b2c027007a3b8c693413780720252003cd350002303c6a185db000e05ac09b8cd71e22340c0b2842f085a3504693820d012a00e40bf8cae841b178402f816b078a023c0bf8caf0232045c1fb87df10b61f540878c5100663b8c7798d4882cb04dc66b816b1e22340c302809d0bc217e41284137826e10bc0ba8d40826f05ac04c803902da32ba003cd430002303c2ed8d35000e10bc2168d411a4e0b140588191012a00e465784b512a1045e26384cd1dd20592058cd410002303c69a83c519ae0174267811703aa17841fb87df10b61f5439f8763041a02540138039006e32bc6288115096a002409b80b107b5083626783c500ba0fdc3ee8859101a1f7c42d8763032e32bc08a8035096a193409b41179a6a350466b84cf00ba350c0008c0f078a340c08b81db0bd208340cb82ef061632bc6a581151dbd0b166a18001181e34d42ed8007085a349c2178d41021e314401982c51e22340c2f0810d0bf2351c2f186810bfe17146a485dd1dc50b166a18001181e34d42ed8007085a349c0878c510066023c049842f1a820f1466b805d099e045c2f083f70fbe1f8c42d88350faa1d8c3b48ee31a92086c65782dd06920bbc0a981130289086e0198115096a06b409b41179a6a350466b84cf00ba350c0008325078a340c0ed85e9041a0bbc1858d4b09ea3b6c3f1821b0db220d43c68d490ed221040a987a7022e04541628caf05ba2782326c1bb0a2d0c362f081d505de0c341008d4b0f123bd478045dd9916016479b4007800e025c04d803d007206746938caf1a8212d44ce4007800e335c0c88099007200dc3274007800e340c2f0805f0bba314432680990072193e6578c51035a2722326c3c5033a065c0468d41195e133c08a8031035a0fdc3ef885b0ec604dc25b84b51a92349c2e283eb87960faa2eec1091df9001e30283c503b617a4727820d0c063b5c66b82ef061616dc2e18d4900ba352c6a286910bba134c76d87df0fc6216c41a88290ed2054c00387608bf3017c087810d18a2322c050825f0e36177e0728ed50fc1176e68a80a50b7310bc2cacd410dbe1b746a68d491a961646345858f8b8a091e2f285fe8457150c29f84ee839b1f5442d805f1e6101f636d8d4a80f321643b340019a86000403e80790bce3c5c69385bb1e52351203ec07d106205ac03c85b703063454080817302f6314466b8caf023200fc78481451a4e0b7476e407d9a6a015403c80f300ee2e547358d03042a345407d810119163144051807d039a352c11585df19ae169c2d48d4d0d160efc302829b053a091c21941cd9a8234d402a85b70b2a163c2c885e51e0e))) (q (q (ReplayFast.packedGroup 6 0xf6a39ec73d0226058266bc55908d90356225845501aa09546a84cd58d2a0c32657c66d0945322e2de83dc98a30d741914c0f8a7e16225cac5e11a712b562f286028fd72b540dd8a3084a309443f58b95191d09463f58251105e2e5678d80a4965306c466a4b21930605444cf47eb84a21faa4f0c037012d267635c8d20929f19fc2fe4861931605444da485d855a04823f5c0670fd620bc647485b896a2c8242cc53f0b09214e03287fc9093133c2688d3c908f313c0d68cac908306c466c48398b9a177a41bc57d1a6d209601e80671049205640a8d18906b1a2c302483380ce1faa418c3a91c2920be0d88cda905b06c4667480d836233423f7c4571cf5094641787ef00c620343f58251007200dc41680008fdf018c40687eb04a200f400780010fde064c0b0480d901a20be03182511033003c0b0480d90320004128800f007a00dc4068039105b064c0468811133e18944d08963133a13f462981ad19612066128800f00c60584031882700020944007803d006e20340c9808d105620244088818901b018c40681611057064c6a748299892115c67f48179a22115c625480d882634aa128c25100c6000440b87eb012e026476c80f30322189468b8d130afa103459484cd1a42176c4068cfc9047208c02f48278bda100a412c4030b320faa411c7f5094520662be89a0902f09440318d190322026240ac6dd1ab9204e29e8543090d204607f81051879203602f87e10f7e128c3368604901339a42b6868e84a3018c12887ed100302943fec2750baf17bc105425180c6025c087809903163b64192800104a20294312864d0bae05142e385c30b8a11dc17487ef0ffa15f46588c531aa606b415d8a308ffb298c5918ad5164a04cc621845719551fbe3f78d37080e34a23f7c413081a34922ebcd4f0afa1fbc5318cb3035a3152178cca7035a3122128c0f307de100c3f585d70bda323c6838c5505e2356402b80a104be094410047f78ada3b0a3f9c9ef037227423f8c5c30bf91fbe2068d388fdb17d420147eb8bce100a178cd071a720bc40b28d5c8c4b39a42b686248dff172c37f411f9c16047a1efc5eb07bd086e0bf821a8d6b00dc35a468580c21a120a2c5e302890fd62e183f48fa30f2c77042798d0609e20f2ce6308c1074e0e981e487b70f0c1ed420183aa08021fbc3c507ed1c3e376870e8e2b1bb438a47118dda1c42386c6ed0e190fe61e283f88e271bb438947b78fa21eda3bac7d10ee91ee641287b88fcb209441147dd904a20023e1c8250fe51d163e187448ebb1f0c3ae474390321d0a3edc8410fe11f5e42087ea8f1b21043c647a590a61e923c4c85d0f111d0642e87408fab21743f7460b90c2182a3ddc8610f751eb643087ac8eff20d43bf443f909210fa3dfc8490fed1df6424877c8eaf216c3ab473d90b21cf2349c8470d25182e417860a8b2f20b42cb47bd9056165a299c8150a651eee40885328f73205c2994789902614ca21fc7ed087d0d6e3de835a8f0f1efc1ad47418f760d6a004c74100111cf639e80088e871d0c00447458e8a00222c9c0590b251e160388ed285db0674176478388223aba0fbc1d903ed1da61e88e9280bf017c74e47678796395a3b2c3cb1ca104860d48120846b077411a420b83b6082a104c1db041107d60ec81f483e307640f841f383b207ca103c1db040d0f9e1e583e687db0f2c1f64403879a100a159c1df056512c61e884b083df07640f743e987960fa22edc06f0bb50a562ba829482cb17c40b2476380de3c423b0c06b1e491d7e1d58e668eab01cc3eb473f879638ea396c55d1c1d1b6e02c805f19051b5e1b5836706351b0601285a704151ad608780948d2f064472c42d185a20dc2348c06503b609cc105468f8a72122a342c10d0129193e08680f08c9b14d4312c539090d188e1d4894e8c131f0c3c445f9835a02f22efc44108e50c362f5830c8bbb00f42158ed88bb7076c18b8e308b73150c27c459584b60392246c1db061617cc10444898882121216ac1db05a90fce42e87fc86070f14181411f8d2e152408f84b087bf139436743dd87860f7a186c7170d9d083e03781db062e083a16bc1db05ad0c1e07680248607133c1fb430189aa0bce299880910a6205216bc3091c450b562f98f22852b19a4729427780e23b42106c47f0a9105961e6807109da100a002c00501c905163408600822b1a04052c4890a7e123204dc0e500fb21643af4001800210140528d42809b1cb4003c56f0b11000e43087b906b500066a18001000601b46458067181e01c466b85e705ae350479780fb000d00be2f3884a800700047788d430002026c607807d1a0634d40b28003005e01a4026800b002e05ec657811505a904d62d185fe822b0bbc1828301022a0cfc0a241158bc207547438c8b172a096c12f8d470d020a6c14b8ef9022100be00180691916059403e8d03181e026c026811501f604d43ee88590e9e35046078d35010a00bc69385c71a9a0efc345834b1cfa3bdc18641359a8234d478085931a96351c2f286811e29045669a8f0b1e0603ec0424003981e335c0b9807d19ae34d468185e103aa026c1e2804d022a350426783f70fca20643c383dd1a6a17846a08003181d045603e8cd71a6a340c2f081d501360f1402685b901e604546a58edb05e61f9440c87870b29045660785b90202) (ReplayFast.packedGroup 6 0x3794030810d0076025428b840507a610bc21385c91bbe372c6eb81f303ea093415a8c7b0606115c0198cc9031633e427a8105099e26a2019c03302d612d4128813982721f6228bc10d00c2027404b8027007600e401b8d65199231ec2e085170b2236ac2ddc2111bca1d846c44591833a1a5c6ef8cf9096a086c71583dc8a2f018408680970076359404e8de50ec236241088dab033a377c2098dd6827338a40d68138899b00f42168096899700d425a83db07ba112c2e08eb1049a3592264c0610129128e13980f088ef1d6405f44718f5e0be2181c4710a7211da128c0350b75044e2fa80eb0415027e13e85d680bb0174181408981120944089809e88a70a9c17143f78be6082a178c2330b69080629e8543091507562a08547090d044e08983ef0113022408ac0651001044e1288113022a34e42178d36822b10942138d4e8227000407f800104a2022427d8065022a1ad42be81d51a7210b40898b2883ab019420284270842315469580a10066115c3ae81ad19663ae44174115811201943fe80a504a2024c2138421105e062c0c8869482273ae46928d37000220dc65686251cd903562f185c30cf217fa044c08904a20354646842f191d03560448c8304a2000427d857d01aa322436d8113190a04540ea8c81099e05d44fe858b077e27b40dc89ce83ab15f420280630d6a30f44088c8f085a321c22b849e822b1784202816b0322065c6408c7f099e0fdc3f1880f0a2e12d4643842d191d044e36f86dd191e324c64a8591192d0356128809f884e323a044c00104a2044c04f842d19fe10bc682840501fe15f406a81150112043c4148c49014200cc3ae82f11d7220b208ac0d500020944089842f013e34142be80ff084e34043e9880d099e333a06ac00104a2044c217809f1a0a15f407f84271a02024c40684cf099a333c68681910bca33f436f8d0b1c8e343a04fc251022610b4217840500021cf402f87df0eae027c08a8d2901fe03540878c53014200cc22b80bd0376127a08ac09f04a21014000873d022610b408a810f0afa03cc02f87e70c121f843df8ed50bc2015c24f84a3089619b40ea845308ae115462b85c31cfa17fc62c85a304be18fc100828d1df5114e02b8c4d014211640728d2d04be170c73e8d2e83ab205440b845708aa1fe208ac09f04a21014000873d022610b4213842f0fa6045407f87d304a210b4213842f080a01dc2298d40822b000402f87e10f7e205408a81d4813f094420280010e7a017c3f08ed50fbe1d5c7128057022610b4217809301221324694809f108113261288093080a000439e8113085a109c21780770fea064466980ff08a70c94000857d0002127c229844d043e1e2c40684cf099613245c187ba901b18944d947f584a2024c20280010e7a017c3f087bf022610b4213842f102a04543fa81d5903203fc08a882b101a000402f87e70c12178402b86df1a8e127c22a83310402096c12f829903aa09544248d671ac633546b048198002204462384cf136a19343128e35103226ca3fac251080a109c000805f0fc21efc0498115085a20540b5842f03161fd400080ff00be1f7c712882b108e32a469084b5006a17941ee85b70bfd211e000882b0dbe211c2be83310c4a2622423c05f0fce18242f0805705de080412d825f05360a641d1838304aa0f042be849f08aa35846b28cd51ac520ae36e86d91a3e02942e28e7c902b344407f857d0dbe1b742518d311a6619b42c747f580be1f843df877d0fbe1d5c40887f50afa127c251845708aa205c33687f998ae1b742e1824718b51fd66558c4d0afa32bc3fc473d84a2044c2168427085e10140008d371a4a03fc39e87f50112043c62780a108ae211c75c8b288feb34d4693473d84a2109c2178d370e7a344c0c88b288e7b1b7c36e8d3b1a7a164469f41d599ba3382089c82f03aa094441581131a9e109469c41d5905e094427d8b950fea0f4c2188067080a000440a8d0700ae075435a873c902b09445ca87f507a600040498191031603fc34ac0010afa13ec21888150be2346436f83370676356c6af869519aa1b544048313132e26041de82e2972b2e544174d478afa00025cacb950227341c02c83c504a210140ea805f02261f9a5cac251080a0644683881500b20fbc5ca805f0fce182468c86df0662356c6af820119aa097c6ac47f58fea0942669c1b119a51fd669c84211a55127e02f87f5093d32c63408e7c8b7712d41ed40d581aa018c42040d58d6a025462980390bf232c204fc0ff031632c401a85f918a6355434585bb08aa03546a8809f04aa03946a2c25b053116ee73d85bb0b7a35443798d528bf300d407f80a108ae17e26a1c5e51e55311e623857d08ae127a6a0c7d319a605d426789528fa7018c3e94d359a6a1ad2693cc4f08ae028407c8d37106e211c6938039012a34d60318b289a4f313c22b80331a4d212618f8849130d211e6278033195a211c25a80bd0eb20f6a693cc4f014203e43ae884703162ca268ac3ab06e1338e1df86830535337e1df829c8227018c35a8c550142058475c8113196600c43a24cdd99ba338c66a8cde9033125c4d447f9814200c40d680bb03a208dc1d8829c8e7b1cf462a47d3903202523aec49f017a1d743fc473d80661cf425a8cb30072036a39ec3c30142115c39e87d29a070e941e047d38fa6)) (q (ReplayFast.packedGroup 6 0x38e2415c7e3051a20a641489a10376258a414c1b7038a298a411cab70376287a40ccb2d0376299240bc6ab0dc920561ff85b4901f07ec17b480d85421aec0fd82f70f62219436e480190b211ca3fcc51b1cd11fd632387628fdf0cdc3558da28fcf27d40dd89c88fc71cdc3f0c56d0fb3156c2c446358c6a1c1a3bfc16b0efe0a343ae47d38e6e16223dfc7470dd51dfe0da81bd12c51df639b87068ec73864389475d9ce206e40da89e68eb706ec0dc8afc8eb30a840fd87870f3a098a3a9c6e50e7b1d1c43244ff87aa13fc6db471b894e135236fc6bf0e211b761cd86db8d761c4234bc2a100051a561bd8553017219e609981ae8c4b35cc2f482088c47202c43446098ba607c2300cc9f036233c22fcc33715ad175602281ee8b8317240f8447787460d0c1e04417807607ca05dc4271065015e3fd84c2809f12e4645403180ae013c0188c3b013e362410980bb1ac9027e035809e8177013c23b8de4805700ac20b80ba8b77175402481f28b6f01040f9459587720dc202bc0571bc9164e17c84e39c3e136202bc0311876015c6c484e304263592271c04f08ef172465842d9808a0b62234c00b03e90bfe234817380860f9a050c5d500920fb202bc04f1946015c3408de480af013c13a85ef041601cc6e58209006230ec5f484e30b3619ac2ba83ab0e42379402b85c90b8e35946df8217005a36ac17f83bf19c60a5c07982371df2375c63d8457014211dc0b944e39bca39f40274057806230ec202840b00ae180208dc11b0961137e2d5859b0d61132e274841d0fd90b8602282e107b512862ea804907d5107e27184df0a910f760238e02841b11ec10642d98b9209de16c81f482e717043f741178886185205fc5e70c01026e153831c80af171c6df404f9bde00c461d8057004e379405f809b18f6010c020803f1b7e35946648213042e17046c48dab0bd21d843b18ca319f2013c2fc8dd701fa02142c987511b9638941ee80bb0972377c6f884231dad026e6f28027001600c461d809b1b12084c6b28049008a17246df8cc9022e372c6eb817b093d045e0188c3b022e040c6eb411782e600c461d8053022e02120c4c5e702ef108c3014173806230ec0b7818119f209dc6ef41178bce1d4c3df8dd708ae128433685fe813700c461d87611c92328c12d804f014203d408b8dcb02e6021404d874e82e700c461d8173006230ec3b182771b5606246ef40579bde16dc63d84cb00ad02fe05f8dcb006230ec78b8dbf082a375a05fc0311876103c6eb4057806230ec05f8de500ae359410982171b1236ac3b1817382e633e202bc03118762fa42e481f503e60e1c0bb8cf900ae362410a8dab048a107a02bc06f00ad107e0bb8cf902d62fa41648371076e0c141a54177806230ec0bb816f1b560b6466440bf806230ec01485bb1b961824651804f01ea02143a8874f0eae01f46f28031187603d4050804f017e35941098d8900e6165472440bf806230ec01485c903e608dc05f844b083e36fc22b8dd6883f107c1f44609806230ec0148de51bae1d840818d890426014c10a8d65010a36ac2e4875103ea389416d8df10bce180c78b84231b7e3b8c6ef45d98bea082a2ddc0311876375c24fc5d900aa00a4081849f0e35164e02785928b6f00c461d85b71aca084c6c48de5042e36ac3b08ca30ec616ea2fcc03102e630ea2dbcde5049a03922c9c593093f3a3404243db8ba607d2190c2a707520c7210dc53509e50746066830281f3055c09040e58b9207ca05ec53d0b0902ee25a83dc80b3178c4a740578bd21724786820b03ea188c0f940358baa07d2018c4cb006100ce2ea81f2806300c40198035022a3622018c0351b1201940188c7b006e043c10d8096806300cc6518dd7006a362403280310afa377c21287ed09d216ea018c059199206b40198ca31bae03e401880a10eba112c22b8dbf007a10841f340358066328c2dd80331946132c01a80f31bae043c63d83211bbe0164664817f035a15f401880571b96086c05d875b0efe07444e48191067636aa05dc059199200d40878c7b006200cc65180a1035a375c07985f9017a36fc225805f807a0f9a02bc0a100ae017c3ef87e110461d5c76a877d0cda02ec07281d1046e096c0e6c3b1052d00d61908ddf099601646648de5039a018c2668dbf006a12d424f84271bae372c02f87df1c4a0f741ed85b70b82115c6b28c7b0076178612681f2893f073403180970d2e00ec6d582111ac907360e68cf886430c8424f45d7807607ba2ddc1b119f1145e2b8807a8997101424fcde5106a37d202cc0591bbe00cc6518039036233e476c8321885e379202cc039039a33e4031818b012a00cc6518039039a33e40c584cb1b96016403180f3021e375c63d857d081a0284190849f1b12214c6f785930fc23b54072825b1c92379224fc40d093e115c6df842d1bc9132e03180990437109c6f241cd806606c4651405d884e025a019c061021a00cc6df84cd1bc900ce08680610a2e10140198dab0b7636240e68095033a06446ef8cf904361f7c6f284271b96178402e421b806636ac030810d039a02540c88cf9033a377c0cb8cc90a2e10147128e3d0996086c63d41cd8b76362428b8405004e00ec01c8d65199217046f2842f084e377c6e584b5039a0f722ddc7611bc9164604a8251801a03c2019c5bb1aca) (ReplayFast.packedGroup 6 0x25c669c88188db71f9c3f58819071a06dc36d8d390f3f2bac14989828db70bbc3f383510fd620642fc8731071a06dc36d822315320a4c4b84731874e1cc468246db83f61b6c0fd825b0fce17e41a287eb103203743cf881916620cc435d858b10122ca42728ea71ae91b6e1ce87eb04c21e744338a1f0db62cc250fc7eb10321e7e39c858a871b1f9c2fc83510fd620645058a650e720a2423b8d05143e0a4c520838d074e088c4b181fb105a037c13085690f3e1dec0d9815114c2146c2c545f986a21f9c3f58d3f0526206454c8a650bf22b5c1bf81e30e6e11dc143858b15d62ae428d839903f60a845938b2b0266054415f82f513471eb43d049778e721f823bec55b0ef920a641489a3050e2ae2414c293051225da40cc829052620626a0c5f304111fae3f58d3f8fc620a269ec1e3066e0efc68c4d3786f634da69dc4011d85118639883850ab61c145ca8d390a36118269cc3850e6e11da69bc1e3048534d61c287069a6715ac695c51b0b0f1cdc2ad858699f315a41d086bf19f11fae3f383510fd534161c083450781328e03582068fd71fac65187e099eb088c3108cd381720902651c7370fd532860fd8262965f05943f6831a964b33d40d88ca09647191c4174a9782ba0c72417c3a10ad21c4a3f5c3850fd5208e19b8cd28fd72a5c3f586210c2e20bc4118b22905f1fac310861703762974411c55d0e121104239846d0196380a3f5c7eb050e2c94531856310460e74682882e964b0a1c0dd8823103a34c4597481d873a15a468247eb903a0d143f58ca303762c8c33686051649328e336860514ba1fac592c1e3077e379c6af863703e1207640e8d2b068a1fac1bd8b2514c6125c0f18677107a1e4411e8223050e208a592c1bb164920762a98d350fd61aac69b8a63194620743c887a31a720a1c69988229a730dec1928cd29a6f1aac34a81331a5f34bc3b74d35868a34ae1438823044634cc531837f017209043c78df9073a34c46958b2e9a670e742b184970fea20be4178d31874e1cac1e04ca38ac6125c6514d2f8f4a34a2696c6ab1a5134ae2b48c5a9a530dec0f18337058d349e22480aa9a4b125c3b14d0d8b9e07ca54bca970376282a685c56d01d601ea272c5a509c934163238713195b32b44334d018dda1aec15087c10e211a6e34d84b08fcf1f8c3f34cff87020f0267cc1510e2a37ec0d94cf180061e3c11e4ce18aea398266ec06f040d322e1bd82a10652078c15f8c8b048520ce2e781f08fcf1f9c0da81c114c51e1e0fd835b87320d6c3c387b10f3a20ca66ac5590099334e0f1823d199f0d641604cc98c8e1c3a657c2a106560b02656c7490ce132ae3cb874b035d32a62a68ca38a1615fa64fcd19192f07c42e985cf0e1132561118240992711042364c8b8f4a1e4a644c4a70a021362643c56b0b1132063998eca908f0ed43e28df9108d31ee3a6885698af052c26c49f58892315a101c2031d75279e2b2884690570c6418d815d07bd1dfe17781fb066235bc5948da08dbb188c26c46358ac21b721a8c77f10560d444fa863513cd272625385010d7212fc42f87108c6b210452781b7131e31ec2ad863511f715bc39485888c6b18d447d884d0ab60e2c57c85550a362bec253856709f62c0437683a10d721c4443188650f1238845f484d909aa2b840a583ef1902160464389c90e11321e21d862d090e121407583df0cd617bc18f4c8187161c144e4c6a30dc123ee28d8afb0ace23fc47d8df9100a2fa457089c916020e8442349c98ab60e2c2b7872907561c1c39087230c5a272231ac38b0c6931ee790884098b315642c24a5f819231624fac35110561d7452f89f4989b0ccc1da4a5f8372070c4b188411e421a8c1c984fb0a36298452f8567094e1aac51883870ab618d4382872d0b021ca452e8a670aa61bb435c871110c621943c48e210876136426a814b02a20fbc2428a41090e03ac1ef809f063d27d60e181b912c620ac420875d07260d444fa8a31189a13ec28d8a610ace0e1c31a8c7a98ff0cec1da4c7b867629941418a1f0c0a369c375884d1bf21ca45338c5b8c8e1c4a62cc0c30049315e07380aa98ab0a9c1734801819a18f44004c538a7e11ca4fac1b91056210419a89f4989f113425d4c4d905621042ad882b1cd2210261ec5cd07d51d6e16185938e9a200a1a8c82b108220ac3ae8c3d03721d6c2c9855b064a0d441cc83b50f921d1c73484fb0a361ba435e8a608b2730f43ad832503723c841cc84fb0a36298452f856702a21af42538592988f0be47548710987b20ac420882b0efe279c3ad8f21064a13ec28d8be915f6201435e8c3b909a1ba25f4c4fb0a362bec57c856702a21af47034b958ade1ca42c34b838732159c0a886bd03660be43bcc7b10ef118d62ad8634965317bc10446db8ad21b6a55bc6bb0e221cf4371475b864a20ac3bf875b037221044da89f586ea0e4c1da855b0f921d1c73484fb0dd61aac52f49b58eba29041a08a308eb70c944f38ae106822b1c52789b50eb527262f58148936b156c73484fb0a362bec57c89a9894e155435581330dd612fc4d2c7dd10a92686401874d058d1dd63ba8802929f1f3c42b46358e6618d2424c7330b15211e35c871090831d6c52781c714c520de2858a5e90670bd40d88260905f2cbc0dd8a66905b2694533446188c20e9c2b787210bd6)))) (q (q (ReplayFast.packedGroup 6 0x27402e82d9077e1624102816d02ea10bc5bf4527929a25220bac17502da2df202ec2ed039e002c2938be100b9149e04e85410a760efc14085890a4e109c2128bd102ea0812293c1ab01e20752102c58d16b5017614d81cf007200ec01e814b06c615041b4853b06da0d341a582eb040a1bcc19185890be21794366852300b90bb60e78039007600f42a0853b011e0434146829105da1d4437985890c0a0d2c29386850be20172342c14b06d20db4342475186c60db474c4685864617d40ea42ed839e0b6601c803b06c60db474c8011002620641a641cf8d0a0b6404c86b5012a0bb43a881ab0352026429d89b5004a15040ea8425039d1d5e0d481ab16d1073e2c281ce8ea3151c2a08293051a0efc3278e730842121a327c3630a7618fc2e5870485db06a40d585ad0b5e009216cc0670d0a07520b8c5470a822de202ec5450a82052c2788b7f177e2f1c02e8bd082df093c686405d899e12d40b889f8809f04040424033979e151c2a0805d090e00cc0278b6d02de010c1e581a90356019c21080250b420faa019cb59006601740ea4285835206ac0ed8073004905be02e81d5009e2db40b7810f16b200ce02e80331736151c2a08213175601cc081416f8a76151c236805d00662e6c0278b6d0a823a7c005803716b2084c5d581038ffa122a02ec0331736013c5b685470a7606ac085810300da0174078846d04e63a7c5d580370c9d040e0278b6d021600cc5cd80c100c22d6403582ec8183151c2a081ab01e209ec242405d809e2db4021810b00a606ac03680f1149e0a144258bd880a7151c29d81ab01ae0344021846c8067013c5b6824d0082151c29d81ab01b200cc236404f95b22ddc029804f10b62eaa029c76100ba2d642a3853b015a11cc20284150e7e2f02027c05d16b2014c3b08ad916ee08545ec8bb90b920b645c0804f00da01a45e48b8902de127c5f2404f8ec20b645c085c900ba2d640148103035206ac71f8bc108ae06b40bd80850ea238943ab804f01822f9c11b86308ec31d845ec485b84e601ac3fe8be88ec32b645bb885b0ec22eaa42dcb9b00ba193e1098b5885db084c5d5405d95b22ddc2a3853b015a11cc2a080610c9e09ec139810d175612141e68d3f1782115c5908b9b17b208445dc82ed17a6104c02e8bd31a7e2f0401c8b811a8e216a590c1a903562c8256ccad90a8e32c45ac854101ba121c6a3c42717b12b662a3853b015a11cc6588b590a8203742438d3f1782115c03383cd091606a41b1836d0356351c012803900762e045cd8bd9028a17145f382eb057a12e456c4d478b4205145ec4d3f80ce00f459884210b420fa2658ccb101ba151c2a0848b01ba151c2a082751a5332042434cb1975603742a3854117b2084c5cd85c91962122a5f2ccb117c9193e0d580610c9d33a6207835097d3151c2a08c8109092f86344868717c11d765f4875c8bf3109424241cf8bf222d444381cf119917e62fc8cdd836a22422fcc1c90bf1320603985d897d306e40e3896a969706c45a54bbd836a21b23aec75d132d2d9e5df8b67178d2da62cf85a100492d9e2048bd096bf0f342424b31835206ac1e5803d00492cae2038bbe964f22840da88d09643076401d802495f3151c2a08af781aa121256acad509e52bae0ec802495c32a4c0dd8a0895af17a42ff4ab98a8e15042424a998de62d7a54bc1a902812a360d484e902c1299e0dc890e949f06a40d58f1c9483101c1a84a1f83520da41b6816102d2065418d46c183b61b024dac5470a820f34243499f933e116422a8b66933f2da422d8bbc913b167c0f9463185b607c2314c6290c6216d2308c6110a9121061e583cf08d920b631786270b69206635686af0b69090e2d285990d6108fe1218353047d16e62b885b9091d1d760e2874d8376258236dcdb11856102c6e145f9838e22721c6c41518710d461a8838d0eb914be074840101490d461c6835110811136297844d09790d461c683510db61d342ad882d1cd206e42fc84fb0a362be457d84a7151a02e42ab837f19022bfc40c86210ace1bb41d086b90e22218c43287910f12388464a843b09aa2aac1f7856d01d6121a416c1b915ee2a341bf882d1cd1263e0d884d8905b06e43f58b0107421bb43fc8afb0ace13ec57c8555094e1ae4388886310ca1db43c48e210e8e10ec5f48ae1105a1b824c1c63308d920b657c85550d461aac5638389054e0b9c1728709024604f42e781af07d602b4237474d871a0d44416465b8cb61d324b8c6cb152d23ee0ad81a4908f1c4439e8817866a205a416c55b105a23ec533482d949e282c790851b14c20ddc414c33b0fcd200e35c8c888e9b0eb439146db8e9a0ad4192838d06a2200c1d085691052293c50589b506ee1aec36d48298ad20e842ad834103722b8435d8e6917d23884432871090070e342ad88030372206647d8b0090071fac533474d871a0d443f5855b0ff21d3419281b9141628c45308a6706f61f9a3f5c55b11f51f9e2b38393108d1d365278ac7151a156c3fc8afb15f2155409986ab0a02129c25f88030e9a34a23cfc55b19011b6e1da87730e2117e60db81b9131d0e361c287eb071a06dc414825b0fce1fac40c85f90e620e340db83450db6146c4b8879f0da607ec50f8293105a2c844cf86b90662260a50fc6d316622cac35d833102a2260e6748cdd1ae9) (q (ReplayFast.packedGroup 6 0xe8438842d78aca1b7a0b3c56f02cd0b5641c846e858b11042ae863d08e5095e27e8e06830318f472e417988c6119c2a4416f85fa0d5417d4153808e0fb20a2c1b5038225aa09cc07102ca13a450f413583722c1a081c8e50376229a07ec1ab04fa01ac07840f58c1a0d8c29d80790e2e0522058c1bb138d023e047894b02562572047c133025a252203ec5cd008611ac1f640798a820da41b685450d421bcc39040278082095a002c033000a3c1c2a083f50bce009c32085470909009e06a8175004e170c0258bad0ea22f545f68215049e2eec31886d917d50146022816e805701240b74027804e017454c402780ba012c34385c3048e2d545ae40058066012c02e808f000a173c0b7824f008a01043188027009207c415a8b5717a22dfc5b58bdd177e060425a85bd027200aa002c08f00ba128c002805d10b62d1c02581031695001602e84a3000a002c0358b7500a203cc07a85f516d50146025808f00ba128c0818b8717a200140398bc7099e10445cc802d02f2014405840058096023c02e84a302062e1c5cc802d17a205e402885410a8a0b545ef84f301fa00143a78085080a10443f68bc6800b13440bc80511cf201f403c8783178e3204162825b04e60bbc5ba800502a503f602e84a301e605145ba80fd1799040e0d485410a8a01bc2ed830905ae13bc0b4408f80ba023c031c0631769023e02e816f02da002c2f4404b80ba151c29d804b011e173c0b7824f00820124237813502da216c081416d82da2d5a081c547011e05bc00585410205023e02e804b099a216c2a385410846023c5da442380ba012c266885b0a8e1504031808f811e108c24344cd899a2d345a7821116a1012e02e85470a82012c3b086b50b86193a3b0c3630a76173c12786310e0a1d763448cde8d6b151c2a084a310b6040c2a085471cde128a2fac1ab149d012e3ae86b504aa012c005816f00ba17d425146b58096002c0b7805d0a821ad43ae84a300e601ac761475d8b86062457c4751975a084c5ce46b58096002c0b7805d035603642fa84a30d23170c09a45f580d60442025c05d06c614ec02585f502de093c020863117c21c141df829701d6044209ac687026a1d422fac04b0a8e15042fa864f83122bda2fac05d094617a63fe85410a8e216c24542ed808e2a5a025c05d0b32166c2e685c30b9e172c3ab82ed0946082c145804b0506193a251c4a316ad0bb62a3853b019611ba025c28b050e151c2a082ed086a17a439d85f50336012c0858e2e8beb0d8c1b4836d151a0d2c1a682eb007e0444291885b0d960c8a2f4c36306da147c1a682eb0bb303ac01f811085db2d5c1a884a3177e0bb42058bc682db05b45da44cd899a085c10a8b8e899b2e841098b9289472ea41098b9885db0b5c6408b8704e60bb2213cbc708162efa142c5cd07c905c637983c082db08545d4406396ae085c5cc405d80c60d4402e81db00ca2cc4047816d0bea05c20b6c05d10a6151c2a0869102da123a0b8c6b5179905b603285d8811f1a1c2f487f080bb018c02e81cf0d0a05c2031c05d039e06a42a0853b0356018c0b88427085e16143b0816d04222e5c000857d030e26d4102808b01220304012808f16dd05b629d85410b0a2e9c5d2857d030e2e940d481ab136a08140458091018200945b8808f81fe21fa031c05d0a8214ec03183cd084a0a142c28039011e0244102818702fa2df20a2c1ab0945018e4298ab880bb01742a383630a820da40d58bb50d0e05145b98061021a03c413d8063053a0f0441a84270909018e030810d035603c434382550502018c0b68ad91d4105b65b28061021a018c01c8b7b035a13343ae8e3715aa2e140b6894915b302443024063812e018c04a4ad580c204342668bb115aa06b45bd80390316025256ac10d12ca115c5d9414580ba05145da484b81aa09fa0a2c0dd0a8e150424585c30a8e15044258144949f0954068484b884e121a12bc5cf04ae07ca031c42f00c502ee05d82d98372071c46840bb917206ec48940638352150429d81ab012616143ae8063136a02ec01241758bd20fd20b8cb9904222ea205dc1b7038622e2031c1c50eb9017602e8191033a15042a2806302e2170c2138ad5017505c60b88063079a01740ce8175177e2f4442581a90a8214ec0d5858505b20d440488025136a15f45e649b590f625360db88cc9097024c1a882d988262f320bac17100ba064401e8421012e04341768b8680c705c40ea810d0181017602e8be102e9017602e85470a8201840338063170e035424741758a8e15040ba82d90ec3151c2a0810d090d1ad65958bc682eb01740ba8b870d6a2a345e8876101320d4401e8bcd08262efa3b0cb6b17a2151c2a0853b084211bc2c28bcd177e115c2be8a6d036a27da2ecc8530a8e15042ec8273091505d60d4836906da170c123817502c217fc3b085e906451d861a583bf1715073e01d816e82eb18142a08545084e10bc277405d839e017430681748a4f3a8429341758a8e15043b0803900760d8c2a0853b06da212c0ba4761813a0434245405d839e017401c803b0ec20d8c2a0853b06da212e2c483bf069a1bcc1754761806e00f42a3853b02ea0274086846f05da1d4634385c30c7d1a16343860485db06c45ba4175801600e42a38541011e08140ba842505b30304243405d839e00e42a0853b05da) (ReplayFast.packedGroup 6 0x9925c4cb8904cd0f6e1ed81f50b9e1c0a72bc01d002e03c2728ce0b1d01356e6ad8bfc9c7f099c0798e3e9c9f0e9c1c2871f0b8a392e2e187029c8f0cdc68c469d823a1a741594e3f9c5a0a62133c2671c4706dc5414cb187361afc6588ea9101d19e61be867884cf099c71e46798aaa19e2133c3851c46163423b826705022f3c140838508ee38ac71886470d762dc443288670f621e7436cc1fb06621b644074d67840e1b7c037819e84cf0e142c684771c4638c471f8e4704ce0e946828e1b1c5e078c35d8d5f1ad6350c6b34267870a38fc72384771c6238ac11186470736099a723c1b71ac138fe0db8a1284cf2dc4433879d0e92099c07f86729c7b070c0db8a569c771cf43744e3984c61e744338b709c6306dc5244e2f836e28e2715c1b7144d04be0a8812e9c53056c03081a48ef30a841948569073e1afc0a8880f0ef206ca712c329073e2032711c0f31cfd377e06a8e7d0b8a1c0a6b2cddf1aca27426efc1291bbd38760f18aa09c371824419870297db1a8c5f64e198c8e088c3ac4075880201d270ac39907422bd2708c22306f61d02707c4470c7d38363c88741057208f20c0c38b0301381e1c583709c0317443584dfb803e006407846458c8a19d26fac6bd0a021b926f8c62d0c7218c234bc3970d2d37be2ba85b50c62198c392469f8d3e12b4159468f8a6a1a3a658c565196137961fd84369bbf04b453a474586b20a7c3a24d538266354a6ebc2ad0639372e31987009b7f1b2c14a4275888209d42454db790c6279a34cc6990d6134d630b8d3496ef0eac5bb46a78d4e1aa42cb4dab82661aac1614d89894e12f240bc501102d35ce6fc84d09acb04a409989fa9ac71aac55e4d618c2e188472e8a6c979f2f3c554839b1585357630b86211cba2b6a15bc2b704751d1618d835783f2098a097c39b0d7e3aac16b4125824a04bc3a242698b9207d2132c26906ae09926adc217191d2f860f18be0806b012401a432d865a2b141998ae4865b0ca41968ace9aa738741614d51803e00440694041808200fc1714af19aa22bc457a4d518d761af45a04d4d8e5638b2349c3770479197e32f86929a970ddc12040db81b6174a6a4c2e7008a0b926a3c02100260342698c569066214b2693c18b19bf174c01d82e2999f17242e282e896f70fec2b88b7a8b5716ac2d186d48f6f1edc42b4cc98462349a2e9c2e30ba607ca658c6bf0e29316e33086670b69315e2ae86330bbd314e5a58afc97db185c3814beb8c4613525f4c4ad0a912d760fc83188beb07e42fa48158916029422388148b6f174c2db82e28ca71a8c5ae45d385c6174c17346298882122c329862897cf0b942e7893e97cb1574319870897930e9c5e44be181662f76111823a8e5f0e9c3978d0497b31cd41e04bd58c8e0e7c70084d097a315545e84bd3873e191c1334bd18256143c2624bcf872e0e7c57a468d8e562ee467044d98d7a129c280815109b109860fc82608b97172c2e2868c8caf2e941fb831c8c53122c32b85b50c5217442364bc98e5e2b625dcc65d17712f1e2808b14896f1b8c25b86e8972707845c9420382b2080a5b8c39716e12f062f7866a977f15d439187210cba18c25dcc66310312ece1c386af0c721c0a5d8c5ef15f219aa5d6c45109752eae1fe80a4907320e42da427f8cd209fa578c6b915e12e9e24084f4974b0a9c18c4095806e02525d0c3fb173b15c424247f18ae21fc25cdc1fb15e52e5e2f98b9580d6082a2c8c0610b211c7e2ff8e7d0bca1c7a5c9c12305c509460308251012d2e3e24e8674971712c42a44b898c8233825c3c86905dd2e161cf89e688bf10ec22f4b81845e20e25bfcb291a821c7a5becabb03f62bb25bccb2916f116e603785b896f7204c2784b798eaa328c0524b778d961c925b9c37906ee284a5b8c6bb199113761f784dc8bd30e1c2f482e28fe31fc42784b6f888e197430a4b6d87f610ca5b5c6b318ad2da637a8e0b10312d7e705814896bb07841724b5980ee2b525aac6f305d12d461d58ad98cb22b625a7c57500f52d363198e5c96970fec052445d87aa11725a3c1df10012cae22d8d8a964314d46294af9845e0dc257bc061012d2b662ba8722860f03bc1834ad58a3a069255cc4fb03492ade3ca877095330d641304a97865e2922546c06f0415293e0a889fc943f0dac1b082e4936b04ec012497193ca053c578494b85561a8249fc2e505ce24ee02281f290b724ec49f85b49073111c30a480185520092318c6c90c611fc62a184848887110c22282348fdb14ec2a3805308e50bc670982f106e11e0e14f836b05ee07e413f477d80823af21c7c391071e2aa23b0c2ab06e11d462ce85990da91d3e2f482ea8de30f3c5af46ef80860fb236fc065040d1b661ac82628d6b02a411a42c985920dc2349c6650b69193e16482588c631b142da460b8cbe045a2f0c0410bc117d632082628bd30dac12c45db8ca6195c2da45bd8ae2122a296c39b156d1136296844c89e7156c40044d1873e316a16ac44105a9095e2af8256828b06f40a2449f875625c2089c40f093d01ce0398112899f1bc430544cb8dde1a4a21fc3c7087d0bbe2b482ee85af0e6c16b44b58ada01ea235c5590bbd119e2e9863088470e1469844118ab62e521fac0710995054e2e8815286130e143be42fd80e61fb20fbc04903ed0bee667823a85df))) (q (q (ReplayFast.packedGroup 6 0x57407c86f1033e10e409e80e70d82009408fc1d9182101ce1558341054e10e407480e7021601cc0d3813d02761b04608889d09fd01ce2bb8341054e0e2429086b5079a11fc23d807307fa10744da8c8b1822047c2ce81ed0d9e2e5235ac3891d4a10d470c80a11cd510e61c480a50d1e04446408e190d5e39b2155c2ab087226d46f288ef06a212446e644ff834e304409e8aea887315dc1d7852f040e147421c810b136a0d442488dcf185635ec637821308b600040508db0887315c41c4868f0b7a399c2a384471c262da2155c6d301e20aac2fb8ca3185e028421c84fe8bef0e24052868f02221d5470c8c2f0d5e0b3c16d8e6c855715dc1d786d30a4239bc07480e7194617dc6738389182205b40508435079a11fc23d811f0b3607b435a8800823f0e2415581f3127e04f437a811f033d39be1c48577014a1a3c0888e67079a1d5470c86af055639b4673c195038e1b4c0dd8a5b14aa28fc50e86b902a207ec6734e6d982201040f94e6b82a60b8a07cc13b01f1399e0528bab07fe148272cc3af06e138fe2b884f09b2701c42014839802a002c06842ab83be0dac1558838881736342058d9297232e441f34e398b32100a70cc3890e112da61c48b690e1101ae0358e189acb15dc6b245f787fa17da716c4a1049a0c0a256c54f0a9a2c0a07cc4ad01f1386665183f70135385639a874c9aff05745d2473f8e7e0f943b385d105d135ce2e285c905c935ae2a8854f0a9a29a25c8c049172135962c68145037625226b1c6bb148d247e2a7854d123d2e5615385d3031e0c7418f83a9172935761c488190e11353e2a8854d12cd2e2e2ae846c85530aa41558b8a8e7b1cf43754d1586ca0baa683c04101b13306065802499670a9c1d58318882f173c20b40f9855203e2078c1bb038e140c52a400d801a002c0784b2b837622d241bcb2b1b2d144628888369917267c01949b5838e06ec52844ff86a2071c0dd8a53147e295427f8a508163071c0e080b089ff1af427f4513807226d404c42d38a260b4a472c0670076025a169c50311c90b2616982c8982f0a9c68a4c119822322c1088217182d322e6b782131841304668c8d07042a3042617cd4f185e084c6bf4b91870e010c023874e96fb100c2d284b095df04ec09e830693f30aa409d812093c701a40358ba48e9b07140e3874c9003384c400837091df14441a8480f872e203a472c50b13f11e962af84d48f37005c00581468f2b159c0a881b28d3b124c33b44519ae632520a1c7a51c5a15d4730865d0cc611440a18add051a2a2451c8e2d154e0e7447788f30aea3984331865d0c820e9c390837f0d3a2b140fd8bed0f361e441c28d5d029232542ae80b915b51a765db89e282871e9471685751cc219743318451051a0e143d28e2d0aea0e9c3908e610cba198c34e814316fe1e5451388e911ca2aa454381e31c36393c0a48d070aba2af45be81330172188464547958f4a0e9c71685751cc2197433181430e42190419b8b7f0d6634d470d8e1316be15741ce87951516284c54e82a106fa04cc355880f13460b0a3cac1e306f6088c5c8837b14922bb4577869502661e525c8c1fb17221d620a1c7a50aea38b4730865d0cc6114414683850f4a1d7c23b8e1b1c9e050c6b28523196633040f18a9f0a022a7234eca810f4a38b456085751cc219743318451073a0e9c39086b30c82358c579869d06520a8440787b30f3a2fb41468aa09ac71e945c48bb78686108a228c26712f226041d387210d663984320845116fe262419482a1072e07ec40787b30f3a098c1328221044625cc1c181b11a6a393c1b8831319c91146133887f10f626041d387210d661d7c4d9833705320e0c6b183430ace37c40c081491c9e1c0c4d5854b1b3e2edc4d786a30fa2129c28086e71b1a1d1c22885329ac7099c4c089b312d6255409485071c9e050c2918cc09ac320bc3108cac979f0e6c1bd86ed1c311e9671f8d610f4a2b7456f8ac51c2a2f3a5f6c22304c52f3e146828715122a9c32381fb044638e2406c5691ac614b23d2cd611c7e0a341438bcf0f4a2a0c5518ac315ea0df40f1822306520a840fd83851c3608643c58b9f00051e9671f8d61051a0a1c3d28aa9150e15a41948d6a8f4b38fc6b0828d050e2f3c7338569070a386c72c880c8f2b1dc43b787950f4a08f45f682c6901b2a2c194880c9ccf2d0c540869d15422b0457986ed06fa088c19482a106b535866b08a39070a11dc4f1c1b513c5398e2dd88331d8a0c0a69ac53b1a6a00126efc1b513b135866b08d69870a11da6b0ca4f1c7e0a1c1468b9b1ad2289c50985690446078c1bd83851ac208f46b9cd730f1d35a65cd8e3f050e0a341c28e1b036a27644ee81e30c8e35a46ef8d5e9cb3078c3238d690bc6357a71fc26713020cdc71f4e4b8c4202e411f4e3f84ce26ec2b489811c7e262472c828112e635ae0f183851c361aec6b5852d1abe1a8c72582469cb3099c4c08989137615a41d0880d12f138fe133838508ee38c64b581b512a9178e73e85e31d6938be4f181b514712e6e5408b89836a27fa527ca01036a2a0a188c31104e125c64b8814d149d1a765cd8ac086270c4c34e42679c7a38fc13383a707060f0414083251c56163423b8d051c6238bc150839703f62e2472c87b305ee1acc35e87210ae6396e0db8a7a9cb31e343ce821d01f6) (ReplayFast.packedGroup 6 0x13421e7c8b90c690f3619f842287971cac730438d867e026a16ccc390426361a155ce55195108d61cf87c08047008c11a83cf00360f3424285710c060d4211ac235079a008c00985a70b3e0f2c15585ad09fd0aae1498235846a008e00d86f0804310541a8401b8042004c01185590036210433d8eca8047006c010801312ee006c32c80230042004c20685a70b620f2c48d888b0a36147c48686cf07a21ae45e1856d0ab6382a011c90900460084009801b081a222c28f835105561a04086887e8557008400983cd079e3a42011c0230042004c1e683cf1d22006c0108013081a222c28f835107960aac341868107190aae2d385b10042004c206888b0a361b3c06e8641033a064c04f831f037222c2011c6590035008601184ff0042247c16c82ab0ac2190441788690fca15fc20484fb112910262bf840906a10f4648188fe85b313fc16c849106a2008c00d83cd0796024c340843485b300840dd88c08557006c16c81bb11b500861e8801b884e1fac213801300360aac59380210e5634d2439c55d0c7d16b604985ff08690e361c68dbc884f16b42d384270ada19ac4398287017521ce213856d0469109e2d385ad0cd60f341e7827b090d0ace2138b56846b004c011c1bb038a21ca010c0230b620e9c3958385050e341423b82b30b5a00841b8828d0469006e2ba83cd00360f3c0108e8b090921fe1e683cb0db5180e29086028bef1c9c5a845d3867e0f0216cc3cd079e15d4718401385b2244c00988d0881715543558e0887a315742fb41f58816308209fc72b0285004e49188a111d20f4447985d30b4e167c011801b00260eec1df893305260a3c0fa820b10fe351c46f81e30166310c624813f03f623e2499c923077e24ca491c8a111d20f4447985ad0b4e167c2d8892310b62e9439589450cd6191c2ff83371b412f860f18e46974b248c499c3d1028523e623b88f89247228447483d111e60df42e98293051e2da443f88df12462f8405985571955228645083d10512050a450c3d111e60cdc2cf801303ea169c39a85ff077e0a0468c81e311bd0f466e28b270702169c00d8345050e082c1e882a707462e94450828d1a4d0f4600d85a7050e082c47483450b6223e419881fb12660f4421186d087a30cc41e683d11aea1aec4a28573114213bc0c984f8926723e42d385b112661b5435e8d749143169c2cf801b00260a1c1058293051a17fc0f98c108ba7174c450492d8bc2304248ec94f0dd5228645088d08dbb0e0462045d38ba602ea2fec38905cd174e2e982930bf9174e2e985fd90fe06dc46845d38b3e16b467885d3051a18fa2e9c3850246167c00985b10bfa1c0c2e986b08bfb33c449188d10b62167c2d385ad10b633e427d81230e562514496813311e60d1414388e90cd6191c2fe851d012615a4499819f09a2129c35c814b0db917f62cf85a7079624742fe83d51b7133c646881231cda237c1bf8e671cda237c1c28013068a0a1c2e9842311d22514376839f044639c430b86f305d20b9c0f0829f19e139c61e783cb171539b61e783cb0c7a033423a45d387020d146828365051a174a67cc8d1024624b40998cf89ccf23cc099892c99f3180c48e88d119f236d46e2c1b710fd36d604981a699f323cc1a280ba98830a9c19f82e697ff0a9c19f83a306312286496812b1141260e28f835091970bac0cd82e4917339542bf4895879a0f2c73345f7879e0f2c4c1440d8bee1034736858a9117222c44a81b51171222e0df81b9111522c646d88cb19f222c22fbc40d0b4e167c2ff443181ee03ec5fd441397fe0404620440d8c060f341e5843088130f342fb840d0812104c6e146039b6a180c2fb840c8c0736d42098409080a169c2cf83cd0c06370a484c1b9038621ca206c3cd079636bc2068db09207240c1ea8908964f13fc5934db5880a169c2cf83cd1b6a180c6e24db5880a169c2cf8603079637342038db48bef10142d385f69cdf15cc2a44e6d8cfe1bc2420c55910811bc62b686f09cd715b42a44d7f868235fa733c093086538c632c84849c3b07040dd89d2961329bc0dc8b089c2b16642d1863e886310c41a84de5892226d2673c55b19cd09de02282769ab716346b28e30932f1d3471e8997037225aa3f9c0b10fe634260df81b514ad339e1c28ce6809f09342dd40298052013a67fc3a519fd306670e8adc982b084460a49e190722782609cd091826308c1088c189a13356c10b82151a11356e68d82131ae134061c2870299cf1cdc382464f870e0dac3274cc986621baa5cac74910412da61c2873516992cbe0f1800096570cd43f341178c56045a575c3a113cd2726395875e8f831bb411187c109a1136e35c84da91df356c64e44698412081c2cc8468913b07bc0f8800b0b323c3226cc56709b11e561cc87948c1708cc30540ed81da33223acc3970eb10bee1bd82fa908f15944e4477f84b61dfa411c39b1a0120061bd882281eb169407a46c180e22cba35ac395108d17de2cf860280e71cd403980b089ff06ec0e0888a88ff13a46c9444985ca0f7417144398916112406c40738d0601ca155c577017507b60e38b2a81e3005400580d880e73854393873507121a24345828b052201cc2208b8b0aba2f942ef80cb0b761abc08583eb014a16f4640841d01e20d0460840f181e217da039c2ab054e0d0403985710a5e)) (q (ReplayFast.packedGroup 6 0x434008854103aa01744618d3f191622f40dc8900802321ec4438181003e076c087810d0b52168400885b303be076408f829704fe0064178837307121bf437d86f70bbe13c473485ff0862024c3fc819303320fa40448a5f060a32e43c18da309720af463081ad115500660c0810d023e0a5c13f85af0b5209e439d80a50d1e16a400880191012109404c87f90805047e0c081dd03be047c70341db910e0efc1998887077e060400f810d10f616bc2d4801100321cec2ad8e69033a02641a684250712075405282791c25007e43d88870302007c07583b9116a16a42d081db03ba077c0ec85ff18220efc7038296877306041dc88a6803f21ec443801f112122d60ed81d911ea128a00fc18103b600440ef81d9003e042c47a84a318220efc27884310ada22d44638ef901b1231e2b685a900323ab4761851b15dd22d60c0810b0b5e16a4008801f023e09e403d80d8914f047c14b489182220602443c181110e0a3443d8891021a16a400c84f108623b2c2c580930c9a146c201488790f606042d485a1114e043c2ff88b5110e061408184f0910f16bc2d0863f110d230e76185a10aba13dc71a48b583b223d46af48a790f622462d485a103b607642ff82d8910f375463c8de70472116446e487b83020a4c3cf84f085b30b646af427f83b607741d6827e90df19645a74783920a249c3f3892e830f147c73441818302061c43781bb0f3e21ea283c55d0e110c5635c89e70a0e38ea187c315061e0dc226dc56509b5102e099840a8c2b1c9c30a4409874610223a2c37b1c191b661cb86d886ab0d543a2436586ca1e0a3e0c5710f8122161428b9085530db41544883849e38b213ac27304e920b61d5882c90f3071471e46f187561bc207ac5b301e9045e2b98e53022e240a43bc57312061c8243ac57310db0e141d3885b8e5624241e546d18e4e2d322d8c2ad02aa3aea2b7c7290add10c621881b915c110c666e88b486671ca4278410386660ee42d483330b4217fc3958737070a06042d781db03ba077c0ec837109460a1c086866b17b62dd45d4825f02050cce1c281dd03be16c41998181050e0e9c21888d703761f844a04431874e0e8c2d785a90cd616842d986d10bfe10c435d8dec886323843238dea8667234c2d785a90b4216cc0dd87e110b506060c3818110f206e44374181830e21bc0c081bb10f5060639b8181030e0e1443785a903ba16cc0ef8431110a06d44368d3910ee1b4435d8bef06e20e946fd833310e910c60c3846117790cce12d88830b5e16a438586470cd631f465281ad036a06c4666858b10da063c67d4187830e07144a64305866623ac47641ed87f623420c4c5191cd1061e3f087370861047e2d785a904f20ee41ae81dd03b20a0c443818704b2043c06684f10b5216840c48729075e17fc448811f03da0c140d88cf6912306e445388d30c8e235a0c4c8e3122a22d448080a51012062432387eb122d062648a81db031235f40da8493130622420c4c5a90b4207640c485ff1ab106261098189186907b60ed81d91802326c1098c90830f095444385af0b5209e41dc8019014a1a3c08881ed1186024c20187f9030d230e052801100321fcc04c84251011221e14183b906ba042c0ee81d904b2243c0f688cd116a077c0ec86f30df206fc44387291cd21fe446588d709f6230c46388ab0ad2006a487c1ed0c2e06e448788e3122a1ca440e8916965732b441748eb865e23aa593c49306a12bbe28f840295c306fc4434a67929e1ba247ac5a90b4217fa278c1ed030f299c46641858ab23b2a0bfc4f102fe06140c38c0289e313c460f817d180913c60c1817b196d10c607984f0882710c420941818022007c06881811aa10cce194833311e913c627881b9038621ba278c8b5036e21e2277c4ef09e21acc0a58c46823f076c08f4a5f8b52076c2d981df06320c7c1d586ce8c4f1cec3834147828e067a30ac62714be1c8c29a853f0e0e0d8430a4a5f86ba0d9c38385390c2925163188e4c92671b1c38e492393761aec4c4491f8ae20fec761491b82a20cac35e83991c090b9e153834105cd045e1198116922714341ea8553098924361ba8b2a9213052439049038d8e1b0c1fb48ff87f638fa38ec5730e3923e639483890e0915be2b7855b0e42052439148f3821e3042474c6630cba0fda46fc0c103a9236e048808b004923464098ecc829317ac383860d0291230630685ed07ed22c62ac8588914305540ac80c4888f15d4223865d09151b5636a8c170d9d01f6021807d07da22562e887088027004c6ae488b80262d1a43fc01315dd144e00985129083004c6f8482d802637ba40cc01318b5197e009865e902b004c5dc4629802618a23e0c0131029176e00985da8d1b004c34646f180262efa183c013060d0bc600982f08c63004c31840f5802603d235ac01310591a0600988188b6b004c52f41e5802607920a4c01302910fde00985b4804b004c012431d87ee0c74103467b8642377c50946038b321b3a2d8cd3506e116b61b5836105c5109e2138ae10b4f06e450940c580260314660459f80fa38043844135936a04d453644ff9426188454044278376071c5044321837607044df40bb86820c82011c3751899006e35c86b48027006c01186f10025008e2bb80230175103624d88b909a10e361d1838c88130cfc72143d18ac2) (ReplayFast.packedGroup 6 0x22266b18a7e910f0cdc375487d944a07ec523424b848a092c1b8476181a21d8243ac353020521c604e8c108d4f0484012405780ae1a9a092c0570249002602b80088f7b015c3de47d980ae3cca2cbc0570b2d1d0e02b87428ec311ac61e8e368eb710ec239475987a612ea3a7c7610da91a060e284618e9e1a043ac84611a72339c4db89870d4634c23acc953036a25a2303c60705dd1d3e4ca81b912d11a064d981bb12d112f631e85de879307a417243018d4617f202bc3010376015a1e3c2230eb10f0e32e868082cf02b462b405782ce015c43a891080af059c495830102ce015c44f812b0aaa0f0c1e483c70ff6143c25e43c782ce1d3c3ec894280af0c042aa805702ce1d3c4a186ed07920f1c1d188f70ad21aec3dc8b8680af059c02b88f1060215543a789430dda0f241e38d050e6a24f42b481b70f7221f443482871646239a02bc3010aaa059c3a789430d5604cc02b474f82ce24ac43a8911070a0e9c39583c10eb6227c1a2834311e21d3c47b475b836a0c02391c3ab0d8a1c92307c4ab12950da6391801906ba0da42a4860f0e0d1d3e180855506fa0a84355832b02661d6c438465187161b1c2da827f0c7207a43a746158ca2185243ac1b9060121c618083c3079204cc261481987f611045ce430182ce0c04467405787860f2402b87d987920f1c376887486030c0428588c48d6b304414885ba82931c5c0a44533880238fa273c7110e261acc320881889af1b2c5bb847909f10c060b388cf110e0c021e2c64101d6145a180c891116e059c46783010ac21bb41e483c7078a1cd446a87b910d207141e88871050e22a21e2c38502ce233c18085610dda0f241e387b910d20bbc0e0888908ee1aec4574301860223240b388cf07860f241e283c711b215cc2b18891116e0e9c26b872b0e4223140e0888909ce14cc3ff84bb1a0a1aac45644e79796139c5eb44d78a961ad2180c88d09ae0c0446c44d7912222dc3ec84d702a22edc45744d7912222dc4468167119e157c3ec84d70e56108c5eb8195171922460b381c7119d223e2ba86b4911b059c46788878a9a23123ecc7d91111210619286e4907f1a8c39647e98aea00420b7c1fb02dd1f660b381c1119d059e3f187e90fd624641d087d91216059c41f88fc8b0f15b42c343018dda0f241e283c70aca1ae418047d9908215ac3ec48418e6e210243fc737116121ee39b818490831fa4420851b112606d445b48418ad6212226bc3c9078a135a3f4c7eb10f61fa42ad8841124a0e5441f892110fe39a2420c7eb110e3ab427d81b911b221044644887837e3ab428d81b9111121fe3f4851b112e072445f48778086380a41fc505107d21262ad85848fd31fa443f884910ee1fa4443879f128d221e443855b0099221e3f4887f8372235243bc8770a361fa443f81bf114521fe2b58ec090ef13ec3f488410f3e24d243ac5690f75210e1f383e5001638e23f4c8430fd2154c2ad81bf1cd2226427d851b108224a23f4c8430ad21bb4225816707860f241e283c70f761fa443b8351083213ec43a487b82ce0d4243bc167164d210e0dc844b10ea13ec0b383c307920f141e388bb11b2124c0df88890a36231446485530ace106439487e90f762f8c3b28bc48f871f0c421487590ea21dc2b481b90822236243bc41102ce0f0c1e483c5078e06e445d88c511b2124c2a986ed0f761fa4286841890eb06e445f4873875a15ba436c55b03111f3640587cc90b72e8433f843690830e5441fc3c9078a1ae44f3856517d5127e1538341093d1f463c48db689af1f4440384d682cf156c0b3481987f608ac5d04815812604420b3ce6909f6146428f81670a3213ec1e183c9107e0fcc40c81bf1082205442d81df116e155409584bc90b70f0c48c8ce70d462f4446c48158ace2054710886515d5210628c883f07e6206427d8567102a06fc7108865120e077c5758930903324a44208818907f146427d8807107e14a440a892910831554464483f8a3220fc2b485670fd624da41fc80709f60f241e38815125220643fd87bb0dda24dc0ef81bf121520b61d5856e903313ec1e183c9097a04ac464481587920f140a784d682cf0f241e2889b1132159c40a880709aa136435986b9111e22943948166902b20542aa8888902b0f242ad83f307861f4425d86ed0d461aac45288f9111913161c08e9a8983130429584c48bfb0a9c2fe47d1878e0f243c447c18cea20fc41747838ab61c2237ecde506a11bee1bb83b480230e9c1c2855d00211bde10982171ae91bc611880aa891315b4244409582120252008c01110b51ad6008886c8d1b004443a4681802221da08bc011022d197e00889448c63004446d462980222282306c0111181176e00888e88b6b00444814149802205222b7c0110add031600880c48027004400945b3802221fa289c0110a2516be00888408b53004441645a180222062278c0110cbd12e6008881489070044314443180221f021fbc0110bb50fa6008868c87730044378430780220c1a1b9c0110c610da60088b5e86670044598430580221ad213fc0110d0109e600885b483cb00443e841df802207920eec01107ed0096008802483b7004430685eb090639420ecc991030306e44b2411f8aba372a081c39f1bfd01761118bd2803f21cc382401986d21504391401190f6040c0c0801f021e))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc3ca864114f60fec28e8ba11bee10cc21b822b0b8e16d225fc42709fe289c11184bf0d8628e225fc49f07120a9c1a08a7b14ea154c28084a712121e4425f8b930d2524261bb83930f8e31fa329c13b027a009225fc79107e61a4c32984be8d87088c1c983350df61f1c3c881e30d2512e632e84b90bb616d43074643845a27d230cc6c30ca2224c5c045e98a3a024c5b644cf974237dc2da822a887b0ba437985e8845310f432186190452133a483ca930172295a482cacf04420e2446d49038ad61f4a47fc6470f8123d60a889c48fa7156c3e944518ad211423dcc8f50fc606260c4879f11e9062647a87b9031123a61f9840a90bf279c42f88e88f731ee429348fb95d61ae428288f990ca1d1c37047b98f7224022d6c5670a02129c2d647b98f7227a447c828313b523e62ad8e690fd627cc2b483a1138e155c1c58b230c8e218c43383f30e9223e430b87830d4623ec1a888fd892619d247dc4fb13e621b44f589ed094e2eb422f48f9903a27ca3dcc7eb11f20a0c3dc48f991f2185c0dc855b1cd213ec1c587830d46275459188650e8e0cec37548f9837220744ea47b9837227020c4c9030a4e0624480445f8aa61f420c4c8f511f223f447d89db0ad20e844eb862111ea156c2b68e6901d6271c2ab80b903120d44249869d0ec620f432087d508be122a0c4c4fb0ada06244f689eb0d72279c25387d110ca10ec71087b9090d23ee47d81b90ab623e41bb862106760e543f383b5139e23fc3e548fd91fa240e4f481b9139523f647c89031202188447e4903903a24064f881b913a523fe3a4818911ad23f64eb88fb837226fa47cc7eb11ef27cc0dc89d48adf0e242b748f591ea356a407c33103f605bc40781b1153123d63f9829311ee23d236cc8670f3a21943d886d891ef1fcc14688f191e223d62c6895491e31fcc14389d913fe27744fb86210fe627441bf80b9192a1e3c6fc879911e22c8c50048f1873a088c2ba872b08460f2c0a1833f0c8232844f248ed8d72273a475c22111b51f4637684a70fa123a62808d888d8b231c5d0469f8ce2116433a465f87aa363232ac7270c2a0f642cc86548beb0eac39285f506450d563598354860b1b141b983050d3d195632a865e91cf0cfc22947b987de13522d6cc4f0f71091612285ac91c708c446d46778cee2082470cb85143923761438d5a8d3302c46b282870d31236e1d48e9a91b31c9c32d46778e9219da468c0eb16951a6634c81c111a11a6634c8d64919f2e542bf46999cea233c2b980b10aee070414983cb13920a34320867b0376387434c89c491af1a741a84699892e1a646fe839703f62fb2467c1c1119e23460dd89ca919f39d446881c1119e06ec4e98497164621a43f288cf0ac232a44e648d58376270a469c1fb03c6343a468cd65052602c2467c1bb13a91c362b088b90e1922863208b4a8bdf17bc546482594de126c52e4813873622820eec72703b9174e27285d287870f0c67044c5874613123fac42110490256030809489df0e6c27742cf873e1fd20f6cb4b059e17ac0f647438e4e18541c483d904fe14dc381862f060a16d44a543d9871209fc38243d787b20f5c3a144d787f6075426b469f87121abc38146998c4219ca308c3d5083518361bb885083bb3b2436181dc879f15841e745d39d6e18321edc3a30ba50b3e1fd81d507f615c45a5869f03d7204c30841e78706093c12282cf0e060dc40f581e70d310b3e127824507b60b3c38143c3874e0f0a466c3a3055d14d629a8eec919315cc5bb48c7886e10cc2e38e7c8eab0fec0ea84d70ea923162b88b770d962e9a366c22d0155135e2b8869f014a121c40984f909ae1b3430847558ae202944098eeb09f11a7e1fd864c8cd700043358c1d042635b2335c217182916e60008d95042235ea167c2cf06e115162a2869e840f1d546518b29040e35042dc46118c2219aa34fc69f06e116561c182450b29077630a85b503ba195438e48c38a3a23fa331c6631265196e2b9865a918322d4183488587ca174444247f187f61fc245fc3d3060522f62ae801289e313c408b48bb8aa21534529447988f2107a45bc6ab12b922d60d48be89157184c5e0408f811e259c4a8812912fd1a862508c3d04b1135e2b984d6843714dc10d415b89561a8205dc15d0175055e0ad8156915307142bb8d5b132e06ec45588a912ba22c61a28422915306ec0e28577132e22ac1d38573066e1cac4e482810e42259c4af88a912b522ae2bb8997050206ec0e2896f0aee356c4cb88b112ba0d14147896d12b62c8c43387490c8e1f0424b849b0ce225944b186170aba147448f88ab0bbd22c60dd81c512b625bc2bb89971ab6158c0dd83831c4a0cdc4af84770e6a25b4591864710ca1f043a3857d092e1bac41fc83f12c91b6635d86d8901f0cc440748af86a222b624d8e6491531acc28588a8915738a475948a98d560a8466487b7101d229e0ae838c89231244732415782ae00923dfc3370f7d229631a86bb06561d4a155c2ab07a1228e28e80250c6223ea450c6bb1d5618d243ac64710ea214244fc7bd0e6e11843408e5a84cf071413347bd88c2070c3de489b8a1a1aac37548998a1a1aac48e4897802e100a15bc79106ea0e4411182b71c21224e31c862d03b9187630e867691232c6435d8ae2911b147c62c47bd836e29523a1c7430f79) (q (ReplayFast.packedGroup 6 0x8762b4837507220cd430687e70f8a1f2453d8df90e8e057410dc7130c820864531889b14e9080639385751d92080434780a50be20da2104c37704462924193820914f61c9c56c835d03bb1c9c32c81dd0b9618bc38142098542054435e856712362e0c3d787b501ba19643a0880b014a14c426e412585ba17dc09281d30b4e01d40dc8a49152e29d453d860d0f9a136203ac72700e9074e0dc8a38824b17dc1c78b730e4e0ad40dc84271492088c19382a110a21f1400181fb03c62ebc2348b9e80eb198c3a140578c2a1c9c32a8ec70d920c12016c02d02690106092859700ae0a8c160402d805a1ee4020807505062ac403a8a570aae0e2c58d8b2310ce1d2443183f310d215a4323870b0dda1cec36c86751656074c57284930c2e1e2457e8703094a1a8c58785ad162a05744614075852e2c6c549862114ae241c1bf8b2b0c8203ac104824100ea0d6457283310d762c3c09782ef162a218c46887d508ba2bf2104c621165619043c787911bf220f4575869d18a62c5203ac0051a6e24141204041805a1ee43a78075050601020e9c7c1089e19c2020c33b0e161cec0208074831b289c524815b8c8e055e36c8b7080830e2c2b481b9144e191c59186d910ce21ac3e08a490e921f3c249867105ea21d41a8845506822ecc15380dd102a364402083ec80eb1d3c03a829681eb1bcc5f3407586762dcc1ca83b50f8a1f2c6fc8749105e19040dc84ff06761f9c34e8a7b11a2298a016c1d30f7208ac58e8283156203d4572802d03f608241a38b0f00ea030c58a82070436056c57e40c38d7a087203acb0f05062ac4359848d043a2c5407c818d0192030c13c8157010e01d20c6c22f0d8e004c29b85b503d21abc1c586430c9e1944465818d0a66194a10ec33102a2136470f816e84132b941988ab103f60eb42cc820906a635bc3a886050b8e17a2042c9a3123500b60e987b904562c741418ab101ea2b9452b823701e618b431c8331052a2b3c1d68247043a0214103802c843b0cc40798605043600b60168b14810b295c141862d0c72091c55881fb1b0a095435e8c5f162a08740c68084848f2ac40fd848d0b6a091c58a815104aa339462f818d035a32d21d6cae506622ac40fd83ad06a6081c56b8b150d7a36921a9c3311aea35bc35e83530c090eb66a082471add0a5657282831562185c14a8a5715ca0cc41508b0f06af0df46d542958f421e9c3cc87ad0e920d5a0cdc37d0cf21aac6a940f5850615d407a8617045e066c1a0829483370a0c5878ab1073a295c5678337033619e4157876f162a1d1c365821b11362bf20cdc19b161d0bc658a82af8cf21dd4205419b959e0cdc58d8ab10aea295c355813306fa0eac0cd87250c821a7c41d883d0f321e8c1f982c308160d6414f8b1502ba17d20cdc6ab0d661b2c3718b1511d2213a07ac57505060eac1c580f506820a9c0cd803315f20a562f782a707161b241b9827f0791066e2d785ee81eb295c56780f5015a2c3c58d86790ee21dbc3ed87ff08ba102c57e8b150d96086a07ac28301ea066c587422f845e2dba0cdcacf066e295c1c581330d560a54157824303363914661419b87561e6c0c682e10336065c105825906d60c8c365858f162a140461742af8e12331c6f18537031a066c30288c3178e377214acda91b3e090c72240f58aea0eac1c5862d0c7216bc2d4872501ea0924157422b963a0a5c58d8a93052a241c57286210cd20cc41158b1511a22bf4587869d0f861172115cae504562c3a14ac3ad16362a4c31085750cd20a546df87230d922c540028a57120e0ffc567838906820a9c36a8f1905e208c413f8d731a0e2f9c63943ff9a6e1e4c3ff840b161d0d5e1cb8b1b101e1a7435986bd15fa0d4e10d8b14865f08841ab86d685eb0e4c0dc802314710b760dc8a268597021c01241d3897e074c130c1b91505074e14181d284571af426c8501100a30ea10ec0ad035a08743028cb480eb03a403a41d38372074a10ec0930a3a0fec10d88c70d8e186210dc0930a3a0fec11586c4843314743f841d38f720984524832f144e08dc079857505ea28e40fd802d14f6081c0e980930a3a0fec5b68437118e171c26741d394ea298c0adc8850c0a0f546bc408585ba0b2c0cd815b043613d470c83ff112500b60fd81510d7a05bc3d987b50f5a1e343bd884d043208743ca86e90dc600b407185050b7e074c3c0808485eb29241978a2707220ad41ba82a10d861f143e587ad0f1a246c53d8a49144e0d1c10381fb05ea35bc10e814b16b21812130c3ab144e15d4130875f07721c8453d8bb30d6628e453a83750d86253c40b42618aea289c3aa8a390682127c53a8a7b0bde1acc19d85010ace0e44374884d10ae1e6440287cf191221440a583530362098465945ef8756390c04d85ef0e491d565138375066a1b0c3e4874714ea1aac4848a7b02ba1bac44d84fb14c623143aa49098d56140437544bf897e1d3e0dc8a808df70cd437d44bf897e1ee40dc8a8314260a543348575075a1d3c1c987768e9f188407587c70f961e443a4869d14c620545a58bab091602b42a3823f1a96078c1108a3907121d3a3bbc37718fd12fe0dc84bf15051176249845c8d870cd442844bf8f7212fc5248a27084e13fc2ba837707260cbc42887c50f8e1f2c3bb87990f221d2464a869d015a298c049881501ba) (ReplayFast.packedGroup 6 0xd543c784a5078a3adc41581f300161ff21e2c647166615a4591810310ca06c4710880319ee057459a43b7854e0e8c1a28d59173220ac45584c4843f005c0ab802d068a108c1c28477054e03d41ec8a83167a155410f83b7078a16ec1f486211672110e2208b8a87d30dfc111823d0f2e1d2c1e480ad01720c0c59c43c9835e31cc09185b6878b355c3378000876f0b1c32081e105ca1bd41088217064e18843378b390bbe043c61543279b0630cc640810d01490b1e6cf866f1b29087e016801702ae0d14211838508ee0a9c07a83d90746018c10f8eb710561ff45e0800b0c2607cc5cc84c4843f35646f08bdb0b7618842628b3908862e2a031c2a707460d140f0821f10562f04429861300c6131210fcda11bc2085c11c8c35021e31d20fec1f91afd055e01683c9064e087c0ab81d7950e056c5454157843e0c9c0eb8aa71552055c40641d7805a087c1938423070a0e7c3238223076e12341bf85691646040c11a886310ce038c07081d70f461e7413186d903fa2cac56286170c3e186c0f185070d460cdc02082c6876f088c246837f076e188405c8450876f133c56d421f805a005c1c28327043e2a245438a130c8e2c8c19b886310ca219c595876d0e8e1d2430b83b71536157428385df0d4618a40878ab90dd50ede34f867915390ce62ae85de843f00b41c28423064e087c5538a2703c60cdc19c8abb0aba325c0008d190c0a178c40c8d1d157e19bc35c8d1b1a86348219cce4b0f2e1d2c34a8abc843f00b41c2801708460e8c1938647043e157464b8339076e0cdc51c4339843e191c19c83b786fe0edc08785df0787185c59543b78446191c1cf8569164608d40818867053e03743ce811104c618a45ae43399472078c26e421f8446191c1cf83ed06fe0d543c5878f094a2b6c2b481e3020608ec06e80ad02220cdc10f4327805a0e142118adf066e2a8c0f1837b15862a0c1938b390aba325c68c86050bc620645a084ab16790c9e25287970e961a5459e4157954e0cac554414181b6188454381571515036e55d815715d9005e0168287002d032e0758571064d005e016801702820e141df83b701b6293c5bf84b9019639dc0fd83390aba3974346863702c625c438f8ce4867300b400b833902820efc06d8a4f097239dc06581fb076e2dfc1c283c507d20f0c38185c31b0d12e63dc89dd13ca27ec2ae80c30d1a27f20a0c423149e036e06d89dd02b6279206dc0cb02b639da065c1b51491005e33d802d070a0ce419f82a707460f0407a84b90aba177c19f82a70746032c2db80db02822ffc00b831c897300b41c2833907b20cfc15383a3078203d447884b90c420cf46cf43d9867e0a9c6b985ff15ae17942044339805a0a1c33d802d07b215741c28c971c5e15740a1888f077e293c275833903c634642f18d1d0c8e39da275c9dd03c60cdc32384dd9a32178c68e44cf96722bb425fc56910450f66016828707b112e60da8a6c87b30f6433d448d944e28e45418bcf14910f6647881b507b20fb61f68a8287ff1e4441e867087b304fc016c29707fe12340b5802d022e0d4c1ec43ff822e0a5c5678a93091a05ac01683ff14ae0dfc32080eb0a2e2c5419b81e309562c3a1ffc3ff022e2c745678a9314ae20bc43187a3161e04cc69643ff852e0ffc24644ab82661aac4d0840a894b0dfc67a448d822e34244f74469958607ec57a445d867a0c521ecc55d07122c7439d83ad0e0a185c31586a316560f6432080eb088216f45d58b1511f62bf2227c5df02160da2223c14b0246100666f819e87ff05ac1a9802c86ab1bb46fc879900060d5438743ed944e29b43238d6087930efc0a143c5874e1cac1c4857519c20fa4390865d0e061d4431f41178e9e045c1d88426864f110428b85490956168208bc327022d0eb61c48626871f11041c743918816164c1ab421d8a0a1ba20e6c3ab0f32201413181f919662dac7214117876200b45b98393039a045c0dc87f3150615a41c883ad10d61f3c1da83c50726087454b43c583720e4c37d8a38875b0f14389439183722dcc53d88291505045e0e683b1005a157408b81b91506289c2b486470446040c06e84410ae20e3e45a83698ae2145c76185d308020da208bc1cd03722a0c53d8a270ad2191c11184d1020621940d88e21100629d203dc07b0c5618dc27885b50d5a183a03dc55d1c32182c45e86af0cca045a023c3890ae615742208079116a039c07480c5004a177c23782d5008e18ac02484b90b6a1c7439286f31a2901e62b9855d088201ec76188b5088e1004062847305aa176c2da84ab00f239ba0e6c3b1005a0d4c0e6421f80ee087a1a9c57501d60d4a1b4c0c50bbd0d6631b88bc86a719a403d4327876234220a4c1490e410c1626c8e5f0f290bd6049851d07f6216a16ec09315a90a8e148802c852b00b4148812484f31ae43a98b84848f067c27581a684571aec1ca837505de21ac3e783b4824b00b41458124843b02ec359821d05dd049609282dc843b1dcc63f4125805a08740dc8a13149204941308a970d7618343e28df905dd08760dc87b9005a049410e8a130f722a0c1158a388483039c329422b94ea0d042b48377072220a453d815d067631fc3e28df90e260bbc32086b30a5e086418f8a630e7e392432f421d94260874541421b8ad20e4419a860d0f8a1f246fc87470435))) (q (q (ReplayFast.packedGroup 6 0x3a5200cc31d0631005e29d854102920062001c003051a005c0b587f28227129c17984d881b7068c0cf80930a4101066e48dbb1482374a00bc01700060a34151402d819a0b1200bc55d0006033425e400380060e24016801717ca1ab435786a30c661b445b487f30226036c52b8041161d036e0dc8017005a2da400183890da2044c3f98be50d5a1abc08b80db14f5045e0018389005a005c53a839517ca1a8c35c850113ce21943a3833b0dc901062b483a10aaa010458a80db81f2315c1fb852f0189026e2b280418a02129c4f387d110c610ec1f987591715002621f8008805b00b4020816b0cf501060168a9b002e0a4c0928a92805b005c149802d00822ac41458016808300b40208ae501362c7435d82ef014f219c3ce88650f620e64407409b8006005c03a8b15161e018e18280dd00b719641004041805a342400b812f14ae1ee40018b0f06fe005c02b8b1d0712096c1a083a10ad20a9c583805b162a03e40ae8401024604f4020876b1bf220bc38886410d6614bc18f809b004a32041b389f5014e2e7202dcb070d722e1443188650eda38840208447191100b602d816b022d000e0018293002d000e21380170526018c1bd802d065a000c06d8b0f163a295c57286ab02660a8435d86070585036e001802d03720cb4524822b1505000e016832d002e1c9c00180db161e2ac452b8ae50cb60a841c88b1481b7000c0dc80db002d000e1bd802d065a005c1118141161e295c57286ab0aaa04cc1cc82a10586066c3d087a9015a241c00187dd160e14c42618633117d05060dc8393041100b6016806383a62b3a016c02d00c6005a097c28b1561036e1458a2680c70a2c51381b9156100b6097802d04b6018c00b81130dda036c2ae8633169a1c041af835d0d46090c26f8141161e295c099856902ae2c540c480ad1a5e19e20c4c15d16420c0c23981e50a860c8c64084f882af1554157840b094e02b43fd875b0f750506486813f02ba06e410d413f837229ea06dc02d01b6018a097c02d00c6005c1ce80db0aba044c0978b0f14ae1aac2aa8133108e2c5462b80ad0cf21dac6fc882f0c8214bc220813b8ae222d4062412f8dda18cc2ae837b037229d419a87e70d56110462b8c930c1a29ec17a80ad07a61f1c53182b707e61434260411384c22c7206dc16b0226036c0ae8117161e2c1c52b86ab0d2a04cc3b5876f1bf21ffc41786410432244c57e4117824a04d2089c135052a2c3c52b890705e1036e58e81251671018e00b82930fe5016e0df81888083295c4838557035d00b62fb8017802e0104579802d1686045c58d86bb050e0bbc5798b430d762b041cf886510ce1ec43ce880e8083005c550804101b62a041bf802d1686045c58d828715820e7c1118345070a0a9c23b8b3b01ea155408988630eda1e4402d8063047602b405c8339166d018e1ec837f050e0d140f08211042e114c03181230c8206bc11c832680b7005c08b8b1b005a2d0c02080db050e2b041cf838508ee0e8c1a2811310c61e4415380f507b22a84540837f0446016c0f085bb0476110c05c8b3682270bbc4f386b3114e2cfa02dca81167615541538b4315820e7c22982e5024604ec35186f5108e2cfc0ae8d7f089e0c74640806b02a6021c0fa84d71659010600b8add005a2d0c5508c1902262bcc150839b0d760cdc1bd89390ad20bbc411886310ca089c11287a30f620b0415f82f905ee1aa402d81ff00822a02089c01715ba0cdc60c81171636036c0168b4315420d0c1438ac10446044c2ea85d7033e069c0ae84fb16762cfc355827882272d0c2b48ac102d604bc6428103021a042c60680011896044c6898c81182200bc2f38d110bfe115c23d85c308ea2cda097cac1168606c4668815d167e1ae469083df041e347412f8cfc81b7005c5cd402d802e045c58d8a81074e1cac0168d05171100b600b8117027e2c6a00bc02d050e00b40ab8017068a108c1c281d5031a036c5548ac3144e0cc435d839b06fe0504320856905de14b443188650d461db43a3812f0a0e386455e8abb0a9612dc05c81ae825f2aa435d833105de21943a386e909f61ec42b4852d0d460e6c5f3829f05f204bc0a581b1157e069410c810d0c0a32720a0c70f10ca219c3a387490dc619c435186170a0e05020c6c1d71545036e0ea802d02ae005c1a28423070a088c06d864715ea11a4541833106fe2de46b68ba30cde0d6c6b8829f01ea35da06dc1d5005a005c0ab8345084607ac0c680db0aba087c2f183c30886177c017810b0149036e06d814107fe129210fcb2b0c2e05045bc855d0886177c2dd88f283d72bd423483310efe178c31241d5805a055c00b834508460e141d182a707b211dc07a81d5150e289c55e837f0aaa07ac0f085bb08862aec31080b91c962adc1e441eb95860e845138abd0aaa0a9c17284530d461bd4091813b108e2afc0ae8d7f089e01ac55d8621164907560168017070a11dc0ab83450846087c5518b2310ce1d2443183f30c8e1f0459582a701ea0f640ea85bb08862a6c34f84551b7231b475b85e083ab005c0ab8a13153a15540168345070a11dc15383a308460b9422986a30dea048c7048a9f02ba35fc2b8809b063a320403585f30a5e07540f5421f843e191c111801702ae00b41a2842307460e1423b839d054e03d41ec8063076e16ec22183ed06fe) (ReplayFast.packedGroup 6 0x28603582871ac901de12082ab050e0894111839d0526089c1a281bb0ac6140c03b8a7914ee2bac35c820f0c8e2194433870d14d2040c710879d0936080406e81b104c60d4440a84db03f2024c1f780a50bc624b203bc2ab050e08941498227098e0d1412083890376158c06d8201056e2e1443288671c421e74050880309b2052c52582a717fe0e3403b893e8143088c1ce81bb0ac6191c08181b104c6095c0fc86b30d7e102405042b78aba080414382250526131c1a28389037611040618a4d054e11dc1ec893f01ea110c23985bb0c52043c60880770719036e0dd8503050e08941ce84c70ac615dc15b8a8514de1f44575886310ca21a41f98e210fca200c2bf814b089a048c06d42b7844606ec2b182b7170a191c43281031c4206c440142b78ac6097c53842ab844e0d141c481bb0ac607144b78aeb10ca38844b3896f098e200c26c814b12be0e345ff82a70be612cc36782e50dba167449d4227868a09041c481bb0ac6071415a804905120a1c4b7896d12d2259c285825f12ca054c1a8849b079e257c101822702ba067a12fc621092e19dc2bf4241838206ec4df83890376158c0e282b50aee0d144ac8a17050e0a4c1128049142a2e1426385030d72191c432870d1c42126c24b8351141a024c1008a0f191213640a581b1140e036c1c68bff12760f645cb88ee81b70d1406d422f810e222c66f42298a16283a113c2a70682337c101c2a70406194c0d588e2843f0b7c16842018b32166c1ac4153923e09ec40c40b18ae2110446040af8aa2153c4e540a780de3c32050ca4510062932035c04904c2070403580b10aee356c14985771ab606ec05889cd0376274c4ea8aeb10ce1e744328e210abe200c0d8805d051a26fa03bc5f3096501ae05881bb0382131c2bb872b079a148c169816311ea33ca02ac38107b5012602a804900d60a4c3404075838206ec4e7406b8092015413081c508c20a340e081bb038a11844e78345073a158c2118a1114fa29fc111820f0c8e0f44535810310ce03743ce826300d602bc1a8406b83f20d1440a887d07460a9c314831880930154130804900d60a4c0e281bb08961a6439783810e6a25bc23b80a712bd01ae03b828d037601d42258699068a0e742b180a1150a29dc0538a4b02ba0e345ff86b30e2221a43f28491074601ac26b8350814f18d435d80a6814306ec2b184970142285c1558a0e8143125c0dd839d0ac6083c3108a790cee32a203bc1c503760e74454807512da2564107896e80eb112c45886988093015413080a1037607140248b6905262592024c1c50376158c458804914de29c44b28b2310d21f941a28a69195201d44124049809201da050c05504c2359434c8b69038206ec4e681c1037602844ea8e1d164621a43f288670f3a158c45786991c3a07040dd89d5123e037402e828d064102be24d87c081431a642b9801080eb08bc28e809300ea0282024c381068a012203bc8a9053101d60a98b6c80e702341654049888203e42ae807901d2039c06280250ca611bc0468049033e069c171836d09c101560e380298402071c10f8047037600a403a8a5a805306ec529850b136a15dc4cb84ad0ac61a6401486fd06a215fc1e783d5104228fc3eb83410e7e36cc0398077083500a634c816b080a147404983fb00e6371c1138c3100aa02bc7468028844f0fec28e8093086e31c45b685fb0ddd087e0e38201008e11042b88389044e18cc2ae8c5717162f9403988b500861ab42418061014600920f6c51d04bd02861fd81ed012610cc07480e70142194c174404784c21d340e3804703762962023c047040306ec52a413581d20902023c0470376085a023c0b1117615dc2b181bb1166294c0238135092e15fc40d8df907a2296c24f8229147d011e03c80470402037452d821f141108a640d88210fca08a43eb8749054a187432287d90fbe0adc1a883f107f614746e042b787aa184420c805507f10a9635284a90d6e0a9426542af81ce121a12fc3fb0126247c21980e901ce097a151c5510a9a29da03cc5710aba01e41c74201808e080214ac5711a75098611281bb1431097e1f18024845f14746da42259cea097c1128293037607144ad4225837608942858a22844b06ec0e2895b051a06ec1a28423145628a42b18381044a286c1d182a708ee0f6407a8a23045e289457586b9094e2194710874710061354370814b07de1a8c5ff806b0c9a1c22117c3a30ac60d140ae8d7f071a01ac359860105de147443483510fca22b2112c345084606ec515863510ca38840e2895b1452089451183cf09b2125c24d8a2514420d442ae809301f20da428e80e901ce194c0d341e9854e15d42f786b30dc21a8c172822f03d20dca12fc1c703762872112c551044908ee45c8aea84570c745ff422787122d32112c54d1445087e3238223020505be35e833102de1edc374421b8d72224204dc63317ca1a8c04d42198d7a263210bc50b14a5084628186b90e19083e2b086470c423492104c5030a1629ca100c55d0c7a0eb20ffc8cf0ce507d601b8ebc83d71a8c3ac41e58d7e0b5c311825683af0a841cb8e1108e1075648d87b71be9074e04681970d4d06360aa8dd6831313dc088417b86be31420abc00f001605a20a4cc2302f632ea0a0c59903e104be6cf8d570422360a092cd9f1b06085461941178232)) (q (ReplayFast.packedGroup 6 0x29a20f6c6ab03760afc52141e58ac607940dd825f147507960dd8a328093098402481bb00ae016c0148a8514ee1aac4528a4b0686057416e860503c60cdc68c86091b4501262b1820f00ae098402d8385005207940dd804914d215740f68a450686057416e8c970c0a2f820f6c32b0c6a1aec71d40498376016c1c280290a9a07b41a1815d050e0b741128605144201242ae8337193d07b635588a50a9a06ec02d8a430aba0a1c0f68a1a8583147430241e58376098402d838514f21aac1608a4d0686079423b42c194f21aac15fc1dd18f633220f6c1ed044909862b1805b00ae00a415f820f04c10afe0dd8a3a84c30984155c1bb146909862a682ab037628cc2ae82bf145a0d0c0ae828705ba089413042bf879e126c0f68a30855706ec51e42258ac210341a841ed8ae207b202bc05b0526016c02b854f0052158c0dd82ab044a097c53e42258376089453b86ab03aa292c1a18423050e2a140658a28855706ec51d82258ac6083a04dc8650e8e026a0a8c33703c6347c2e08da280af016c14981bb00ae016c1c28151068611dc2118287055629cc53c8337044a2baa155c6ab03ca0aac53e8a25056f0cdc39e83d085571aac57586b910ca1d1c19b86e483cb00a453881e50aba0cdc64b8d191a3e345c30284290de6110a0a8c2ab148a29cc0a8828714450aae1bd82ab074e108c3958325050e2dfc15b82a103aa289443e8223175e0d6a15bc7e914850aae35582ab14fe229452342ab8d5607545268aeb0d7223e212bc37b03c612aa065c33704f1015e02d802903760e145198a35146e28ec2ae854d094e032c1a18423050e28f41308aeb0c8e218c59583f300ad032e4478a3d146a28dc0658a2c841f153c12f41d58d560cac0ea41f7844609020eec37b03c632ba0ebc3a1073a2ad202dc1bb0e9a071c0eb8257141200a4517805b0e4e03ac56c8a1d06ba0eac0ee8a3f02a2083a0ebc1c714b6071c504805b01d628741118563005228bc1bd8823147e0e8437681d714a203740f18337020619040fb857d0dfa0aac10789e704f2218c3a2879108b22f72155c51d02ba1fc20fbc029038e28bc50481e303ae294400081f71d8a20cc2e082a39b9e36c422d8c6e84af071c0eb8a5114b228242a78563042e097a0ebc05b03ae042c62b424185420ca43c341d780b603ac14b415182a2075a0f6c441116a07b211ec2170afd016e02d874c844f1aac52942258d7238ea0f2c1e31479059e0aa802481370cdc374405b838e089c0dd8a1d073a15dc2138a530ac607944da8029044a0dec04d816703c608f43c787971bf21f9402d849114b60d4427382a2844f0a2c04d41e5805208942bb84270136059c113857d1cc6078c6aa828b0d061a2c28b80a501123204617409b837607940e383a114b2294c2b08577084e22ec12089b50c42125c12b850909fa0d4404d820e84af097c52c4241805209042be82268483071c52c8a5303ca00a41128577084e059c120849b1cc60d440f18815123e323410781b1019633643148a3e83cb0a5c0e381bb14b2158c2bb84271176085c0f281bb038e0d4c52d4167838e059c6b58577084e26d412b856303760a2c155805b14b50aae50e8029044a15dc213837b136a13ec0f1823d0f1e1e5c6fc87e50afe1bf428e82a391c2083a11ec22317ba08f405684590222175c00042578ac606ec52c84fb04bd059e0b3886f02ce0d4c14b4167838e095c0148577084e08940f181bb14a61aac19b816709f6213c37541678f221e8c0b382fa84af090401482250376071c2bd84fb14b62964529849b07420d44049851d102a083c06586ab0d722bac51f884710ca18a409187471082067a120c029044f08942bb84271cc62cba112c1c7037628ba107c1bb038e29520ebc3970542157c19585030d7a075c17c853109c507ae19582a1102507361948cb08337227c6b4416f81720a84195819a81eb1ae435e8a4c81b30a8419583908093078c5014029805201240e28d4e809300a402481c701b1036e0a8816e81b3028445d404981b2071c15a8049044a00a42bc854d0aa214ac29488bb141e29e41498223170a0a8c35c88650c8e38844c7810281b300a414381c7117501ee3e7877680ef055c0788e3301b1018e09e8091034d015e30b81ea805301dc05081c70376294c03b85770142109c01481bb038e01ec02b8063147d01ee06d822500ee15dc05084270052129c0dd81c70a061fcc1c48a5900f626d4100820f147e0a9c1a081cd0ff60ee407a81eb8aba1c240f58442839b0eac111839d0ac620140e686410aea110439284850d660fbc3d2420f8186089206dc07701421d3414580770aee028421380290376071c3a68a5900f60d4c4da407b8a06036a014c0a10376071c2b182b50052295446c807b042e29640f2c25f1369028615a8423068a0282065c15103c9026e450876280ef01dc0e381bb14b60e842bb87f30712158c10b8a530196083c3e88aeb10c6219443483f31c421f9426c88030afe28fc0a582a70682100404d8123089a26d2107c1c7056a00a4145874c8197071c0dd807714a6085c52d8577084e1fcc1c485630e7629640658aeb10ca219c710879d09b2200c51f814b03620a9c1a0840100ba080c11240cb8376071c3a68389056a00a452a80db136a08042ae8e5d0c2e001406540db8ac6097a03bc077056a) (ReplayFast.packedGroup 6 0xa1c0d581a901de0094029836306da09cc140828911be02fc19989e111ca00e473982e3030600144cf825f00520ada0c1c5410fa502fe077805305020a2446f82f702da16cc66780be80a706a4143827305020a240298306820f1334072816c80a706a40d586310a76061c17c8267077e014c083818302022d4a17cc53b04c20b6400286210c2e0b4c1f18c9285ef13342e0816c83072d4c5b1821516c9041e3be84cc80a704140838b45000a185c0294149877e05220becbfb020a30b20a4c149030605f460442f580060a3c4cb41d38bfe39f45d541918322074a179c389054e1bcc39d833f1a910a5651d81b915a21f8c14a401180221ee2178c01112450b7e008898885bb00444bc42d9802226e2169c01113550b460088a488597004457242c380222cca160c01116350afe0088a88856f004456d42ab8022260214ac01115b909e60088a0084c300444b9425f80222a6a11fc011154108f60088a9c8477004450942298022295a113c01114d908960088a38843700444b5421980222cda10bc011150108460088b3a841f00444dd41e78ab61fe20e3c1bf13a906ee0df8a58827f0d040d2405b8022388a011c0111c55006e0088023027e008c00d81c703720cd41c98f210a3e29cc53088990df5008e01180038022000a011c7eb0036008c0dc890d07261bec3e4874700b629e2011c01b03720ddc4148a3c8037070400d8023037607140dc8a3c8377008c0dd81c7837228da0ddc0110006156c0dd802d030e0a0c1ca89e710ce1d240dc8a19146628c432388fc837706e451d40578022000c39684f30d4613ec13c40238376071401181b914fd008e0dc8a790726140435580570045071600887eb000506ee00880030ab607140dd818703cd06ee0e281c7050606ec32381b91449079e0dc8a6083770cd4417886503721d1c0dd41c7837229f20e2c011066a0e54001855b0d72279c4328747043a061c1a841bb913629ca00dc01b037228120a1c0111e42000a00dc01b0022000c3f581ba803715a40a181b900350706008879f0005047e319811f0a6a21dc59041bb8372285a0a1c1b9141d006e00d8a108277147c2c540db816e188411f409b802226ba035c6b9043101760088af080b71aac280888680af1efc3e440478022050a00bc0110e5634e44dd4011838e06ec0e2801700b62da40e0805712920a3c0084017802e016c06d8287002e011c03581c1008e01744e0406b80d6079c28181c1098e2704476809b1709036e6b280110502256c4b683d110ca1d1c3238011115211846a785030d72084424b883f0dc1016e2bb805b12c1005e0e280db002e25ba06dc047002e07044ea4079827601e202ec057008e274c4e783d1005a01e443389bf01ba1e7402e4017802e036c00b874c83cf070446a40179a9a005c3f48056802f1fa400b81e7002222a434041e78d321a0200bc72b074e005c1c28bc91aca108c23b80110a06079c5bf8e4f05b206746ed420793620c144c540f581ea222209dc55d18ae11040ea813a83ef0dec0fb41e98d721af457441d19412078c51740af87aa0d42050c15510b901d631e81d080af036c02b872b03d20e1402381c10376028470e89c31396125c1468e1b165e0c8202bc057008e1a6403a4057808e07a40dd81c11c3a02bc4ea8057139507a614980db8aee016e3f98047837600441488011051a071c023856300b626d452c84970436153c06d8a55042e15fc0f4882111921d24320867483d3011c0e38a3f0656016c4da8a59041e287406d8a55056a125c10340db8ac6125c2a785030afe207c3a38227110d011e0e3856300b626d452c84970436153c0088a2f041e011c281857f103e1d1c06d83410aea0e1c2f785af03d1036e50e80db147d081e1a3820703f635b210dc05b136a153c0e38a590ac6296c24b820f143a0f4443487e50479073615081cc80b7112c02d420f8506004200dc501003508261a0820283ff1c2c10d41ed87020f620f2c1e51cfd07ae2b2880283af0e4c0eb40af838202ba0eac0e90529005e1b1801680d70ad4035405b802200b44da4057892e015a014c60503c634f46af4011802200a40dd8a0e805300a400881ea8053016c149801103d6004401481ed03aa06ec02d801104521aac14382b7140507b60dd8a1483ab06ec008802900b6285c11483a708461cac1a18287140e2dfc50181d503f628446c082c11b0d00a601481bb140907ae0e281bb12b1015e2b18503047500460e2801100ae06ec4b34057838a004402b805b0a1607aa02bc1c500220794008805700b600a40dd88b70a16158c19b82bf0dd6257c426884f10aa0d0c6fc87910f461f942118801195225bc337882e80af00a402b41eb83762f24014805b00ae1cd41c2896f116e22944af83431c36078c19b8d2283cb07140dd896c80af06ec4ae404982ae067a008c05b052606ec02d838503ca015c024837b002200a42888a7703d60c941a18a4503c607b453c85730e560f2c1438e1b173e19041e38a2283db0a8428884fb10262f3c0a58a2301d62dea0f5c42305ba29e40a5815d03d629120f2c50b0021015e00881bb0411012600880290a160aaa008c05b0526016c1c280570052158c0248573074e2724395868d00220f2c1438e1b16fe152c32081e503da06ec0ff8a4b11a628a20ffc621092e07fa0f6c1ed0376)))) (q (q (q (ReplayFast.packedGroup 6 0x279c47d885f10ca1a8c35581231c42281426c838905ce281a048c23b006a079c4df408b806a26fc11d851f0126283c436809080b300d44df823b0ab21fe402c808b1416147c0498a0f012301741d08a1113ce21947108035137e08ec26c81eb140e052c39b81a514120d0400d408b874208ec2ac8035137e1fe450889e710ca388435c85690a0a03ac50780ad0fed016602e83a10476156401a89bf0ff228444f388650e8e388435c870b0cda022c2b68eb709ca0f7c62c888d00b2110427d8a0b141e1b8410e84d90d561a8c5ef8325140e28142a4811b0bf9022e1d0823b0ab200d44df87f91422279c4328e210d7215a404580dd0122282c2828489141e02b61f7871a81230e844f388690ef61e5450385690366052c01a89bf0476147c04981a5068620a4504408b896a08ea02ec7e1047501460e18958807f2bac31181ea806b06fc50487e3047500ce07f8000805302fc0198035003f0144014803f00620a2413383bd003e0cdc08380da807f0a1c102402980a223741448267077a00c400f8281020e00a402e801f00620a2413383bd020e0a04302803f012202746068101189500fe14482670c0a0e9401883bd007e007c08380ed00c700943188159028d00fe0d485b106220632014c28904ce007c01883bd020e0a1c140805d1c820a241338605050e0a0406b855d077a00c400f83a5005200fc06881ab04621114031842d08da05d44254063820e051c1878062807f035c083803f006e067c031817504d61fb418740638cd6027407f8c848053007c018828904ce0ef4083872b050e0a041d2826d0052028c75e83710c6200fc0d3819f0a3a0c4c44f809d133a016a02ec09d1a3101462c6801f05020a24018826700a21cac14380630da601746908da5013a18140458c6b01ae080478981d30dee3af40488c24811704146cd406385020a2400f803104ce0a1c02880ef077a022c03183510c0a020468c8c2113c2319407b8239193a367c2d98b5480c703e428e815300c6035c07688a2811703bc133808b0c0a147405680db836e0892056c2670e56016c1d2837b036e15a416882a1097e08842b883fb0a8a13ba04ec1b70476078c112408b836e08ec69e822480a30cc401dc1b705a100d60de8033817e0a1c0198035067a2d6a01ac033050e00c400f8035070a041c19b82aa806b0cc416f4033851200d401983bd008d00ce0198031003e0a1c1408261006a0aac0f18d1b074a0f0413081e30de6347c355809a806b0a1c018801f070200d422982e90d4633fc39580da806b0e0401883a5078200c41c0801f00760b94143803516b60a24019820905be0b64395820f05e20e6c2d98b2b05de190443287b106c900ee143803516b60e04144801f006200cc00283a5043e08c4135865302e2304c097808b0c0900d601a828700a2083c395803a80a300c400f838105d21a8c1438453015900ee1c080311a0500d61c08031074a0f041c0828700660014018801f074a00d450f82e5098a0a7c16f872b041e0bc41cd814d1d560bba01ac005043e09ac0b586f30136304c097850f013a10bc6ce4033850e0a0413082890c2e00d4019805116b600ec10d4051850e0e14018801f00a20cdc19882ab020e0b7a028c2870512007c018828104c2185c01a8033070a397439586a3074a01440f182ab01b6041e104845281b7083c056c2df0ad214b2028cd190b1e171469085ff1e260bc4721824280770cf404d837f0d46185c2aa812b0a1e1bac427876d07e606bc5e880ad117d00c61438289077e011c1a28d5a803f0a241438281074a00c41df83bb08ce099c01980051a0220cc2e782c90466007a019c617007500c6144828100623b142e085d50066099c1de805101b608fc10b829501663114099821081b718242e080db057e1fbc11e40db906618243108507056e0b0c355815080a300cc14080310bae17047628833024a09cc2094033850200c4304883305120a1c019803b806a0e14283403380620a1c15582810c12175c2ea85c11066049444e826b006636b466582bb1be500ce01983bd02920c3c0cf8b5a806301441408289050e00c40f281e10076036c077c1b70475036e24c862101b603963c88e16807700ec022c1b7044d00c6143805105120a040188035007708042ae85e10bbd00c61d2838107820144143828104c21cac10d803101ca07cc10082d301ae02e4639403180a200cc1438289070200ec022814916b600c415381ed04e20492018c19f05e2055c123803080a30e0414085bb03c20a2414383a50c2e009c686805107821cac37c82f3000a03bc16c826104360bc410782ef10c61e447258e3505a503be20b8d0d0b9e16340cf81a702ae13842208e0e817f000c01182dc80a711042b687f70ba6122a01ac30905a6098431082d88053014c014828704e60a04144803506c60db4077800b017e0db41b180ef001605b46b985ff0c0a0ff406040ef8992041a05fc13719bd00d613d82730052151c0d4836d074a00d40298319063601a40b084ed1739014e1df8d34806b00a4143827304f60a0401a809d0a8e150429d8d5b0bf239a201ac34905ed00a60148345006a0a241df8046806b014c01a835080732d9c0ce82b2806b09cc0148053051218141a280390a3606742518035050201b40a08402806b128c01a82b28073150429d85848053) (ReplayFast.packedGroup 6 0x2ce05982d30172086a059c0b70166089a042c29502520212071c3e5050a2252066cea51d9502d605a80b70069032e6cf8d9508b23192064c2c71b41030e5fe8c990426323a05ec537017902b62148604807310d40658350805b00e40168011067a00e40168011051a0a4400187eb02860a0c0df80ad036a075c50e8a5114b60c543238a550f82146459340ad836a296203ec1b5037501d66c78d9708ae319a02bc41f16f9012e0df81b514a101062b680ac8073000c79081c50226015c1c580030ab60a4428f86050a36010401c872d0e0a1e0c442858104aa093c02581110196232c1068543055100e6089805701c60a0c14680030a3e0ebc1488605008200e431e862d0492093c02586ff043e0b346b38c108073044c02b838b0006156c28f87070072030c250812d07ba032421e40398d46044c02b838b0006156c148851f0c0a010414182db059a01d41b784a304b23204066807d007101d6001811300ea015c0718283051a147c1d7851b05223be41628605110a0404097812a8203124c15140e38006147c1a880030a3e0e2c416805706820a9c08e80c38006156c148851f0c0a010414180cb190205b4608824d049e044470c820d0d5a0b843b4819e80af0a34001851b003601d414180c3161a2ab45898acb0c8e0cdc02b87c109262c0a061c28d0006146c00d807507160a0c061833715a62b34552864711f62cac35180e28187000c28d801b00ea13ec141828d0202030c52d8a2f0d5623ea080cb19159a2abc2b484d10d561cf2061c283051a26a45698aa50c8e1f0402b8493159101d61c580030a3613ec1488283051a040408d8b1115662c5c0618ae7105a2c7c35c8075052a1aac19b840b134a1b9a03ac28305220104001851f0c0a0a3408d8aff1622146c58b8ab301862b9c1c58341054e047403a80cb01a232041ea8c271b1a08546bc411d8942112208dc1b90201044e4c1800281971b6c0658415080e30a2065cc27081e36ba020c0030ab61fe4065801b0081032e001855b02361fe43f58093011a032c089819903260482089c0cb00060e2c3f5810d021e024c046808705060a3442481250a7a150436680731116144c4fc815505c60ebc12540cb80060434087819d0226049436640418006156c086810f010e0a340658041068e067442481250a7a1b3403982ad0321032e0cc8e6880830234049838b025a0a4400186050ab61fe43f5810d021e021c14680cb0326047409181250e121b3412180730966055402c804081970234049838b025a000c2ad87f90236068c27d80ca825b30f41f38e030a0d032e146835107161fac086810f05220a0c03a80cb0d461e0c30b81cf011204b458186ab159104b6302812d057a0cdc65c412d852a2b345528ad30926159c16740cb8c0a04b437980cb026204aa065cb0115562bec0658ac68263368c6e88493066e0a52090c2910c0a0e2c086810f051a091421e86a1039e220c70c86a3025a0d44090812f837229ac47d8a70825b18141a8812102572c2c47d8b04824f14e460741258a722162091c827101104761298249021a043c141828d024614e429d811c8247094c1248003021a043c141828d0b0a14fc2a0811d8d9a01cc0aa811d1cb1048659282a308b21154636411b8006162c0c98199021a043c2ad838b0b121c1c382853d0a7e18e412480ab00e604844fc82b10d61044e0468087111606440ce85370a7a161400141018a36024207cc009038606dc52c409194b2024453e403f807e06fc0da8a59042e240c53e40e38c2e1e0a01fc1bd001206fc07180030e6e053c58882c10e5200fc58f40e3836a29dc0df81b514b206f400481b500aa0a1c52580c3145103860df801081a32c243f182188123024405fc1b9037e274a048c16b03720242056c51f10910246001855b1cd213ec001856707261fac04882950712274c53b8a850a3e129c35c89e714ca218c43283f31c4213640f584d51496052c1f78341054e15b40568a6f005a3b0c09a8400815b129c2a983d510be12ec09183008123131c15a801b13a5021614a812d14ed00264b680ad08c202444ab82d91d0a002469c8ce713161a8c05f8975010a077205fce8505b2077c4de86ed0122255c69c898b015a1184004837d050225ec3bc824104ba0732056c09112ae0b646998e8480133a0c16c899919ce266416c80090ad625b40da8d2b12ad002616c8737017e26f423086b90d460e842b4829500aa262c43089b1040e07ac4038e2110160fcc43282a50e2a02b428084a7052a01544c580bf137a15a437688811a0a25b41d2855512f6382408984bb01c2038c32586490262049c1eb8008817f0a54741899905b21cc4056c957012306d44b6408b99be069a02ec0ab00e501660ff81e9163100d602e823b006a0162028c20318a900d6028823b00ba00d43998a14806b08ec02e803500b31cdc504403580ba01640458a17069e0dd4502803510ca1d1c04840358ad200d44df84d105de279c50186b30d76284405d8a06812302445058059047601740458a17006a26fc056851b14221ae41d9821c815b3c8411d409180b20dd4502823b00ba022c50b834f006a26fc28f809310da28444f38865141e38840f584d9029604fc503408b8e5208ea02cc23b00ba01643948a1680b30164506808b0742282c01a89bf141e154c1ea80911422)) (q (ReplayFast.packedGroup 6 0x2cac46d864104da0294433874911ae01045a5801108ba2a42052c287005a0ea407d8a95165619041c4800511b609b4052844b054e0a2c1778aeb0d6602ec54840cf87120ea407d82870c42039441e8791019e296c09a800511d5033e310800501d60ea407d838901ca20f43c8883b1bf2188422582a7050e0a2c46d822104de029409a82ef15d61acc52a80bb8176033c46884e90022056c3028122826b0dfc66940e58006039431088d70896010408040e58c42235c22582870006296c1d0800511b609bc13680411696004422e8a5480f70ea4001802d01f60e2409a862101ca01ec1c980050eee236c3e382210f221a4c0f08107038d01ee0018621089601ec46b804101c101ee1ca807b10890396310844b054e072400883410412041c04581e10a3e392c59380e4826b00b409a413f8bda364a09ac1b90069048e5938dcc81ef2c9c6ca40f3836e04fa069c1c3026900ce09f81c314a5005600a819d1e4100c62b682ae802b00541a1812a802b02cc00a834701e60d1402385d702da048c0cb803100521b7c0fd8ca70066312407b81ad01a500ce07980371d7a00cc641416d81e60d14023809d002d048e0b680170596048c1df826682db0ec44cb408181020d420b0c49506a1056e28a835082a712741a841518a0a0d42083c341020d018e031887880a30d040284109821207d208bc18f022d05367608002802702e400940158006005207dc56f01f5052e05c8e18829315943e84147833206741174141852e00b414d413f92ce06e44c9413792de06e44cd4135836e2942091c66d024504ce43d801082631e7c011c0f3004504be75081bf025b06d44b0411f834e05fc008411388b220da082c56708bd040e302803881fb1f8400140fb8006008a05cc0b90ab6008a06fc5cd1d1101ae03584608107020c1a840c780ea318422a8c628047356c00ac015002e265c1a280290846016c011803b024619b43238267113e1b6416b4023802e265c1a2842300b6018c0148223002a0e8c02a809b113e04742b2864701be040a00ac01701fa041401189970846005402d839d01f6018c01d81230c8e2dc4433879d0e923afc5c780c701ba0d4448f8044820b0d1443c40fd84b600a44cb40fb8746026c14c401f803e0a62069c0470bae005c01a822503c6034c1df8001066e041464281f51895034e023802904b60a64336838508ee048a067c2711061019631e838b00ca177a064c7e30005031e31084990ce502a6399811f1d81028e0da8a5480cb324c067812c80c703cc0778d5b008f000c00b801501b60e0c19b80c90cda03f41a182810052037c098805b11fe15a440e864717aa12640828617008e04bc1108045187e23342ae84410b3e11b2023c0170cda036c19b8e57001a011c6ca849d093204141a8804518ca031c03140478c0a09a403180a90146096406a8c69020a366200ac003002e011c17a811d002a1cac02d40158502000c00b8023002a056c01d40158226000c00b815900520a3c5ff838d023a07e4359801500b60e74323870f10ce1e743a4826501fe19d200ac003002e0a3c140811302b20e34023834517fe01940f68c810746278c153800b002a1c6438b8ec3091e034c2a3859511de03ec07b8bf88227000c1408345008e03f4014828f023a07b4099815d113e04d43958003002e0a3c08e828103da00a415383a3068a016c415864717b6044a09ac01704160c5c3fe85a50b32168c2d4805b0d72191c6f44133854e0e8c11540fd808e1cac07e41318e56011a07ec0fd0006016c00b40fd8006005c14080230076056c064c28f0239011e02380b38006005a023c28f04cd005e4cb8029132e356c00b80b3008e1cac107815b05bd011e014866d05be056c10783a71a0a011a00bc997002e096c0144017932e0e8c6ad83430436032400b800901370e145ec401785ba0984111837f073a0e8c1a180170556108c1078569046a1344323829f10c6219c1f9879d04c607e418c815d01fa118200bc22300aa0e741d180170ad213443238bd50136219443381b11c421e740f5826303fa1182064c9971ab60d0c10d8423019103f6205809a81930a3c08e834307460b741ce820f0ad21344323881d10c6219443386170e8e1e74064833705560a9c0f681130a82151c5ed882b01fa34a2089c2a70ad20d0c1d1838309a2219c3ce8647073a13141258af9044208b41228a1f065e2f4c329827f036205642f58cf681931e8c147811d05ba083c32386ed06860e8c06482ab06fa04bc089829f06ae026a097cbbb0bc62ed2089c24b1c0e0884197874104c61acc0fc811310560ae468e40c987060e8c1a182a703da03245da8bb1105504a61c088e68247047409180b3025200445b48ea2825302cc08e812f02520a3c43c80b2825304c407980d7025221e439a83850052386c077809d16c206dc16881f7044904c60798879051e0a241a280d7025200a40db82d101be07ec1988c3f19463172097c11d01662da443c412981e604a2059c123023a04ac147800316d22d6c130812f05120d1406b80b300060b7c16e81fb08460bc41988c5d1a8231aa097c00304c22da416982df0556086c0b7809a8257000c4cb4129816a02cc12f412382d6000c6ad41219a8a00a208ec00303c9046e2ce860282270cdc3714101836a004205cc55b000502de2ac84411cd5) (ReplayFast.packedGroup 6 0x181400a8583003619b4302800702d6032402580f7069600fc1a6401b8cda000c28c8605000e020c2b5801b0216043c5ab8ec308f2145a00dc00301d63b0c71b82d503110056001800702d603246d38013869a02e4643400d8192001c00981c50019004e0df8006801b018c003814f01920e844f388651c4207ac05a400780061fac009800d0006001c00a85590ff2032402081b90121004e0068003000e00542ac87f90192004c0208b1f162e2c4457588651c421364573801980a20502009c003000e00542ac87f9019200b40098ad3066e006a009c00d0006001c00a85590ff20324009803b162d004e1d0802909f603240098a2f14a61aac01a401395d6218c1f9800d000600a4003851f002a032400980a91621004e00680030052001c28f8015081602a414a400d8006001c01480130b02147c41a80c90cda05040018029000e147c00a85590ff200b422080eb04ea00342458ec30cce209c23f8087018606c400c40138006061400a40078192001c01689d7000600542ac80490516026c2b6844106a603ac006808b09163b0c01886670cc2185c0098c9313be0d340178be080930324024808b0006005466a814080930324016800713ae276c11180290006005438585690076026c5ea80dd00a601e42924007800e0e4c01484fb005a0cec37488570f9e02fc1da404180760052003c029000600542ac856d088200ec04d80070d7206e44e781d5116a03142358e3705aa185c744881d022203ac4e040078006022c3948003002a1564003808a80771104001856d030a1a24341846b0216122a018c003002a2cac3208d0a8053000c7568015802a050a00dcad316322a5452d82571625006666d8c0b0426339200ac011003600c400c80fd0006146c0ca80150a3e00b441a802900720bf46c9859903e23042014c0150006147c1f28173050a174408880030b06160428d80c90fd61c240a6811b06be0d740a0827306350066008801b00620054001851f003203f42c08583106a00e41f28173050a174408880030a3603243f58709029a046c0a0827302f50066001851f0a360bf400a802d0052100c2f8824302f61e7c70a8782802b000c064810d021e00540438193033200ec0a0804100320d9c399814d024e14f442e805c8083043c1b582ad13ea01ca01dc10f00760ab407680728077000c28f851b021a064c00a8049022a3aea018c01b002200b41538341006200ec0c981990712100201dc087021e0434001802d017a049401d80730ca6028201dc341054e02ac378836706c2337c0c586568063004400d804d0682000c0d28159023e194c09280310682069408f813d02ba010401d404d8022006c1a080030a3e146c03d873f054e03243028141007201261d482fd0d823aea01dc2fd000600b401484030ada00ec2f880e702ce0c7a014c06d005100d635c88f913cd006e00880490286006c001855b033a146c28f80c9005a0d1c03b83890112038c0268059004336ec61b80211ba5006e001851b09f600b400d8389009a0e4c0dc803501ea031a026c0030ab60324439804d02810226001855b005a1b4c2d587510e52013431f8e2680ef20d43488e268083010400140498006004406780490f3e000c2ad8e690332043c049860501920504046802d00ee0e24076814680ef000c3f586d3021e023408680c9005a07bc00d808900b2074463b81ad198901260e08011019e000c06b851f00ee1814024803880ef03240e081410022033c03b85d9019207040a080110006033c06b851f005a15b4075803b822200ec21c4077805a067c075807680930f9c3b3804881af004406781a5023e04640b48069005a01de03b8110819f00440f38002818f1ddc19d8a6680eb01d408980c6817f0de41bb803481773a8409640b5836a06fc5294063836a296a00fc003002e007c0e18228803f000c00b800100c6051411b801e814b0004090409d8266000c0998d5a803b00740078760813704742b68011023a21fc48040538ada15647618053083a324a045c8f7026609e203fc307016e122425785a080b701640e580f4808b0c3423e859d03b500ee2f68481080600a6078811080471a3c7654001852600044bb8016801b16ec66b80270f5500065b48023051e011405a829301ae0a2403f80010b7600a45fa8bf701fe11545f8817d001a3432014c28f000204c42eb4001804601fc045828f008a02d414980d717e6000439c82890526164409d82508003022c147829301ae2044000402380522f241478045011602d41498d5b01de016c01182230dda036c1bd8bdd0f1e1a5c01d83a30686026a045c08b013a1a1c184409d808a022c39c828f016a0a4c06b8c7880ff1ce403f808102760042045c28f00460272022c79f008901ee2b6814c80a300fc14580d1000600b403d80bf07121564153834100a2082408385b70b7611bc18186f3024d01ee001803f05160344143802d14b201ec0da89f080f70ea407d8b1f07420e242ac82a70682082408387f9162216dc2dd8b170aaa11bc21d8148807f0a9c1d4828b000600b4225807b071200fc00883410412041c2008cdf011616ec0ae851f0d82040a03dc3a9050e000c016807b01f6033c54a80a50c2e052c35786ad151e0e84075856d0b42122c218843b020a2a42052c287005a0ea407d8a9507420e242258003000a))) (q (q (ReplayFast.packedGroup 5 0x3a8409480010109023e250807b02a6026c0008ea08103016c2ee803509d201bc08b80550082000c250808100f7023c094808a80ab301c65e8ce9197d00d6292803500b601bc02880030bba065402a819b0f790156029813f094202240388317182100d6037800300b60154292807b005a014c01a806d01c60e2c14e407b80b601ec02ac3f50f0a210c09c80550ed2008c10640719ba630dc6748dc880df01bc02d8071014601040af40a588c60a12051c06f00b6055c038c3e7187a0ce2037c00300b6177425082ff008605cc43b846507d616640378163032a029c608406f87d6128402084e106da0d8c176875705d601bc1a4887080b7000c74b803f00ea00e42748165004201c4051805100b501c601c84e90f7a1e140b28d930b461664010807102d216a404440a389d2055429240a180ba1812049c33900fa010c1f5859d0b32225c258409180220104421405f8856017a025c4a10b9200e2003cb27000d00a6014804a811b05446ec408b825e149a044c6b90111016e02d806a811304dc0e181b714b5006e00d800c803f00f40338421012d007600e801e80ff01fc00f40878b0e007a041ce91003d01f605b801e80f7033400f40799a66007a03bc849003d01d63e9801e80e7223400f406d8912007a031c7f7003d01763cf801e80b3061400f4055896a007a029cd39003d01463f5801e809b104400f404b9cd2007a024c1df003d011e71b801e8083146c00f403f8ada007a01dc51f003d00d6399801e80671cdc00f40318b16007a017c585003d00b62c1801e8053156c00f40238ab2007a00acead003d004e00f856d1d8609ec24440098026002400a401f816606dc00f4009964e004c004401b815e00660698014802f079c09580470006029200ac01512fa06044c88965002e00644d687310201006600a897d0302264400b8737003201544c240198302264400b89a712ca1aec17788651c4213642308d33020100560ec8015002206d44b24015934e005c00a8d391309005600b8d3308c203644b2401382a60584068400d81e600ca003c0af1b65000e001800d000e03240df80a28007000c2ad8e69002a00ec003833d00260056064801500fa001a009c0190036000c003816b01921a24009401980360054003816b0192000c1a5834d1c4e1ccc00c401b802a000c28c801b0eca017c1f383e5050a05cc005859901960344145820b0d69006e00a80030a32001c06480231b16006c05780b48047001c06480290096043c08680070192000c03a807d0d1219f40114029800e006c0418c1b08aa30843428c228037001c064804a802b03243368141000e0cf433680030a32) (ReplayFast.packedGroup 4 0x110c021802500aa022a00bc063004638d404a8038801f007c210803d000e0262006c00d190200fc13a400d80c6027c036400b8886009c023400980020052003c143000300ec00380570001001e001803b00ba181400b800f000e014401987bd0112017400c800b0012006c0148db080170174016800d001600e401084431c6a17c431e88390805003617e803100e20f7c036400b894200fc0b584a3001601f40068071003a1a6a018c2fd00c609f4036402980120f9408d8dd2803301640048dd48017002c048400f802e001c0d281a1009a00cc3de81510112023408d86d304ee0c2c61740078052000c01d804100ae001c02f803d0fea003a003c003006600ec02e8007005a010400c8035006200240318e350886018406080371d66042431d807e80631ef45e68db11b86006c2698063088601b40228dd28033019c01d804105fa000c0ce805d012e239401b8047001216e2006c07300460192003c00300b200c401d805f00ba00cc07c800d000e0062019c05b00f2000c024805300d61b4c0198dec80d701ac0db80f480b7021c02bc03b014101560748082801f2bdc031400b8942128c011809302f230f4052800f0016015a01accef19d6290467640018102016c2ee803500de000c274811700aa01042508c2b011e01ec02084a102a6)) (q (ReplayFast.packedGroup 3 0x1e04c8007012d002e0018013001a002c6088443004638d402c82550eb9004e0118443000a00fc2f385c302ee00ba002c06d0012001422180d5002d0016004806d00c6016400680150032006c0028003002600ac6718c10800b016403680150036000c002401b8cfe02b2002c0230bbe018c004801500320034002804f182100160368059000a008c2ef80430036018c03f8ce28037018c0048015003201b402c800d00460f840258525182202c467140198046025406f85de800b00fc0118005000200ba002c063035206ac00286170886008c2ef8043004a018403482ed1692027401180050c2e177c22081a90356) (ReplayFast.packedGroup 2 0x7e01d40018007000a000405d8010800f001c000c03f000201da003c0e1000b00fc00280071e2e008c004841d005d00260048005000e0034220803f004600bc00585250942128c20f400b80ce003a003c005007e008c71a800b00ce00dc0038425005d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26709 : (runProg 6 (evenMask 217) (s26709,get4 s26709 0) p26709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z5050,Z962,Z962⟩,⟨(R u103 Z1809 103),Z6744,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2677 u84 84)⟩,⟨⟨(R u20 Z160 20),Z4033,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1229 88),(R Z5183 u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2022 103),Z7054,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u16 Z364 16),Z4518,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1389,Z5716,Z1389,Z1389⟩,⟨(R u60 Z2245 60),Z7492,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z580,Z4833,Z580,Z580⟩,⟨(R u93 Z1527 93),Z6214,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z7617 u64 64),Z2467,Z2467⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R Z5106 u78 78),Z1042,Z1042⟩,⟨Z1848,(R Z6833 u52 52),Z1848,Z1848⟩,Z2750⟩,⟨⟨(R u1 Z195 1),Z4104,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R Z7158 u52 52),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z455,Z4599,Z455,Z455⟩,⟨Z1411,(R Z5754 u106 106),Z1411,Z1411⟩,⟨(R (R Z2289 u106 106) u124 124),Z7520,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z613 u80 80),Z4863,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6406,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2510 113),(R Z7719 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R Z5128 u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6896,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2787⟩,⟨⟨Z273,(R Z4156 u78 78),Z273,Z273⟩,⟨Z1329,Z5577,Z1329,Z1329⟩,⟨Z2160,(R Z7272 u52 52),Z2160,Z2160⟩,Z3025⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4706,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1442,Z5856,Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R Z7539 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3321⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4907 u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1655 u80 80),Z6550,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7769 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z5151 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1950,Z6982,Z1950,Z1950⟩,(R u103 Z2829 103)⟩,⟨⟨(R u15 Z314 15),Z4374,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1353,Z5653,Z1353,Z1353⟩,⟨Z2219,Z7318,Z2219,Z2219⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R Z560 u79 79),(R Z4757 u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1486 93),Z6047,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z7557,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨Z883,Z4985,Z883,Z883⟩,⟨Z1750,(R (R Z6670 u52 52) u64 64),Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z7833 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u84 84),(R Z5091 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z6759,Z1820,Z1820⟩,(R u49 Z2682 49)⟩,⟨⟨Z174,(R Z4051 u78 78),Z174,Z174⟩,⟨(R u88 Z1236 88),Z5438,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7086,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u88 Z2881 88)⟩,⟨⟨Z380,(R Z4528 u106 106),Z380,Z380⟩,⟨Z1394,Z5721,Z1394,Z1394⟩,⟨Z2253,Z7496,Z2253,Z2253⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z585,Z4844,Z585,Z585⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6274,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7625,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R Z5111 u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1858,(R Z6850 u52 52),Z1858,Z1858⟩,Z2763⟩,⟨⟨(R u65 Z232 65),(R Z4135 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z7204,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z2961 60)⟩,⟨⟨Z471,(R Z4651 u106 106),Z471,Z471⟩,⟨(R u20 Z1415 20),Z5774,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2297 45),Z7524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4870,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z6426 u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7724,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R Z5133 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6946,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2802⟩,⟨⟨Z285,(R Z4167 u78 78),Z285,Z285⟩,⟨Z1335,Z5599,Z1335,Z1335⟩,⟨Z2191,Z7285,Z2191,Z2191⟩,Z3043⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4733 u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5962,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7543 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3335⟩,⟨⟨(R u16 Z789 16),(R Z4911 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6582,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7785 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R Z5158 u78 78) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1968,Z6988,Z1968,Z1968⟩,(R u103 Z2833 103)⟩,⟨⟨(R u103 Z333 103),Z4404,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1357,Z5662,Z1357,Z1357⟩,⟨Z2224,Z7351,Z2224,Z2224⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨(R Z564 u79 79),(R Z4762 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1491 93),(R Z6070 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7563 u64 64),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3427⟩,⟨⟨Z927,Z5003,Z927,Z927⟩,⟨Z1761,Z6682,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z7838 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z991 20),(R Z5096 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1827,(R Z6800 u52 52),Z1827,Z1827⟩,(R u113 Z2719 113)⟩,⟨⟨Z182,Z4078,Z182,Z182⟩,⟨(R u88 Z1243 88),Z5458,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2041,Z7091,Z2041,Z2041⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4535,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1401,(R Z5734 u106 106),Z1401,Z1401⟩,⟨(R u60 Z2259 60),Z7512,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3234 u64 64)⟩,⟨⟨Z599,Z4850,Z599,Z599⟩,⟨(R u29 Z1555 29),Z6351,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R Z7696 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5117 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),(R Z6868 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2772⟩,⟨⟨Z256,(R Z4144 u78 78),Z256,Z256⟩,⟨(R u93 Z1299 93),Z5537,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),Z7208,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z477,(R Z4671 u106 106),Z477,Z477⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5785,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2307 45),Z7528,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3300⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4885 u106 106),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1606,Z6494,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z7742 u52 52) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1135 88),(R Z5139 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1930,(R Z6951 u104 104),Z1930,Z1930⟩,Z2815⟩,⟨⟨(R Z294 u78 78),(R Z4172 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1343,Z5604,Z1343,Z1343⟩,⟨Z2199,Z7309,Z2199,Z2199⟩,(R Z3047 u124 124)⟩,⟨⟨(R u15 Z531 15),(R Z4744 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1469 29),Z5986,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z7547,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨(R u16 Z803 16),(R Z4916 u78 78),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6630 u52 52),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7805 u52 52) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3979 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),(R Z5164 u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1973 u104 104),(R Z7021 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R Z2862 u24 24) u52 52) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4451,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1369,Z5693,Z1369,Z1369⟩,⟨Z2237,(R Z7377 u52 52),Z2237,Z2237⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z569,Z4803,Z569,Z569⟩,⟨(R (R u93 Z1499 93) u125 125),Z6118,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7583,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3455⟩,⟨⟨(R Z931 u84 84),Z5008,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1786 u39 39),Z6713,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),Z7846,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u20 Z1011 20) u24 24) u52 52),(R Z5102 u78 78),(R (R (R u20 Z1011 20) u24 24) u52 52),(R (R (R u20 Z1011 20) u24 24) u52 52)⟩,⟨(R Z1839 u52 52),Z6813,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2737⟩,⟨⟨(R Z191 u84 84),(R Z4095 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5469,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2046,(R Z7101 u52 52),Z2046,Z2046⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z434 65),Z4551,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5742,Z1407,Z1407⟩,⟨Z2273,(R Z7516 u52 52),Z2273,Z2273⟩,Z3243⟩,⟨⟨Z606,Z4855,Z606,Z606⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6378 u52 52),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),(R Z7708 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5122 u78 78),Z1114,Z1114⟩,⟨(R Z1870 u104 104),(R (R Z6873 u52 52) u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z267,(R Z4148 u78 78),Z267,Z267⟩,⟨Z1316,Z5547,Z1316,Z1316⟩,⟨Z2156,(R Z7242 u52 52),Z2156,Z2156⟩,(R u60 Z3005 60)⟩,⟨⟨Z485,Z4693,Z485,Z485⟩,⟨(R u60 Z1429 60),Z5810,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z7533 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3310⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4894,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u88 Z1641 88),Z6514,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2527 49),(R Z7755 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R Z5144 u78 78),Z1146,Z1146⟩,⟨Z1940,Z6955,Z1940,Z1940⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z298 u78 78),(R Z4187 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,(R Z5618 u106 106),Z1347,Z1347⟩,⟨Z2212,Z7313,Z2212,Z2212⟩,(R u60 Z3055 60)⟩,⟨⟨Z546,(R Z4753 u78 78),Z546,Z546⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z7553 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,(R Z6654 u52 52),Z1730,Z1730⟩,⟨(R u49 Z2587 49),(R Z7821 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4006,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1183 88),(R (R Z5177 u78 78) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2015 103),(R (R Z7026 u52 52) u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2867⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨Z1383,(R Z5710 u106 106),Z1383,Z1383⟩,⟨Z2241,Z7390,Z2241,Z2241⟩,(R u126 Z3198 126)⟩,⟨⟨Z574,Z4821,Z574,Z574⟩,⟨(R u29 Z1503 29),Z6170,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2448 16),(R Z7591 u52 52),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3463⟩,⟨⟨Z936,(R Z5036 u106 106),Z936,Z936⟩,⟨(R Z1791 u39 39),(R Z6725 u52 52),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2660,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z5088 u78 78),Z979,Z979⟩,⟨Z1815,Z6753,Z1815,Z1815⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u20 Z161 20),Z4034,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1230 88),(R Z5186 u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2023 103),Z7082,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u88 Z2875 88)⟩,⟨⟨Z366,Z4520,Z366,Z366⟩,⟨Z1390,(R Z5718 u106 106),Z1390,Z1390⟩,⟨(R u60 Z2248 60),(R Z7493 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u16 Z582 16),Z4839,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),Z6239,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R Z7618 u52 52),Z2473,Z2473⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R Z5108 u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z6834,Z1852,Z1852⟩,(R Z2756 u62 62)⟩,⟨⟨(R u65 Z221 65),Z4107,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),Z5502,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2055 u39 39),Z7165,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2946⟩,⟨⟨Z459,Z4604,Z459,Z459⟩,⟨Z1412,Z5756,Z1412,Z1412⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7521 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z614 u80 80),Z4864,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),Z6407,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z7720 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R Z5129 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z6903,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2791⟩,⟨⟨Z276,(R (R Z4162 u78 78) u106 106),Z276,Z276⟩,⟨Z1330,Z5580,Z1330,Z1330⟩,⟨Z2161,(R Z7278 u52 52),Z2161,Z2161⟩,Z3037⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4707,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1445,Z5865,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z7540 u52 52) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4908 u78 78),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6562,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7770 u52 52) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R Z5152 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R Z6984 u104 104),Z1956,Z1956⟩,(R u103 Z2830 103)⟩,⟨⟨(R u15 Z317 15),Z4378,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1354,Z5657,Z1354,Z1354⟩,⟨Z2220,(R Z7319 u64 64),Z2220,Z2220⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R Z561 u79 79),(R Z4758 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7558,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3413⟩,⟨⟨(R u20 Z894 20),Z4986,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1751,(R (R Z6671 u52 52) u64 64),Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z7834 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R Z5092 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,(R Z6773 u52 52),Z1822,Z1822⟩,Z2705⟩,⟨⟨Z176,(R Z4052 u78 78),Z176,Z176⟩,⟨(R u88 Z1237 88),Z5449,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7087 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u88 Z2884 88)⟩,⟨⟨(R u88 Z382 88),Z4531,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,Z5724,Z1395,Z1395⟩,⟨(R u60 Z2254 60),Z7498,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3211⟩,⟨⟨Z593,Z4845,Z593,Z593⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6290 u64 64),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7689 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z5114 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R (R Z6857 u52 52) u104 104),Z1859,Z1859⟩,(R u126 Z2768 126)⟩,⟨⟨Z244,(R Z4138 u78 78),Z244,Z244⟩,⟨(R u93 Z1287 93),Z5532,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z7205,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z472,(R Z4655 u106 106),Z472,Z472⟩,⟨(R u60 Z1417 60),Z5775,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R Z7525 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4871,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z6430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z7725,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3570⟩⟩,⟨⟨⟨Z87,Z3856,Z87,Z87⟩,⟨(R u88 Z1132 88),(R Z5134 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1924,Z6948,Z1924,Z1924⟩,Z2805⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨Z1336,(R Z5601 u106 106),Z1336,Z1336⟩,⟨Z2194,(R Z7286 u64 64),Z2194,Z2194⟩,Z3044⟩,⟨⟨Z512,Z4738,Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),Z5966,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2329,(R Z7544 u104 104),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R u16 Z791 16),(R Z4912 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6599 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z7789,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1175 88),(R Z5159 u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,Z6990,Z1969,Z1969⟩,Z2835⟩,⟨⟨(R u103 Z336 103),Z4422,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,Z5668,Z1358,Z1358⟩,⟨Z2225,(R Z7356 u52 52),Z2225,Z2225⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z565,(R Z4763 u78 78),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z6078 u52 52),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7566 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3451⟩,⟨⟨Z928,(R Z5005 u106 106),Z928,Z928⟩,⟨(R Z1762 u106 106),Z6690,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z7839 u52 52) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),(R Z5097 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1829,Z6801,Z1829,Z1829⟩,(R u113 Z2720 113)⟩,⟨⟨Z185,Z4079,Z185,Z185⟩,⟨(R u88 Z1247 88),Z5459,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2042,Z7092,Z2042,Z2042⟩,Z2916⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨Z1402,(R Z5737 u106 106),Z1402,Z1402⟩,⟨(R u60 Z2261 60),Z7513,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z600,(R Z4852 u106 106),Z600,Z600⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6358,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2492 49),(R Z7699 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z5118 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),(R Z6869 u52 52),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 Z2774 126)⟩,⟨⟨Z261,(R Z4145 u78 78),Z261,Z261⟩,⟨Z1304,Z5538,Z1304,Z1304⟩,⟨Z2150,(R Z7209 u52 52),Z2150,Z2150⟩,Z2999⟩,⟨⟨Z478,Z4676,Z478,Z478⟩,⟨(R u20 Z1424 20),(R Z5797 u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7529,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4889,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u16 Z1618 16),(R Z6502 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2519 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),(R (R Z5141 u78 78) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1935,Z6952,Z1935,Z1935⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z295 u78 78),(R Z4174 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1344,Z5607,Z1344,Z1344⟩,⟨Z2209,Z7310,Z2209,Z2209⟩,(R Z3048 u124 124)⟩,⟨⟨Z536,Z4745,Z536,Z536⟩,⟨(R u29 Z1470 29),(R Z5998 u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z7549,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4917 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z7806 u52 52) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),(R (R Z5172 u78 78) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1974 u104 104),(R Z7022 u52 52),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z353,Z4452,Z353,Z353⟩,⟨Z1380,Z5698,Z1380,Z1380⟩,⟨Z2238,(R Z7382 u64 64),Z2238,Z2238⟩,(R u126 Z3195 126)⟩,⟨⟨(R u16 Z570 16),Z4808,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1500,Z6126,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z7584,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩,⟨⟨(R Z932 u84 84),Z5011,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u39 39),Z6717,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R Z7847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z1013 20) u52 52),(R Z5103 u78 78),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R Z1844 u52 52),Z6829,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2738⟩,⟨⟨(R Z192 u84 84),Z4099,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z5476,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z2047,Z7103,Z2047,Z2047⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z441 65),Z4552,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5743,Z1408,Z1408⟩,⟨Z2275,Z7517,Z2275,Z2275⟩,Z3246⟩,⟨⟨Z607,Z4858,Z607,Z607⟩,⟨(R u29 Z1566 29),Z6382,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R Z7710 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R Z5123 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,Z6876,Z1871,Z1871⟩,Z2779⟩,⟨⟨Z268,(R Z4151 u78 78),Z268,Z268⟩,⟨Z1323,Z5554,Z1323,Z1323⟩,⟨Z2157,Z7243,Z2157,Z2157⟩,(R u60 Z3006 60)⟩,⟨⟨Z488,Z4694,Z488,Z488⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5843 u106 106),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2317 109),Z7536,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4897,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u88 Z1643 88),Z6518,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2528 49),(R Z7757 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R Z5147 u78 78),Z1148,Z1148⟩,⟨Z1943,Z6957,Z1943,Z1943⟩,Z2822⟩,⟨⟨(R Z299 u78 78),(R Z4188 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1348,Z5620,Z1348,Z1348⟩,⟨Z2214,(R Z7314 u52 52),Z2214,Z2214⟩,(R u60 Z3056 60)⟩,⟨⟨Z547,(R Z4754 u78 78),Z547,Z547⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6018,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7554 u52 52),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3376⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z6658 u52 52),Z1734,Z1734⟩,⟨(R u49 Z2588 49),(R (R Z7822 u52 52) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4030,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1184 88),(R Z5178 u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2016 103),Z7029,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2868⟩,⟨⟨(R u16 Z358 16),Z4514,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1384,Z5711,Z1384,Z1384⟩,⟨Z2242,(R Z7394 u64 64),Z2242,Z2242⟩,(R u126 Z3199 126)⟩,⟨⟨(R u16 Z576 16),Z4822,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1505 29),Z6190,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2450 16),(R (R Z7606 u52 52) u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3465⟩,⟨⟨(R u20 Z941 20),(R Z5037 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1796 103),Z6726,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2666,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R Z5089 u78 78),Z980,Z980⟩,⟨Z1818,Z6757,Z1818,Z1818⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨Z163,Z4046,Z163,Z163⟩,⟨(R u88 Z1231 88),(R Z5189 u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7084,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2877⟩,⟨⟨(R u16 Z368 16),(R Z4526 u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1392,Z5719,Z1392,Z1392⟩,⟨(R u60 Z2250 60),Z7494,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u16 Z583 16),Z4840,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6250,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7621 u52 52),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),(R Z5109 u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1853,Z6837,Z1853,Z1853⟩,Z2757⟩,⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),Z5510,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z7169 u64 64),Z2083,Z2083⟩,(R u60 Z2949 60)⟩,⟨⟨Z465,Z4619,Z465,Z465⟩,⟨Z1413,(R Z5769 u106 106),Z1413,Z1413⟩,⟨(R (R Z2292 u106 106) u124 124),Z7522,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z616 u80 80),Z4867,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6418 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z7721 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),(R (R Z5131 u78 78) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),(R Z6911 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2794⟩,⟨⟨Z277,(R (R Z4163 u78 78) u106 106),Z277,Z277⟩,⟨Z1331,Z5593,Z1331,Z1331⟩,⟨Z2162,(R Z7281 u52 52),Z2162,Z2162⟩,Z3038⟩,⟨⟨(R Z509 u106 106),Z4708,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1451,Z5954,Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z7541 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4909 u78 78),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6567 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7776 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),(R Z5153 u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,(R Z6986 u52 52),Z1957,Z1957⟩,Z2831⟩,⟨⟨(R Z323 u39 39),Z4402,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,Z5658,Z1355,Z1355⟩,⟨Z2222,(R Z7326 u52 52),Z2222,Z2222⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z562,(R Z4759 u78 78),Z562,Z562⟩,⟨(R u93 Z1489 93),Z6058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z7559,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3417⟩,⟨⟨Z908,Z4997,Z908,Z908⟩,⟨(R Z1759 u106 106),Z6674,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7835 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z5093 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1823,Z6795,Z1823,Z1823⟩,(R u113 Z2708 113)⟩,⟨⟨Z178,Z4071,Z178,Z178⟩,⟨(R u88 Z1241 88),Z5454,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7088,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u88 Z385 88),Z4532,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1396,(R Z5732 u106 106),Z1396,Z1396⟩,⟨(R u60 Z2256 60),Z7499,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R Z3232 u64 64)⟩,⟨⟨Z594,Z4848,Z594,Z594⟩,⟨Z1553,(R Z6291 u64 64),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7691 u52 52),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z5115 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R Z6858 u104 104),Z1860,Z1860⟩,(R u126 Z2769 126)⟩,⟨⟨Z247,(R Z4139 u78 78),Z247,Z247⟩,⟨(R u93 Z1292 93),(R Z5535 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z7206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z475,(R Z4656 u106 106),Z475,Z475⟩,⟨(R u20 Z1418 20),Z5779,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2299 45),Z7526,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3298⟩,⟨⟨(R u16 Z682 16),Z4875,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1594 93),Z6434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R Z7726 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u88 Z1133 88),(R Z5137 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1925,Z6949,Z1925,Z1925⟩,(R Z2808 u39 39)⟩,⟨⟨Z289,(R Z4170 u78 78),Z289,Z289⟩,⟨Z1337,Z5602,Z1337,Z1337⟩,⟨Z2197,(R Z7289 u64 64),Z2197,Z2197⟩,Z3045⟩,⟨⟨(R u15 Z518 15),Z4740,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5974,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7545 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R u16 Z794 16),(R (R Z4914 u78 78) u106 106),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6606 u52 52) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7797 u52 52) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1177 88),(R Z5160 u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1971 u104 104),(R Z6995 u52 52),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2840⟩,⟨⟨(R u103 Z342 103),Z4426,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,Z5675,Z1359,Z1359⟩,⟨Z2235,(R Z7364 u52 52),Z2235,Z2235⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z566 16),(R Z4764 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),Z6082,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7580 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3452⟩,⟨⟨Z929,Z5006,Z929,Z929⟩,⟨(R Z1763 u106 106),Z6694,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R (R Z7842 u52 52) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),(R Z5098 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,(R Z6810 u104 104),Z1831,Z1831⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z188 u84 84),Z4080,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z5463,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2043,Z7093,Z2043,Z2043⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z408 1),Z4538,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5738,Z1403,Z1403⟩,⟨(R u60 Z2262 60),(R Z7514 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3237⟩,⟨⟨Z601,Z4853,Z601,Z601⟩,⟨(R u29 Z1557 29),(R Z6370 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),(R (R Z7706 u52 52) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5120 u78 78) u106 106),Z1091,Z1091⟩,⟨(R Z1867 u104 104),(R Z6870 u52 52),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2775 126)⟩,⟨⟨Z262,(R Z4146 u78 78),Z262,Z262⟩,⟨Z1307,Z5541,Z1307,Z1307⟩,⟨Z2151,(R Z7221 u52 52),Z2151,Z2151⟩,(R u60 Z3002 60)⟩,⟨⟨Z480,Z4679,Z480,Z480⟩,⟨(R u60 Z1426 60),Z5802,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z7531 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4890,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6510 u52 52),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7748 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),(R Z5142 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1936,(R Z6953 u52 52),Z1936,Z1936⟩,Z2818⟩,⟨⟨Z296,(R Z4175 u78 78),Z296,Z296⟩,⟨Z1345,Z5612,Z1345,Z1345⟩,⟨Z2210,Z7311,Z2210,Z2210⟩,(R Z3049 u124 124)⟩,⟨⟨Z541,Z4746,Z541,Z541⟩,⟨(R u29 Z1473 29),Z6002,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z7551 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6638,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R (R Z7807 u52 52) u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,⟨(R u88 Z1181 88),(R (R Z5173 u78 78) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,(R Z7023 u52 52),Z1975,Z1975⟩,(R (R (R Z2865 u24 24) u52 52) u64 64)⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨Z1381,Z5701,Z1381,Z1381⟩,⟨Z2239,(R Z7383 u52 52),Z2239,Z2239⟩,(R u126 Z3196 126)⟩,⟨⟨(R u16 Z572 16),Z4809,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1501 29),(R Z6146 u52 52),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7586,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3458⟩,⟨⟨(R Z933 u84 84),Z5016,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),Z6721,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),(R Z7848 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z1014 20) u24 24) u52 52),(R Z5104 u78 78),(R (R (R u20 Z1014 20) u24 24) u52 52),(R (R (R u20 Z1014 20) u24 24) u52 52)⟩,⟨Z1846,(R Z6831 u104 104),Z1846,Z1846⟩,Z2746⟩,⟨⟨(R Z193 u84 84),Z4102,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z5489 u106 106),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2049,(R Z7122 u52 52),Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),Z4572,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5746,Z1409,Z1409⟩,⟨Z2277,Z7518,Z2277,Z2277⟩,(R Z3258 u125 125)⟩,⟨⟨Z611,(R Z4861 u106 106),Z611,Z611⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6386,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2508 113),Z7713,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R Z5126 u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1879 45),Z6887,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u126 Z2780 126)⟩,⟨⟨Z269,(R Z4154 u78 78),Z269,Z269⟩,⟨Z1327,(R Z5567 u106 106),Z1327,Z1327⟩,⟨Z2158,(R Z7259 u52 52),Z2158,Z2158⟩,(R u60 Z3009 60)⟩,⟨⟨Z499,Z4695,Z499,Z499⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5846 u106 106),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2318 109),Z7537,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4900,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u88 Z1647 88),(R Z6538 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2530 49),(R (R Z7758 u52 52) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1164,(R Z5148 u78 78),Z1164,Z1164⟩,⟨Z1947,Z6960,Z1947,Z1947⟩,(R u103 Z2827 103)⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1349,Z5643,Z1349,Z1349⟩,⟨Z2215,Z7316,Z2215,Z2215⟩,(R u60 Z3062 60)⟩,⟨⟨Z548,(R Z4755 u78 78),Z548,Z548⟩,⟨(R u93 Z1484 93),Z6022,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7555 u52 52),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z6662 u52 52),Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z7824,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4031,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1193,(R Z5179 u78 78),Z1193,Z1193⟩,⟨(R u103 Z2019 103),(R Z7033 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u88 Z2870 88)⟩,⟨⟨Z360,Z4515,Z360,Z360⟩,⟨Z1385,Z5712,Z1385,Z1385⟩,⟨Z2243,Z7490,Z2243,Z2243⟩,(R u126 Z3200 126)⟩,⟨⟨(R u16 Z577 16),Z4829,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1506 29),Z6206,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2453 16),(R Z7608 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3471⟩,⟨⟨(R u20 Z943 20),Z5042,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u103 Z1797 103),(R Z6742 u52 52),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2675 u124 124),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z983 u84 84),(R Z5090 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,(R Z6758 u52 52),Z1819,Z1819⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨Z172,(R Z4050 u78 78),Z172,Z172⟩,⟨(R u88 Z1235 88),Z5426,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7085,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u16 Z371 16),(R Z4527 u106 106),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1393,Z5720,Z1393,Z1393⟩,⟨(R u60 Z2252 60),(R Z7495 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u16 Z584 16),Z4843,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1531 93),(R Z6270 u52 52),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R (R Z7622 u52 52) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u29 Z1051 29),(R Z5110 u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,(R Z6842 u52 52),Z1854,Z1854⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z227 65),(R Z4134 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5516,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z7202,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2950 60)⟩,⟨⟨Z466,(R Z4650 u106 106),Z466,Z466⟩,⟨Z1414,(R Z5770 u106 106),Z1414,Z1414⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7523 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z617 u80 80),(R Z4869 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1583 93),Z6422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R (R Z7722 u52 52) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1124 88),(R Z5132 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6918,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2796⟩,⟨⟨Z283,(R Z4166 u78 78),Z283,Z283⟩,⟨Z1333,Z5598,Z1333,Z1333⟩,⟨Z2189,Z7284,Z2189,Z2189⟩,Z3042⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4719,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5958,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7542 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4910 u78 78),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6578 u52 52),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7781 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),(R Z5156 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z6987,Z1967,Z1967⟩,(R u103 Z2832 103)⟩,⟨⟨(R u103 Z330 103),Z4403,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,Z5659,Z1356,Z1356⟩,⟨Z2223,Z7330,Z2223,Z2223⟩,(R u60 (R Z3076 u52 52) 60)⟩,⟨⟨(R Z563 u79 79),(R (R Z4761 u78 78) u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1490 93),Z6062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z7560 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3422⟩,⟨⟨Z926,Z5002,Z926,Z926⟩,⟨(R Z1760 u106 106),Z6678,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z7836 u52 52) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R (R Z5095 u78 78) u106 106),Z988,Z988⟩,⟨Z1825,(R Z6798 u104 104),Z1825,Z1825⟩,(R u113 Z2713 113)⟩,⟨⟨Z180,Z4075,Z180,Z180⟩,⟨(R u88 Z1242 88),(R Z5457 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2029 103),(R Z7089 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2893⟩,⟨⟨(R u88 Z391 88),Z4534,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1400,(R Z5733 u106 106),Z1400,Z1400⟩,⟨(R u60 Z2258 60),(R Z7500 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R Z3233 u64 64)⟩,⟨⟨Z595,Z4849,Z595,Z595⟩,⟨(R u29 Z1554 29),Z6350,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z7692,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z5116 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z6863 u52 52),Z1864,Z1864⟩,(R u126 Z2771 126)⟩,⟨⟨Z250,(R Z4143 u78 78),Z250,Z250⟩,⟨(R u93 Z1293 93),Z5536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R Z7207 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z476,(R Z4670 u106 106),Z476,Z476⟩,⟨(R u60 Z1420 60),Z5782,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z7527,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3299⟩,⟨⟨(R Z696 u13 13),(R Z4884 u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1604 u79 79),(R Z6447 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2517 113),(R Z7735 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),(R Z5138 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1927,Z6950,Z1927,Z1927⟩,(R Z2810 u39 39)⟩,⟨⟨Z292,(R Z4171 u78 78),Z292,Z292⟩,⟨Z1342,Z5603,Z1342,Z1342⟩,⟨Z2198,Z7307,Z2198,Z2198⟩,(R Z3046 u124 124)⟩,⟨⟨(R u15 Z519 15),Z4741,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1468 29),Z5978,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z7546 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u16 Z796 16),(R Z4915 u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6610 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7803 u52 52) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1178 88),(R Z5161 u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1972 u104 104),(R (R Z7010 u52 52) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2843⟩,⟨⟨(R u103 Z345 103),Z4450,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z5688 u106 106),Z1360,Z1360⟩,⟨Z2236,(R (R Z7371 u52 52) u104 104),Z2236,Z2236⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z567,(R Z4767 u78 78),Z567,Z567⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),(R Z7582 u52 52),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3454⟩,⟨⟨(R Z930 u84 84),Z5007,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R Z6710 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7844,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),(R Z5101 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,(R Z6812 u52 52),Z1833,Z1833⟩,Z2734⟩,⟨⟨(R Z190 u84 84),Z4087,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5468,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2044,(R Z7094 u64 64),Z2044,Z2044⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z420 1),Z4550,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1406,Z5739,Z1406,Z1406⟩,⟨Z2264,Z7515,Z2264,Z2264⟩,Z3242⟩,⟨⟨Z605,Z4854,Z605,Z605⟩,⟨(R u29 Z1564 29),Z6374,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z7707 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5121 u78 78),Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R Z6872 u52 52),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 Z2777 126)⟩,⟨⟨Z263,(R Z4147 u78 78),Z263,Z263⟩,⟨Z1315,Z5546,Z1315,Z1315⟩,⟨Z2152,Z7241,Z2152,Z2152⟩,(R u60 Z3003 60)⟩,⟨⟨Z481,Z4691,Z481,Z481⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5807,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2314 109),Z7532,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4893,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u88 Z1637 88),(R Z6511 u52 52),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2522,Z7752,Z2522,Z2522⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R Z5143 u78 78),Z1140,Z1140⟩,⟨Z1937,Z6954,Z1937,Z1937⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z297 u78 78),(R Z4186 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1346,Z5613,Z1346,Z1346⟩,⟨Z2211,(R Z7312 u104 104),Z2211,Z2211⟩,(R Z3050 u124 124)⟩,⟨⟨Z542,Z4747,Z542,Z542⟩,⟨(R u29 Z1474 29),(R Z6006 u52 52),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z7552 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4955,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,(R Z6651 u64 64),Z1729,Z1729⟩,⟨Z2575,(R Z7810 u104 104),Z2575,Z2575⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,⟨(R u88 Z1182 88),(R (R Z5174 u78 78) u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1976 u104 104),(R Z7025 u52 52),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R (R Z2866 u24 24) u52 52) u64 64)⟩,⟨⟨(R u16 Z355 16),Z4495,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1382,Z5708,Z1382,Z1382⟩,⟨Z2240,(R Z7384 u52 52),Z2240,Z2240⟩,(R u126 Z3197 126)⟩,⟨⟨Z573,Z4816,Z573,Z573⟩,⟨(R u29 Z1502 29),Z6150,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z7587 u64 64),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z934,Z5024,Z934,Z934⟩,⟨Z1789,(R Z6723 u104 104),Z1789,Z1789⟩,Z2626,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z1015 20) u24 24) u52 52),(R Z5105 u78 78),(R (R (R u20 Z1015 20) u24 24) u52 52),(R (R (R u20 Z1015 20) u24 24) u52 52)⟩,⟨Z1847,Z6832,Z1847,Z1847⟩,Z2747⟩,⟨⟨Z194,Z4103,Z194,Z194⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨(R Z2052 u39 39),(R Z7152 u52 52),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z447 65),(R Z4596 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5749,Z1410,Z1410⟩,⟨Z2286,Z7519,Z2286,Z2286⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z612 u80 80),Z4862,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1568 29),(R Z6399 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R Z7718 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),(R Z5127 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1894 u39 39),Z6890,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2783⟩,⟨⟨Z270,(R Z4155 u78 78),Z270,Z270⟩,⟨Z1328,Z5572,Z1328,Z1328⟩,⟨Z2159,(R (R Z7266 u52 52) u104 104),Z2159,Z2159⟩,Z3018⟩,⟨⟨(R Z506 u78 78),Z4696,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1440,Z5853,Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R Z7538 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4906 u78 78),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u88 Z1650 88),(R Z6546 u52 52),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),Z7761,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5150 u78 78) u106 106),Z1167,Z1167⟩,⟨Z1948,(R Z6965 u52 52),Z1948,Z1948⟩,Z2828⟩,⟨⟨(R u15 Z308 15),Z4352,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1352,Z5646,Z1352,Z1352⟩,⟨Z2217,Z7317,Z2217,Z2217⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z559 u79 79),(R Z4756 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1485 93),(R Z6026 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z7556 u52 52) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z6666 u52 52),Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z7825,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4032,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1200,(R Z5182 u78 78),Z1200,Z1200⟩,⟨(R u103 Z2021 103),Z7039,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2871⟩,⟨⟨(R u16 Z362 16),Z4516,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1388,Z5713,Z1388,Z1388⟩,⟨Z2244,Z7491,Z2244,Z2244⟩,(R u126 Z3202 126)⟩,⟨⟨(R u16 Z578 16),(R Z4831 u106 106),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1508 29),(R Z6210 u52 52),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R Z7612 u52 52),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3472⟩,⟨⟨(R u20 Z945 20),Z5047,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u103 Z1808 103),Z6743,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2676 u84 84) u124 124),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26709 ok26709)
