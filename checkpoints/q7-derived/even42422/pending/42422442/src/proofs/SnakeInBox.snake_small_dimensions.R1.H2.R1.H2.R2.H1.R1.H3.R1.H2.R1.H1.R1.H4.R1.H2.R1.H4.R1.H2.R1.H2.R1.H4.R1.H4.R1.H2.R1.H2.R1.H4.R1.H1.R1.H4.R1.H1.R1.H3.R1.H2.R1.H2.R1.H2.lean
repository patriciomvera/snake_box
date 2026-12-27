import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 7674674279463350894614) (lf 57349)) (node (lf 15637881009) (lf 864786796906020910) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 882795697320525860) (lf 1040479) (lf 1040479))) (node (node (lf 13356032135) (lf 3375405) (lf 1107982276497424422) (lf 13356032135)) (node (lf 131403384938639) (lf 918841539252813888) (lf 131403384938639) (lf 131403384938639)) (node (lf 7969930299079227113608) (lf 7896125293534955274286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422740499) (lf 3514795) (lf 9076861041537218084932) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 131949851967555) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 9298122883533751631926) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 157236471513102) (lf 112161125400592) (lf 157236471513102) (lf 157236471513102)) (node (lf 4362575925) (lf 1008918473160097808) (lf 4362575925) (lf 4362575925)) (node (lf 135804250415303) (lf 96767426232328) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 972867688995258382) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 3293443) (lf 7305658340891777351716) (lf 1204363)) (node (lf 11745452171) (lf 1135002774548742190) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 1062940781927301158) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624500363) (lf 3391803) (lf 1107986675215024184) (lf 13624500363)) (node (lf 132504104607917) (lf 963880277192015939) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 7896026217641687826484) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1130537660848177232) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925139) (lf 3285391) (lf 9003074071839315427408) (lf 12147925139)) (node (lf 135801968320663) (lf 819749693805658128) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948553) (lf 9298077853035035983936) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 1098997065461956616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1466531) (lf 10939777040) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 7084324429206577840156) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509769) (lf 1130537656016338952) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 1108004265119367182) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 1107982276363206692) (lf 4630814725)) (node (lf 130303739125901) (lf 1080962874132160564) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 8855401020266358947884) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 138004279984232) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3342661) (lf 1062977067220303976) (lf 95118293049477)) (node (lf 31339638464533) (lf 1008918479804039244) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301325) (lf 7896125296833490157620) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461640) (lf 1130538762238869612) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100065692762246) (lf 3539321) (lf 100065692762246) (lf 100065692762246)) (node (lf 466997) (lf 1135002771930857488) (lf 466997) (lf 466997)) (node (lf 16443449555) (lf 9298167929425630068808) (lf 16443449555) (lf 16443449555)) (node (lf 62129722695761) (lf 8781388846397831544844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 56628540203047) (lf 963856087936163868) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 7379508363183486566428) (lf 12953575599) (lf 12953575599)) (node (lf 1827019) (lf 1130493676355878932) (lf 1827019) (lf 1827019)) (node (lf 135805928128694) (lf 1098975076034707476) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 9076689887159191650340) (lf 4764803079)) (node (lf 61026049810447) (lf 1008906378532118582) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 7527091332868290822190) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 3277139) (lf 1044953873154637880) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1135024766928781398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040845521) (lf 7896071254737473241142) (lf 16040845521) (lf 16040845521)) (node (lf 68727060930637) (lf 792723703497785352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 3539327) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 1080963973643681808) (lf 1548467) (lf 1548467)) (node (lf 1098999269854691476) (lf 9298167937122211463254) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16175145169) (lf 972891878117212172) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416508069) (lf 878301994438541356) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 9298059818845317169180) (lf 12953526449) (lf 12953526449)) (node (lf 1843421) (lf 138000521674774) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 6789140491931134230550) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548871) (lf 16175079617) (lf 7674728322658879438870) (lf 548871)) (node (lf 1044936280432230564) (lf 918829986595848227) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 7379508371979579588652) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1062939682415673380) (lf 1843297) (lf 1843297))) (node (node (lf 1140924421) (lf 3359023) (lf 8707800042780114944038) (lf 1140924421)) (node (lf 8781442908838841073806) (lf 1008911880586788928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 918829989951537198) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 138003206422598) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 3228003) (lf 1044953874094161990) (lf 14161207443)) (node (lf 101717107957911) (lf 138551552360572) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192781) (lf 1008906380545622070) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 972885280778911752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1835164) (lf 117658683621392) (lf 1835164) (lf 1835164)) (node (lf 4094074925) (lf 1008923970718318608) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 792724803412082702) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8781397866791225835556) (lf 1597587)) (node (lf 59926403964965) (lf 95665967882286) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 7527172396562072010796) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 101166882185272) (lf 876645) (lf 876645))) (node (node (lf 42332338626571) (lf 3350935) (lf 936857585956028486) (lf 42332338626571)) (node (lf 3691421747) (lf 1080973869248479299) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 819754096684089396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161895) (lf 129756868862060) (lf 7584161895) (lf 7584161895))) (node (node (lf 12147925125) (lf 3457393) (lf 1108013066178445416) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 963864884028997648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353741) (lf 963875881829974080) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 792711609138135052) (lf 16175194347) (lf 16175194347))) (node (node (lf 10773348923200854310916) (lf 810737553593761820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 8855211860285916020764) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 96767426265100) (lf 761939) (lf 761939)) (node (lf 8523800679) (lf 7305586274501646270484) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 972878685588095012) (lf 13221568645)) (node (lf 130304007577741) (lf 98964502765620) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 9298167914032467279916) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 138004682637422) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 3342663) (lf 1108015262517346412) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 1135019264605519939) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 918833288486420532) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235))) (node (node (lf 117659959222406) (lf 3391869) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953526455) (lf 900818886352863248) (lf 12953526455) (lf 12953526455)) (node (lf 16443400341) (lf 1135017065716875336) (lf 16443400341) (lf 16443400341)) (node (lf 132507192107241) (lf 936845488912203788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10847144912192639614982) (lf 1080971123422527516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 7379517370382741323804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 1130504671472320532) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 9076626827968315326484) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 9076734923155465437220) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 1080963973643788342) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 9297978763947629002798) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 1130538758749208632) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3473751) (lf 7674737355146901635140) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 117660831432790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13624729743) (lf 7896107283534492270646) (lf 13624729743) (lf 13624729743)) (node (lf 68726792429613) (lf 6789149491433807593480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1279072873654419468) (lf 107213926793232) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564851) (lf 918839882200645648) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 1135024762298269782) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 1062968268711362572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879637129) (lf 918828892922937388) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 918820094346887196) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 1130512368188047382) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 972867689532129302) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 138554573062336) (lf 8707800033984021921814) (lf 1138821)) (node (lf 1044936280432214152) (lf 963865988708352046) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15369609413) (lf 9297969755648862617644) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348688) (lf 1130538757407031332) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490004101) (lf 3309875) (lf 882806693846089784) (lf 13490004101)) (node (lf 11879702701) (lf 1135012670153392192) (lf 11879702701) (lf 11879702701)) (node (lf 15772262603) (lf 963865986225324078) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946329107) (lf 3178857) (lf 9076861042636729712710) (lf 1946329107)) (node (lf 101717107859607) (lf 900805692213133328) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750363153) (lf 7527172407557188288576) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 972886380290555912) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15033958556) (lf 123151745310736) (lf 15033958556) (lf 15033958556)) (node (lf 8389107757) (lf 1080987063388209168) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798452) (lf 1098975075632054286) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 882802294994272292) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 900818886352863267) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503909063) (lf 9298059827641410191404) (lf 15503909063) (lf 15503909063)) (node (lf 1892581) (lf 138001864065092) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3473729) (lf 1062963873080770640) (lf 42334217707533)) (node (lf 12148170899) (lf 109959619084323) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 8855301945472603127860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 1062977065811017832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 188423) (lf 3277173) (lf 8781713156148537688168) (lf 188423)) (node (lf 35737953558581) (lf 94566456066064) (lf 35737953558581) (lf 35737953558581)) (node (lf 12470512451469747699730) (lf 8855355999663247949896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 972859992279531532) (lf 16175194287) (lf 16175194287))) (node (node (lf 15369347237) (lf 900809546141335580) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 7379481341585722294300) (lf 8523358271) (lf 8523358271)) (node (lf 778315) (lf 1062934733606715404) (lf 778315) (lf 778315)) (node (lf 7986667575) (lf 6789140490831622602772) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 900827140072210486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101424440460528091144) (lf 1135001672554086444) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315726437) (lf 138005219508342) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3457353) (lf 7674728341350577111096) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 112163273293900) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 963869284760207412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 6789041405042750504968) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825393673) (lf 3506557) (lf 3825393673) (lf 3825393673)) (node (lf 499763) (lf 1080962874132037648) (lf 499763) (lf 499763)) (node (lf 16443449541) (lf 963882478899740748) (lf 16443449541) (lf 16443449541)) (node (lf 132507192074417) (lf 1107982274752593932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15503581351) (lf 89620667678748) (lf 15503581351) (lf 15503581351)) (node (lf 175926223028280) (lf 7379562406379015110684) (lf 175926223028280) (lf 175926223028280)) (node (lf 9224371956932425629850) (lf 138003206012948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716105818168) (lf 972891878654083092) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1098997067341004836) (lf 10134560903)) (node (lf 97318524477583) (lf 100064014393398) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 8265006131814288850990) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1130517868833275972) (lf 15906676901) (lf 15906676901))) (node (node (lf 1224988445433233416) (lf 3391835) (lf 8560226106682844512324) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 1135030259721961539) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040648847) (lf 900819989488533558) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 882802293115224072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684861589) (lf 107214463729680) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 105561572507664) (lf 1466539) (lf 1466539)) (node (lf 12618104422856248672278) (lf 1135039055949430896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896979) (lf 6789068429939049660430) (lf 7986896979) (lf 7986896979))) (node (node (lf 15637733513) (lf 963877534184423468) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1062934734277804054) (lf 14832738461) (lf 14832738461)) (node (lf 16980549869) (lf 7305658333195195957270) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 9076861016248450646038) (lf 1138823)) (node (lf 7181033515) (lf 1008901984982138926) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3506485) (lf 1044936280431722552) (lf 11476770955)) (node (lf 16174686383) (lf 918844286085726280) (lf 16174686383) (lf 16174686383)) (node (lf 15772246155) (lf 9298239972726016966702) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 1044949473161969744) (lf 16577847527) (lf 16577847527))) (node (node (lf 3556941829) (lf 3359083) (lf 1098997070293794896) (lf 3556941829)) (node (lf 135801968418967) (lf 1080949679992307728) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432137) (lf 9298059838636526469184) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574827) (lf 8707800026287440527368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 417827) (lf 131954482479120) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 131949851967504) (lf 12953559197) (lf 12953559197)) (node (lf 9076798002144061472918) (lf 1130531058946473992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 972886380693209102) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 1044931881579905060) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 963869287243235380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 138002669371472) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 127557845778536) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 963882481382768716) (lf 16308920467) (lf 16308920467)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1130538761970434152) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3691175955) (lf 3375481) (lf 9076897092324469669996) (lf 3691175955)) (node (lf 4362543159) (lf 918829986595848208) (lf 4362543159) (lf 4362543159)) (node (lf 16309215443) (lf 8855401035659521736776) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385))) (node (node (lf 125906229502117) (lf 918820090991370268) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 8855220867485170778140) (lf 516143) (lf 516143)) (node (lf 1810635) (lf 1130504671069667342) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 972868788909555732) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3440925) (lf 972886382169604132) (lf 1105927)) (node (lf 8707709974640019669132) (lf 963870381587218467) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8264952088618760306734) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852630117) (lf 1130517868027969592) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973575) (lf 3440973) (lf 972886383511781432) (lf 1140973575)) (node (lf 101716973625493) (lf 1080981565829988419) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415695) (lf 9298239976024551850036) (lf 14027415695) (lf 14027415695)) (node (lf 68726792478797) (lf 6124994647185017716744) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 153935386165268) (lf 3408255) (lf 153935386165268) (lf 153935386165268)) (node (lf 1007679) (lf 900819985864507408) (lf 1007679) (lf 1007679)) (node (lf 14832672917) (lf 9298239989218691383372) (lf 14832672917) (lf 14832672917)) (node (lf 16175177961) (lf 9002839847275296391180) (lf 16175177961) (lf 16175177961))) (node (node (lf 127005875364007) (lf 878297596391964716) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 7527172387765978988572) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 1130537656821645332) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 8707908119275567382548) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 828759099599945766) (lf 11208351879)) (node (lf 131403384971431) (lf 900827140743299136) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013001) (lf 8265042160611307880494) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250834952) (lf 3408225) (lf 1062968272469459012) (lf 1225023080250834952)) (node (lf 65425170161703) (lf 123158389571680) (lf 65425170161703) (lf 65425170161703)) (node (lf 1071971074081079438) (lf 9298077847537477845046) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 8117414155484147122316) (lf 105557613084688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 1080973869248479248) (lf 2056363) (lf 2056363)) (node (lf 119311441748119) (lf 1130484879457419272) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416491657) (lf 1135001675037114412) (lf 12416491657) (lf 12416491657)) (node (lf 55530505183301) (lf 6715398563727063498796) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523620447) (lf 96768030367780) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 118759068188694) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 90117) (lf 16980517089) (lf 972878684648570902) (lf 90117)) (node (lf 15637815433) (lf 878307492130979886) (lf 15637815433) (lf 15637815433)) (node (lf 11953940559313576148996) (lf 8855220876281263800364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321431) (lf 1130512369127571492) (lf 15101321431) (lf 15101321431))) (node (node (lf 7305658333200028598407) (lf 3391789) (lf 972878685722312742) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 963875879145439267) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560226109437932765320) (lf 8265060175009817395246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1130517868967493702) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3539297) (lf 972891882009526342) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 131954482593904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 963870384271835190) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 9002839845076273135624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1288081174635397134) (lf 112155286855696) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362575917) (lf 1080976068271767568) (lf 4362575917) (lf 4362575917)) (node (lf 119311441649815) (lf 138000521560072) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 8560027918612425900046) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 3326211) (lf 7674593222366639472676) (lf 1335435)) (node (lf 15772016811) (lf 1135014320159031342) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 7896071249239915102252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1843417) (lf 1130534359494672422) (lf 1843417) (lf 1843417))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 891820490170613828) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 963880284506996808) (lf 16174817457) (lf 16174817457)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1130538760359821392) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 3342703) (lf 9076861048134287851600) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 864785690750451728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16175079633) (lf 918839885556187200) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324271) (lf 1108004264716713992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1351717) (lf 8456265744) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 7379472334386467536924) (lf 12684992669) (lf 12684992669)) (node (lf 15101272265) (lf 1130538755527983112) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 8707908115977032499214) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 7231952429390097743908) (lf 9463472261)) (node (lf 97318390243469) (lf 1080971125033140276) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 9298122878036193493036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 129754184507500) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3162439) (lf 1071984266475061352) (lf 112710479093893)) (node (lf 64325255864357) (lf 1080976071694614604) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1130537662861443182) (lf 7449976939) (lf 7449976939))) (node (node (lf 117657878806662) (lf 3187075) (lf 117657878806662) (lf 117657878806662)) (node (lf 532537) (lf 95665967710224) (lf 532537) (lf 532537)) (node (lf 14564352149) (lf 1008916276150272072) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662171728) (lf 9076536751577721241612) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10846928735012479320070) (lf 1008892084880957468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 8855247889082935050268) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 96767426330644) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 7674674278363839266836) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 972891879727824932) (lf 1543626759)) (node (lf 34637770711055) (lf 1008913531129298998) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 7896026214343152943150) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3359063) (lf 1098997068683182136) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 117656200593443) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966988943) (lf 8855301946572114755638) (lf 14966988943) (lf 14966988943)) (node (lf 68727060930605) (lf 7674584199774221926408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269899) (lf 89620666875920) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 1135007169977434128) (lf 1548459) (lf 1548459)) (node (lf 1098997070428668052) (lf 1008923972731666518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16175145137) (lf 8560226075896518934540) (lf 16175145137) (lf 16175145137))) (node (node (lf 11208532105) (lf 864785697394393132) (lf 11208532105) (lf 11208532105)) (node (lf 1581241) (lf 900805695837372444) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 1130504671606538262) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 7231862349700968775702) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155659) (lf 16913400032) (lf 972886381230080022) (lf 155659)) (node (lf 1044931881714614408) (lf 918829992434565166) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899086345) (lf 3457327) (lf 1108004266729979942) (lf 4899086345)) (node (lf 8781505959783715651726) (lf 1008913531800387648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 1044943975603830854) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161436819) (lf 3260771) (lf 1062968272603676742) (lf 14161436819)) (node (lf 135802102669491) (lf 774704900767711248) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395921) (lf 9298239977124063477814) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 8560172030501967134728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15033958556) (lf 117653516083216) (lf 15033958556) (lf 15033958556)) (node (lf 4094074909) (lf 1080981565829988368) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 891797947497889800) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566517) (lf 828759097989333006) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 107214061682734) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 101166881923128) (lf 827427) (lf 827427))) (node (node (lf 42332338626565) (lf 3375425) (lf 118760544796742) (lf 42332338626565)) (node (lf 7717969971) (lf 1080973874818842696) (lf 7717969971) (lf 7717969971)) (node (lf 100344827885064449117683724) (lf 7379562419573154644020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161893) (lf 130856380489838) (lf 7584161893) (lf 7584161893))) (node (node (lf 810733704834072708) (lf 3482023) (lf 1108015265201700972) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1008900880973791248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 1080969472141819968) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 6789041407241773760524) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10773348927598900822020) (lf 819744752848519196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 9297933718055750565916) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 138000521592844) (lf 761931) (lf 761931)) (node (lf 8523800663) (lf 7674521155976508391444) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 103915460010125) (lf 107214464335924) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 1008900882987483180) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 134152231018612) (lf 1990819) (lf 1990819))) (node (node (lf 918820095354028164) (lf 3375433) (lf 1099009162774216814) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 1135019269370642508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 8265105214304626065460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 7674476113383164837896) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870385950048390) (lf 3416479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 918833285130780688) (lf 12953526453) (lf 12953526453)) (node (lf 14832836805) (lf 8265105227498765598796) (lf 14832836805) (lf 14832836805)) (node (lf 16175194349) (lf 118759068106764) (lf 16175194349) (lf 16175194349))) (node (node (lf 88859811120685952352403462) (lf 1134996726765027356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 7896026204447548293148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 882790749048438804) (lf 1728667) (lf 1728667)) (node (lf 7986913337) (lf 972885281584218132) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 1044953871812460580) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 1135007172595253302) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 819750798149206062) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 3490135) (lf 972886384317087812) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1080987066810892384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040681615) (lf 8265042165009354391606) (lf 16040681615) (lf 16040681615)) (node (lf 59930162339885) (lf 7305658325498614562824) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1279072875734867988) (lf 95668450738192) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564843) (lf 963875879145439248) (lf 1564843) (lf 1564843)) (node (lf 65426780905495) (lf 9298240000213807661152) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 1108004264985149452) (lf 1990771) (lf 1990771))) (node (node (lf 15637815463) (lf 918841537910636588) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 8855401011470265925660) (lf 614467) (lf 614467)) (node (lf 2072797) (lf 138003206029334) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 8560027923010472411158) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 16107962560) (lf 9076734915458884042774) (lf 1204357)) (node (lf 1400875) (lf 963865983540813870) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 810742499382820908) (lf 13758931077) (lf 13758931077)) (node (lf 193520556818512) (lf 96768164585510) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 109960357789828) (lf 3326259) (lf 891813893100847160) (lf 109960357789828)) (node (lf 106114751783085) (lf 1135014321366990912) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 8855446057362144362542) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 3556941843) (lf 3211625) (lf 1044953874765250640) (lf 3556941843)) (node (lf 135802102669463) (lf 918820090991050768) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843385361) (lf 7896107289032050409536) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 8560181037701221892104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 303139) (lf 123158389325840) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 1135030259721961488) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 118757658787848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549875) (lf 1107982274886811662) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 891809494249029668) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 918833290969448500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430036103) (lf 900814491930394668) (lf 14430036103) (lf 14430036103)) (node (lf 1925349) (lf 108863463579718) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932933) (lf 3506497) (lf 1071971072335528016) (lf 42333143932933)) (node (lf 16308936883) (lf 109962102554696) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 864790092957876276) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 1130533264412213352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 450583) (lf 3252619) (lf 9003074085033454960744) (lf 450583)) (node (lf 3825655861) (lf 810743593928343568) (lf 3825655861) (lf 3825655861)) (node (lf 1761491) (lf 9298077857433082495048) (lf 1761491) (lf 1761491)) (node (lf 16040943791) (lf 6125057699778824273932) (lf 16040943791) (lf 16040943791))) (node (node (lf 12148056197) (lf 900805692213452828) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 7527055294175667142684) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770111562) (lf 96767426281486) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69826975260727) (lf 7305649324896429572116) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 918834384642424867) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532530700077023240) (lf 7084360467899201519662) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707908) (lf 3539273) (lf 972885284000137272) (lf 918828892453707908)) (node (lf 99517816152213) (lf 1008923970718318659) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 8855446060660679245876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 972855593964519432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825377289) (lf 3539325) (lf 3825377289) (lf 3825377289)) (node (lf 499755) (lf 1135006070465789968) (lf 499755) (lf 499755)) (node (lf 14564237461) (lf 8855446073854818779212) (lf 14564237461) (lf 14564237461)) (node (lf 16175194321) (lf 7231952416195958210572) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282290311) (lf 85770363232284) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011896) (lf 7527136358968959959068) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 1044920335634071572) (lf 1810525) (lf 1810525)) (node (lf 206716105719864) (lf 8707800032884510294036) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 1108004266595762212) (lf 11208302727)) (node (lf 131403519221927) (lf 107214598553654) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 864786794422992942) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 118760410406980) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389073414974177288) (lf 3539291) (lf 8707800059272789360708) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 1135030264486920288) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040845455) (lf 7896125297933001785398) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639757) (lf 891809492369981448) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832345237) (lf 100066497314832) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 918844280247222288) (lf 1466523) (lf 1466523)) (node (lf 12618104419007622332438) (lf 129752774959212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986896947) (lf 6051207674188580175886) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416589989) (lf 1008900885470511148) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 1080949680932519964) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 1130537656955863062) (lf 16980353181) (lf 16980353181)) (node (lf 16980484317) (lf 972868789043773462) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 792724804888477732) (lf 1204359)) (node (lf 11745468587) (lf 1008901980485607470) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 8855256905078282829868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15101305049) (lf 1130512369261789222) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624254603) (lf 3359031) (lf 1062950678941237304) (lf 13624254603)) (node (lf 132504104607919) (lf 918844280247222339) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679437) (lf 1080959576537169966) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1130531063778312272) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 3162479) (lf 1108004269548552272) (lf 29139004465157)) (node (lf 105015642742935) (lf 85770362912784) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206733) (lf 900825487046672448) (lf 15101206733) (lf 15101206733)) (node (lf 62129856929839) (lf 1044953869933412360) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1351843) (lf 138549404860432) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 138546921832464) (lf 16980123837) (lf 16980123837)) (node (lf 9076798001593970114710) (lf 1062934733338279944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 972891878251429902) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 1062946280089419812) (lf 4630618117)) (node (lf 97318390292621) (lf 1008905283517022260) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 14496956571) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3195205) (lf 129756869034092) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 963882476215304259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 8855337974269622157364) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145189) (lf 1071986464089030764) (lf 16175145189) (lf 16175145189))) (node (node (lf 5838921751) (lf 3408249) (lf 5838921751) (lf 5838921751)) (node (lf 466999) (lf 963865983540641808) (lf 466999) (lf 466999)) (node (lf 14430134419) (lf 9298122893429356281928) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 7305649320498383061004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8412526040113556504708) (lf 918841536836894748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 9297942725255005323292) (lf 8523341871) (lf 8523341871)) (node (lf 2056413) (lf 1130531059349127182) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 828759098391986196) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 963870386754863158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 8855247898978539700270) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 138003206307896) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154255887) (lf 3457357) (lf 972891881070002232) (lf 3154255887)) (node (lf 134702591025317) (lf 1080981571400237142) (lf 134702591025317) (lf 134702591025317)) (node (lf 14966988999) (lf 1080962875072053300) (lf 14966988999) (lf 14966988999)) (node (lf 68726792478765) (lf 7305586267904576503816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 153935386165256) (lf 3441023) (lf 153935386165256) (lf 153935386165256)) (node (lf 417835) (lf 918834384642424848) (lf 417835) (lf 417835)) (node (lf 16443285653) (lf 1080976069211586636) (lf 16443285653) (lf 16443285653)) (node (lf 132507057856721) (lf 972885281047347212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005338427527) (lf 810742501865848876) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559217) (lf 7896107269240841109532) (lf 12953559217) (lf 12953559217)) (node (lf 8389369933) (lf 1130538756333289492) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 9076861015148939018260) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 936845490657034278) (lf 13355835527)) (node (lf 131403384971407) (lf 918839882200645667) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035209) (lf 8855337970971087274030) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1062957274601717828) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3440993) (lf 1098997069488488516) (lf 1204243)) (node (lf 65424633159703) (lf 1135039055815114819) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065159822) (lf 918834387998048310) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 157234323701774) (lf 109955994902544) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056347) (lf 1135017065582231568) (lf 2056347) (lf 2056347)) (node (lf 122610110881991) (lf 1130485978969063432) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 792723703900438542) (lf 16577880275) (lf 16577880275))) (node (node (lf 15637880997) (lf 1135014320024813612) (lf 15637880997) (lf 15637880997)) (node (lf 42336097181701) (lf 7379481350381815316524) (lf 42336097181701) (lf 42336097181701)) (node (lf 794719) (lf 138000521789476) (lf 794719) (lf 794719)) (node (lf 14093884496544902529086) (lf 1044931880640380950) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 16980517057) (lf 8560117995003019984918) (lf 155653)) (node (lf 15637880969) (lf 900815593925050414) (lf 15637880969) (lf 15637880969)) (node (lf 11953940561512599404548) (lf 9297942734051098345516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843423) (lf 118758262923300) (lf 1843423) (lf 1843423))) (node (node (lf 1122313) (lf 3457325) (lf 972886382303821862) (lf 1122313)) (node (lf 7010555477762724118670) (lf 963875884313002048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 8855355985369596788782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 118760544624710) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3162467) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 138549404876924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418185) (lf 8855446061760190873654) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 7305793433487435923464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15101075613) (lf 112163272884240) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 1135019264605519888) (lf 4362575901) (lf 4362575901)) (node (lf 135804250415255) (lf 1130504670667014152) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566579) (lf 9002749776382260445198) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1597579) (lf 3350935) (lf 972868789983297572) (lf 1597579)) (node (lf 8633859947400709554314) (lf 95665967710243) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 9298023798844391161900) (lf 14430052551) (lf 14430052551)) (node (lf 1843409) (lf 1130537658029604902) (lf 1843409) (lf 1843409))) (node (node (lf 1155085) (lf 3506491) (lf 936856486444400708) (lf 1155085)) (node (lf 1080969475564880044) (lf 1008916274136809539) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928551661581) (lf 8855256909476329340980) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 127557845606504) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537312389) (lf 3375473) (lf 1062977069904658536) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 900814488306286608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556937) (lf 8855401031261475225664) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332567834670) (lf 8707908112678497615880) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 55528357404677) (lf 13087260688) (lf 55528357404677) (lf 55528357404677)) (node (lf 16980091053) (lf 7527046286976412385308) (lf 16980091053) (lf 16980091053)) (node (lf 123159866687688) (lf 738675560435449868) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800691) (lf 9076861011850404134926) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 7305739405685070168100) (lf 10000343173)) (node (lf 130304007577765) (lf 1135006073083625524) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 963864886713696300) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 138004548419692) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3211591) (lf 1071986465498316908) (lf 112711552835717)) (node (lf 64325255864341) (lf 1080976068271767619) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 8855355988668131672116) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 1130538762775740532) (lf 7449960491) (lf 7449960491))) (node (node (lf 117659959222418) (lf 3219847) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115288719541) (lf 819754091852234768) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443400389) (lf 9298239987019668127816) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792662138960) (lf 6789149493632830849036) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10847144912193109418018) (lf 1008913529384468508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 105565935550638) (lf 810733703289798684) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826971) (lf 138000521658388) (lf 1826971) (lf 1826971)) (node (lf 135805122822326) (lf 972878684514353172) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 8560226089090658467876) (lf 2617368583)) (node (lf 61027123585063) (lf 1080963973643681827) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906183) (lf 8264961095818015064110) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1098979474550980664) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3408215) (lf 1108004267937939512) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 117658683949142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040730767) (lf 864791192469504054) (lf 16040730767) (lf 16040730767)) (node (lf 62129722466349) (lf 972867688592605192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286173) (lf 85766403489808) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 100064014286864) (lf 1548443) (lf 1548443)) (node (lf 1098999269451923604) (lf 9298239994716249522262) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132506789224625) (lf 8707800028486463782924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15637733541) (lf 864785690951942188) (lf 15637733541) (lf 15637733541)) (node (lf 1581233) (lf 7896125283639350624284) (lf 1581233) (lf 1581233)) (node (lf 16980386013) (lf 882790749182656534) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7305649325995941199894) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16913400000) (lf 972891878788300822) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 918841538044854318) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15369576645) (lf 8264952087519248678956) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401457348688) (lf 1130534359360454692) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205138888510980100) (lf 3506479) (lf 8707908129171172032550) (lf 9740205138888510980100)) (node (lf 8781505959783715618958) (lf 1080969474624847936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7181279307) (lf 8855401021365870575662) (lf 7181279307) (lf 7181279307)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 1098997069622706246) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 783712100156669968) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418129) (lf 1080963974583681078) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15033958556) (lf 117660831105040) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 1135024762163740688) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 936845489046421518) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9076545771971115532324) (lf 1089541)) (node (lf 59926403915789) (lf 864790095440904244) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 8265042159511796252716) (lf 118210990497927) (lf 118210990497927)) (node (lf 843843) (lf 138001058758712) (lf 843843) (lf 843843))) (node (node (lf 24740957921293) (lf 3408193) (lf 118761215885392) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 1135017065582231619) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 138005085618292) (lf 7047258185) (lf 7047258185))) (node (node (lf 1237015) (lf 3539313) (lf 1108016364713328750) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1080958476085461008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 1135012667670364224) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194343) (lf 792714907673067532) (lf 16175194343) (lf 16175194343))) (node (node (lf 12148121765) (lf 864780749122306076) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 774704906270769180) (lf 4362592303) (lf 4362592303)) (node (lf 1007709) (lf 1130504670935449612) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 972859992816402452) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 8707691955289546227748) (lf 11074117765)) (node (lf 130304812884133) (lf 864791194952532022) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 9298239971626505338924) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 138005085290612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891447050372) (lf 3408201) (lf 1108016362028974190) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 112161125810252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 8855401024664405458996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 972854494452875272) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675913) (lf 3441021) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 963869282075574288) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443482329) (lf 8855401037858544992332) (lf 16443482329) (lf 16443482329)) (node (lf 16175194345) (lf 1062946278478807052) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282355879) (lf 1134992876326379548) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702584) (lf 8855256896282189807644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 7986815033) (lf 9002893894868871446548) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 1062968270321975332) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1135014320695902262) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 7379562416274619760686) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1130512371275055172) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 3539287) (lf 8560181070686570725444) (lf 44531361898505)) (node (lf 1499191) (lf 1080987068958376032) (lf 1499191) (lf 1499191)) (node (lf 16040845511) (lf 8855337975369133785142) (lf 16040845511) (lf 16040845511)) (node (lf 68726792233005) (lf 972868788104249352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279072875734867980) (lf 107214061027344) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564827) (lf 1080969471201902608) (lf 1564827) (lf 1564827)) (node (lf 12618104422856248672326) (lf 1080987064327864416) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913395) (lf 9076861010750892507148) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416508041) (lf 963864889196724268) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 1810589) (lf 1044920335768289302) (lf 1810589) (lf 1810589)) (node (lf 14020088513050138345532) (lf 8781388851895389683734) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335429) (lf 138554573062336) (lf 1044953870872936470) (lf 1335429)) (node (lf 3154485291) (lf 963877534318641198) (lf 3154485291) (lf 3154485291)) (node (lf 15369543813) (lf 7527091331768779194412) (lf 15369543813) (lf 15369543813)) (node (lf 193520556802128) (lf 138000521805862) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1006739467) (lf 3375413) (lf 936849889374634040) (lf 1006739467)) (node (lf 132503030849709) (lf 105564056043584) (lf 132503030849709) (lf 132503030849709)) (node (lf 1925323) (lf 9298167915131978907694) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 118761215713360) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465171) (lf 3309929) (lf 1062968273274765392) (lf 29139004465171)) (node (lf 100617327796375) (lf 963856087935844368) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192721) (lf 8265042170506912530496) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 972891877848776712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 319523) (lf 131952334995472) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 123153758814224) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571222) (lf 138003205914632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 7674674275065304383502) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 936845490522816548) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 918841538447507508) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503777927) (lf 7896125292435443646508) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 138001998282822) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3522881) (lf 1098992670099800144) (lf 42334217805837)) (node (lf 12282388627) (lf 109959619084355) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 7527172400960118521908) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 712727) (lf 3277175) (lf 9076861061328427384936) (lf 712727)) (node (lf 3825655861) (lf 819750793317302288) (lf 3825655861) (lf 3825655861)) (node (lf 1990867) (lf 918844283602698312) (lf 1990867) (lf 1990867)) (node (lf 16040911023) (lf 792723703766220812) (lf 16040911023) (lf 16040911023))) (node (node (lf 15369412773) (lf 900827138327379996) (lf 15369412773) (lf 15369412773)) (node (lf 516151) (lf 7895990175650529263644) (lf 516151) (lf 516151)) (node (lf 1827037) (lf 96766553710606) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 7674584206371291693076) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 972885282657959972) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 918834390481076278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077006856) (lf 7379508373079091216430) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3375437) (lf 8560172056890246201400) (lf 1171471)) (node (lf 134702322573477) (lf 1008923977362178134) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027415751) (lf 9298167918430513791028) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683465875464) (lf 3359103) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516147) (lf 98964502642704) (lf 516147) (lf 516147)) (node (lf 16443449493) (lf 9298167931624653324364) (lf 16443449493) (lf 16443449493)) (node (lf 16175194289) (lf 7674674273965792755724) (lf 16175194289) (lf 16175194289))) (node (node (lf 15503646887) (lf 107212853723164) (lf 15503646887) (lf 15503646887)) (node (lf 12953575609) (lf 9298023790048298139676) (lf 12953575609) (lf 12953575609)) (node (lf 6510321741) (lf 1130531059751780372) (lf 6510321741) (lf 6510321741)) (node (lf 206715971502136) (lf 1044953870738718740) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 8707908128071660404772) (lf 13355786375)) (node (lf 131403519221903) (lf 900825489529700416) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 7527172397661583638574) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 138003206406212) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851340) (lf 3318163) (lf 9076734940747651481668) (lf 1225023080250851340)) (node (lf 65424633258023) (lf 123156242088032) (lf 65424633258023) (lf 65424633258023)) (node (lf 1071978771065159878) (lf 8265060179407863906358) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104127639725) (lf 936845488643768328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12684861581) (lf 107214597963792) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 963880277192015888) (lf 2056371) (lf 2056371)) (node (lf 12618104422856248573974) (lf 1130480481410842632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896691) (lf 792716007318929422) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879620745) (lf 1008913530458210348) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 1134992876461064220) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1107970730551590934) (lf 1826911) (lf 1826911)) (node (lf 16980484285) (lf 828759098526203926) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 6789149506826970382372) (lf 1335431)) (node (lf 11611234443) (lf 1008913530592428078) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 819749698637578284) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843421) (lf 138003206160422) (lf 1843421) (lf 1843421))) (node (node (lf 11476787339) (lf 3424567) (lf 1071957878195994680) (lf 11476787339)) (node (lf 12953460909) (lf 918844288233209928) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162635) (lf 1135002772065714222) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 1062963871671484496) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 3211631) (lf 8707908152260916215888) (lf 99516339626131)) (node (lf 135802505322663) (lf 783720896249823248) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948557) (lf 7896125303430559924288) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574823) (lf 1062968268442927112) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1368227) (lf 138546787147792) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 6420241642551826022428) (lf 12685058221) (lf 12685058221)) (node (lf 15101272279) (lf 1130533257969762312) (lf 15101272279) (lf 15101272279)) (node (lf 16980549813) (lf 8707800029585975410702) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 1071953479344177188) (lf 2483200005)) (node (lf 95119232770189) (lf 1008905279020490804) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 918828890439909420) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 16846094512) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3227973) (lf 130856380661870) (lf 112710479093899)) (node (lf 1482805) (lf 963882483530252364) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 9298059832039456702516) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241481) (lf 1099008061853302892) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145171) (lf 3424633) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 1008901980485435408) (lf 4362543157) (lf 4362543157)) (node (lf 16309182611) (lf 963880279876485192) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 972867688861040652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368103) (lf 963856087935901724) (lf 1368103) (lf 1368103)) (node (lf 1040447) (lf 783712105525526556) (lf 1040447) (lf 1040447)) (node (lf 1810587) (lf 1062934733740933134) (lf 1810587) (lf 1810587)) (node (lf 135805928259798) (lf 936845489449074708) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 8781541981979301953572) (lf 1543577607)) (node (lf 1433647) (lf 963870381587324982) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9297969756748374245422) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154239499) (lf 3490125) (lf 8560226100085774745656) (lf 3154239499)) (node (lf 103915996881045) (lf 1135024764781297750) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730823) (lf 1135006070600597556) (lf 16040730823) (lf 16040730823)) (node (lf 59930564993069) (lf 7674521149379438624776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 153935386148872) (lf 3473791) (lf 153935386148872) (lf 153935386148872)) (node (lf 11585104751533025017898) (lf 963870381587218448) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1098999269854691524) (lf 1135019264740130892) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175177937) (lf 7674737324360576057356) (lf 16175177937) (lf 16175177937))) (node (node (lf 8486322024707295297670) (lf 878300894926897196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 8265042150715703230492) (lf 1581245) (lf 1581245)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 6125057705276382412822) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 118759068319782) (lf 11208417415)) (node (lf 105015105872015) (lf 918839888039215168) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906121) (lf 9298059828740921819182) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3473761) (lf 1108004268743245892) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 1135039060579942512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978771065127054) (lf 8265105215404137693238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104396091597) (lf 7674674271766769500168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 157236471185422) (lf 109955995164688) (lf 157236471185422) (lf 157236471185422)) (node (lf 9224227824150015983770) (lf 109959619084304) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804653084887) (lf 1130493675550572552) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880243) (lf 6789140487533087719438) (lf 16577880243) (lf 16577880243))) (node (node (lf 15637717129) (lf 94568939765804) (lf 15637717129) (lf 15637717129)) (node (lf 11953940561512800755778) (lf 7527055302971760164908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8523604055) (lf 828752501791981604) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 1098975076168925206) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 90119) (lf 16980385985) (lf 9076626829067826954262) (lf 90119)) (node (lf 828759099600830600) (lf 900827139535339566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758963909) (lf 783720901618548780) (lf 13758963909) (lf 13758963909)) (node (lf 1827031) (lf 1130531060825522212) (lf 1827031) (lf 1827031))) (node (node (lf 1140924423) (lf 3506477) (lf 972891879862042662) (lf 1140924423)) (node (lf 8781505959783715651750) (lf 963875879145463872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 9298077843139431333934) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 118760544362566) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 3195235) (lf 8707800060372300988486) (lf 12013723795)) (node (lf 101717107957927) (lf 138546921832515) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535388905489) (lf 9298167919530025418806) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 7674728314962298044424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1573020) (lf 117653515821072) (lf 1573020) (lf 1573020)) (node (lf 8389140541) (lf 112158642372624) (lf 8389140541) (lf 8389140541)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852679221) (lf 9076536752677232869390) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8560036937906308562980) (lf 1335443)) (node (lf 1417261) (lf 95668451393582) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 864785694911365164) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877))) (node (node (lf 15944059559947) (lf 3522875) (lf 118760410579012) (lf 15944059559947)) (node (lf 1466419) (lf 1008916280780783688) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 9297978767246163886132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 138004280311912) (lf 1908841) (lf 1908841))) (node (node (lf 12147990677) (lf 3408241) (lf 1099005866923688040) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 918828887084204048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579145) (lf 9298122889031309770816) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995246) (lf 9076861008551869251592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10773348927599370608674) (lf 774708756574732316) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091037) (lf 8264916049926136627228) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 1130493675819008012) (lf 778333) (lf 778333)) (node (lf 7986896951) (lf 792716007721582612) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 7674674287159932289060) (lf 11074084997)) (node (lf 103915728511117) (lf 98966986276916) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 8855446056262632734764) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 130853696135278) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3293511) (lf 1099008063262589036) (lf 112711552966797)) (node (lf 64324987297813) (lf 1080976073842098252) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 9298077846437966217268) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 792710509358055432) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 864790088797028368) (lf 12416639157) (lf 12416639157)) (node (lf 14161584277) (lf 1080973870188331080) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792527921232) (lf 828759097855115276) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10847144907794593103878) (lf 1080949679992627228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 828747553519894548) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 8781478922788425629716) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 9002947946860493013028) (lf 4764852231)) (node (lf 61026049777679) (lf 1080963977066709046) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 8855256906177794457646) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1130537659237564472) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3424599) (lf 9076861034940148318264) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 117656200593475) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040681671) (lf 7527172402059630149686) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 792724803009429512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1279055281468375052) (lf 94568939094032) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 2056381) (lf 900825483422728208) (lf 2056381) (lf 2056381)) (node (lf 1098999269854576788) (lf 1080981566769725526) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16174948529) (lf 1044953870201847820) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416589991) (lf 900827139401121836) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 8855355975473992138780) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 1130511268676403222) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347548) (lf 7674584207470803320854) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1106053) (lf 16913268928) (lf 8560226081394077073430) (lf 1106053)) (node (lf 1044936280432230536) (lf 963865983540641827) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13490495621) (lf 8855247897879028072492) (lf 13490495621) (lf 13490495621)) (node (lf 193520556818524) (lf 1130537657895387172) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13490004103) (lf 3277107) (lf 9076861025044543668262) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 1080971125838446656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679563) (lf 9298122879135705120814) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1062958374113345606) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3342691) (lf 1108004268877463622) (lf 1220629)) (node (lf 135802505339063) (lf 819740897712504848) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192777) (lf 1135007170112225334) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 7674737322161552801800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1835200) (lf 123156241842192) (lf 1835200) (lf 1835200)) (node (lf 4094009373) (lf 117656200593424) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300533) (lf 118759068123150) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 872488965) (lf 3547567) (lf 828759099465728036) (lf 872488965)) (node (lf 11068316684945203691532) (lf 864790088998453300) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127007083520135) (lf 8855337969871575646252) (lf 127007083520135) (lf 127007083520135)) (node (lf 106994141370981130044981282) (lf 107763951951940) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3440961) (lf 1044949474571255888) (lf 42333143965709)) (node (lf 12282405043) (lf 1135017070347386952) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 7896071253637961613364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161865) (lf 138005219836022) (lf 7584161865) (lf 7584161865))) (node (node (lf 188435) (lf 3178869) (lf 1108019663248212084) (lf 188435)) (node (lf 1515577) (lf 1135001672419213328) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 792716007184711692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611185285) (lf 864776894858919964) (lf 11611185285) (lf 11611185285)) (node (lf 532543) (lf 6641611578635998052380) (lf 532543) (lf 532543)) (node (lf 778323) (lf 1130531059214909452) (lf 778323) (lf 778323)) (node (lf 7986798679) (lf 792723704303091732) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 9076626836764408348708) (lf 13221601413)) (node (lf 130303739076749) (lf 900819991971561526) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077023300) (lf 1080958477025542188) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1876069) (lf 135251742646390) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707914) (lf 3424585) (lf 7305793459875714990136) (lf 918828892453707914)) (node (lf 93091568007182266614972436) (lf 112158642372675) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854109071898132620) (lf 9298122882434240004148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 792711608869699592) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825393685) (lf 3473789) (lf 3825393685) (lf 3825393685)) (node (lf 516157) (lf 1008905279020367888) (lf 516157) (lf 516157)) (node (lf 14832836757) (lf 9298122895628379537484) (lf 14832836757) (lf 14832836757)) (node (lf 132507192074449) (lf 1098975075497836556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745419399) (lf 1135014318951071772) (lf 11745419399) (lf 11745419399)) (node (lf 175926223028284) (lf 819740902544556060) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 1130512368053829652) (lf 1663131) (lf 1663131)) (node (lf 7852597305) (lf 972886381095862292) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 1071975469576732708) (lf 9597689991)) (node (lf 131403519221931) (lf 100066497904694) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 7896071250339426730030) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 936856485035114564) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3359067) (lf 972891881875308612) (lf 44531361882121)) (node (lf 31339772698647) (lf 1135030262339436640) (lf 31339772698647) (lf 31339772698647)) (node (lf 14966907023) (lf 9298059833138968330294) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873101) (lf 828759097586679816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10537312397) (lf 98966985670672) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 1135012667535654928) (lf 2056383) (lf 2056383)) (node (lf 12617996332616565440534) (lf 1135030259856408672) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852679219) (lf 792714907807285262) (lf 7852679219) (lf 7852679219))) (node (node (lf 15637880999) (lf 963864884029186092) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 963856090620674076) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 9076536757075279380502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1108004265656238102) (lf 1597573)) (node (lf 7181017131) (lf 1008901980485435427) (lf 7181017131) (lf 7181017131)) (node (lf 8412634141899923931268) (lf 7896026213243641315372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 1130504672680280102) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3391797) (lf 118759605272632) (lf 9597722763)) (node (lf 12953460911) (lf 105561572532288) (lf 12953460911) (lf 12953460911)) (node (lf 1663115) (lf 1008901982499110958) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 138003206504528) (lf 15638257831) (lf 15638257831))) (node (node (lf 3557007381) (lf 3342697) (lf 1071975472529522768) (lf 3557007381)) (node (lf 135801968418983) (lf 1008892084880637968) (lf 135801968418983) (lf 135801968418983)) (node (lf 12396644407632368042000) (lf 8855337980866691924032) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 352291) (lf 131948912074768) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 1135039055815114768) (lf 12953559213) (lf 12953559213)) (node (lf 9076770979996205891734) (lf 1044920334828765192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662517) (lf 972878684111699982) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 118759068303396) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 963869282075574307) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 114361021718608) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 1107999869354557520) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 109964250038344) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 1130537662458789992) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838921751) (lf 3309943) (lf 9076870070726705397868) (lf 5838921751)) (node (lf 4362543159) (lf 900815587817930768) (lf 4362543159) (lf 4362543159)) (node (lf 1728659) (lf 8265105225299742343240) (lf 1728659) (lf 1728659)) (node (lf 1080995317913796782) (lf 6789140486433576091660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99517413499013) (lf 918823944650850332) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 8264925057125391384604) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 138000521609230) (lf 1810643) (lf 1810643)) (node (lf 113039213249465437307715638) (lf 972867689397911572) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7674737337554715590692) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 918841538581725238) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 7896017207143898185774) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 936849887965347896) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973579) (lf 3391821) (lf 8707746009480191049784) (lf 1140973579)) (node (lf 134702322573461) (lf 1080981569252753494) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730827) (lf 1008905281033994292) (lf 16040730827) (lf 16040730827)) (node (lf 62129722712141) (lf 972858892499451912) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 153933104447496) (lf 3383707) (lf 153933104447496) (lf 153933104447496)) (node (lf 516139) (lf 864791188308672528) (lf 516139) (lf 516139)) (node (lf 16443482309) (lf 1008918475173527628) (lf 16443482309) (lf 16443482309)) (node (lf 132507191877809) (lf 8707691942095406694412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575601) (lf 864776898818342940) (lf 12953575601) (lf 12953575601)) (node (lf 8389402717) (lf 1062934734143586324) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 1108004265522020372) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 96218744414351) (lf 900825483422752832) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 7896107279136445759534) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851336) (lf 3375457) (lf 1044953873959944260) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 123153758814275) (lf 65424633258007) (lf 65424633258007)) (node (lf 999913480043151502) (lf 8855355989767643299894) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130307900154029) (lf 118759068073992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14832345229) (lf 105564055535632) (lf 14832345229) (lf 14832345229)) (node (lf 1400987) (lf 1008916274136809488) (lf 1400987) (lf 1400987)) (node (lf 119311441748167) (lf 1130481580922486792) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 972859992413749262) (lf 16443662547) (lf 16443662547))) (node (node (lf 15637815461) (lf 1080971124496269356) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 1130538756467507222) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 936845489583292438) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 7231871364596804927524) (lf 1597575)) (node (lf 15772000427) (lf 1080959575597105187) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 7379562415175108132908) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101272273) (lf 1130531060959739942) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624270987) (lf 3359035) (lf 1098979475960266808) (lf 13624270987)) (node (lf 16174686381) (lf 963880277192015907) (lf 16174686381) (lf 16174686381)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 1130533262801600592) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312403) (lf 3244399) (lf 8781713142954398154832) (lf 10537312403)) (node (lf 135802505322647) (lf 810742494416699408) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101206729) (lf 8855355995265201438784) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 1071975467697684488) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1400995) (lf 138551552344080) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 6715389547731715719196) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1130534357481406472) (lf 14564384969) (lf 14564384969)) (node (lf 16443547829) (lf 1044953870336065550) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 1098975077108449316) (lf 4630683653)) (node (lf 130303739125925) (lf 1008913530995081268) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 127555161251944) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3293509) (lf 135254427172982) (lf 112711552835723)) (node (lf 29140480991253) (lf 1008918473160097859) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 900818889976905780) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 1108015261108060268) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 1080959575597105168) (lf 4362543157) (lf 4362543157)) (node (lf 14564352197) (lf 8855446071655795523656) (lf 14564352197) (lf 14564352197)) (node (lf 62129856913489) (lf 8560027917512914272268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30239724199943) (lf 963859940924637212) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 7084360458003596869660) (lf 12953575607) (lf 12953575607)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (node (lf 135805928259766) (lf 118759068172308) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 25841409253391) (lf 963877534855512118) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013063) (lf 810743598894448686) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239495) (lf 3244369) (lf 8707800052675719594040) (lf 3154239495)) (node (lf 134702322458773) (lf 1135024762163740739) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027382927) (lf 7379562420672666271798) (lf 14027382927) (lf 14027382927)) (node (lf 62129722662989) (lf 972859992011096072) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1286299) (lf 3506559) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 1008906378532012048) (lf 1564861) (lf 1564861)) (node (lf 990910679371776148) (lf 8855446079352376918102) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16175177905) (lf 972886380558991372) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879637157) (lf 819749701120606252) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 8855337961075482624028) (lf 12953526449) (lf 12953526449)) (node (lf 8389369885) (lf 96767426347030) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 792723704437309462) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 1098975077242667046) (lf 13355901063)) (node (lf 131404458746023) (lf 918839882200670272) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769540) (lf 900815591442022446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079))) (node (node (lf 5570207763) (lf 3490145) (lf 9003074065242245660740) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 131952335110256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978770662473870) (lf 8855401025763917086774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091565) (lf 972878683709046792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 157236471513110) (lf 109964249595920) (lf 157236471513110) (lf 157236471513110)) (node (lf 1548349) (lf 963882476215304208) (lf 1548349) (lf 1548349)) (node (lf 122610110881943) (lf 1130494775062216712) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 7305649321597894688782) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416589961) (lf 107213927465004) (lf 12416589961) (lf 12416589961)) (node (lf 11953832472922519257092) (lf 7895990184446622285868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778327) (lf 1130504672546062372) (lf 778327) (lf 778327)) (node (lf 14093884496544365527102) (lf 1107982275423682582) (lf 14093884496544365527102) (lf 14093884496544365527102)))))))
set_option maxRecDepth 524288 in
private def p39634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd4339864ca573012c0b7925ea56f0bec95052b587be061a959c68b0ad61082958c8f5106d0cae34f8075086d0ca6194836906554abe0219268a443064c91052a1832a4a82956c7f10e16123c2a684cca557051c0098092a55321e4420c93310814a9e2c18436a54b004c0078140a547003c0a152a18d0601a40e442eb836604a4173c2eb06c20b9a94fc7db0bf20ef43fe929da29605fa94dc607084a164294cc46d0cd21b020a4c38707020e0c60841458292006c0a25213875e17ec9095297891e13da38ac10302551c4638a86330e214a5629285e309a54a4e3ec85db0162485c37682352523253c442c92b11094a3e27e84f5251b027c07348c39186494a945c67703754a262a385d0a50f025c06452858eea1e82941c7750ce61e82185c30f06160df2940c0b11ec949fe1e18322a4fb192c0155271a4e2444a93dc103028549e631886330e6d49de88b91130e7644528aec26d0fb6457248bc8a9122d49d6337919ca4e7250c461841e8353064c01c822d035149c688c87cf21b549be3ba8928a4db049c172526b812e039a934c09701991f163ef880e8f831f0431e87c4a4cf42c4859873b215d49960ce81dd8d420772258c3c10961229e4b0835d116e229a44ec93f1139498e29e85ed023e1582930c7bf0f7a0c842c9525f812e032a92ec16302be032a92dc5350f01482690490b8a4b3067c10e802aa47f018491f525785e2072292ac01d0c99494e347841f87d2107a897d12f0f9e4392928c3e900da1082498c9211261493e157837ca49b1f2c870524b833a1a74326524990ea20ca923c60509ed491603780d290db02344369243928a20d2920c875122148fe1f4841f011a230c4a18832a47b1f24728523b8f923a8a91cc44d0882363291bc21b050948d673382c11bb11dee32687e10ef617424a4c33b0686337a49ec3ad0795209e4a4882711f2183a414c829127948ce1c387e8a463175c3f3440187ce100220dc3e9083548be4a188c2a45b16f42e784cca457064c0d447e98fb21fa2914c07101251f9e3ec87e6a44f1f641c687e88eef1f843bb522587ce19542238400a44715142e847778eee1742910c2c10cae00f40d540d38436027407340cf819e0044069521f8a1603d2909d2130c1d48762f484070999486e1da813302fd47ce1d691f2a4331e643c9864c8ff31f6c3d587f8a42f0e4437687eca42b1844909c3cf0b5723fc48088b28963086c149828a895712ac2d584b0924f176c3708926a42317fc09a817d103b15c4005c8e710c500160058005094202da40dc00d103a206a25ac09b096a03322c5c58b0ba1483e30887ff241b452447b520b91f6214649f8850a3f718842c191faa413425c3e690bea40f195c0d451d587e24752902c581086d480e2a285570ba1480619091d8a3ff027413b80e6a3fb063c2f38186a3f7117c2d251f98a9617428fbc2b706f947d61578324a3e347c407351f3870e0f3a8f8c0210285469e0af91a6a3df040c0a34f979f3e1f347cb51ed87ca18940c751eb87b60df28f4c3ef0336015401551e78a6617428f2c109028d478e2f485d09237250c48d51e189aa136c2c485d0a3bf19dc02a8416917f23d445f51dd8282008407351db928a21b28ecc7750f85475e15e834ca3ab160c22f843690e704141be4825904a21ca051c1630145474e8d08402a3a302bc0588ba8a34f17441b3817890bf469c42f51cf8d361a8c14351cd8bc6123c28d84cca39706bc01551c789be471a8dcd1b910bd472638b828a9063217c41888f70c21471e26e828aa38b0f8c7fa51c3833a07728e0c78b0f42427a8dfc107028146f60818140a377086c148828aa373255c47b51b7824a047c01551b58bd2157a8d9d1a90c2146c60ce86a303b946be2f18525099920fe499883ea35b251445d48e392ae238a8d5c85711f1220e4a58882a353455447c51a792ae251a475c90111d5239e41488e6a34b22fc47a8870a3470e5c8c551a191762514489519f8f160e343f5519d8d921c32492c9250e85466e10d8286a3331a4c36051978cce1e8431e86c0a32b18c43df519390b625424aac0a50daa462a494c6990f7d24964aa8957124920ae4158928a2e30e3c8b85191a292251a8c2c38b2309463e1968371051d46360cf81a106f9462e10d8256a313124c2e851878fbe0e9438487f6a2c31f648b051858fb2177c3c587eaa2c70eac8b151839056211c07a5181915a215e4a58856a2ff45941e54849916603d4416c82d109145f60d6839d04a145ee1c38383186145e645688979296225a8bbc3f307ea1742168c2d122d545d608787830ac145ce3718234a2e3177c37187eca2df0abc8b5516d870e0e145f0516b84360e741be51698bbe05aa8b3c7d9067e1e2c1e587e922cb4554456516385520c028b0c5df0fd5457e4358875928621d2482d14307a122d64b083cb105f20bc45a481990322414317515d8ffe2574445c92b1115456e1e0880c9113255c4445159820600aa8abc5330ac1249e3a187ed124e45564a58948a2a70ebc1e791518302453e455914d92ae217a8a5c95f10cf2404433514992ae25528a3c0a504ad45161ce8252a28725544ab88aa90b720b442d43d390ae252c42243d187a60d3c1e851418bb20e140b546158922132a309c6150b4e184a89fc33707560f4289ec6d306ee174289dc49509e9) (ReplayFast.packedGroup 6 0x24d246fc93311bd20f64a2883c902f250c40b46c792321b1a317c90f0c5d23be486862e91c3242c31748a5921218ba2d9c8f30b65228e47785b2914323c42d9453191c214c21aec8a506b9224e451835c912322841ae42ad91220ab2447c8930559207e44782ac801b207c0064817902e0032410c8210019208e411800ca55b019c98c528b80da4bca195c3f10655496e0cd928aa4a71f8492d41a98cba06a28ffc06d24a5475603f91d4a3bf01e48ff410d82c204323c0c7e10f0108960cf822482f3057c0bc41bb833606ea369c7e30da510de1f884368577068415d47f78fbe1fda8b0c39322c1105e1f78416920f1a7c48351b1810246c28c3c3ef23bd415e2f79186a04712fc20b45b786e20dac19245678ace415c2db806d25da408a831c5330b213b8e00981428acf3b8c2b3906308ce4d0212dc66d2559095612a836304b54a9e2dc84faa0d31cc43b45067812a0382829c03f0805411e0b7812b206b00840644fb588ce0fc42c0832a8b6f16dc82b85671f6a10e421e906320a6154483387c9254d3ed67da90349fcf1b243854fb58ace16dc82b868106764cb42db906920c5159e7f385671f6a053c81a4567a0c6159c81ad0351dc607fc82352eda06a07a477151d98cde4bb28b7c3c322dd21fe454887ea0d31f3483486a10b0a0c848ec4307860e0df29a9c3e3031d4d4624784cea69f01249a6c06f01254d2e34c87bca483490435853498d9244ea2ccc6810b314d1e96086b0a57f4afc35853458b8e166a9a1c48f09e94d062c192d288070f9c32a8402a67f46041e44ee39dc6418a944c3e5032115662ac9288a67b065413381c6a65f139c2e852f587ce195497a41c9832a0722963c1950d064cba771cee3258e40d296ec1952632099c96e4ee3a08e3b8c0a985671f694cee074808c83bb01f40ce832103b947662db87cf23b14cde340841e8c5318a4358532982de04aa96bc0e30055159e2db87cf0acd4b5634092c0a59f1b2c2e852a7a5aa41a28e9c3e7006a474a48bc839122e1ac22dbd2d70b6d419603f92a68a87150c2e8491d89de1742483c3f100fe163c21b48c38e4e18bc48e8945120d20de2f485608b6f418c83288c3106e01d495385b689fb014c20b855909f920de8238ee311864b3c8239065118620dc83387cb20d248148314837918620dc21c90650d2a4ca433386c10ec6081a907c5f9241d4ca683281f11dc6419446180812652411a461c8c320694bfe0b292e3878e061a461c8c31dc6080c83248c3a5ae415c461906289fb123c2e844f989f2170427e52d7a06a0804832491f9266247a966c4390125248e393887f1152248a2dbd047106e10e42db8fe6918720dc21f90531186411a44fc957113e0d72461c15325ad134e2f484d2906f419441b88c325c601d4771807f25994bbe34a92fe9187419441b92e311854ba63ba87bc91874cdc82b8ee320c6411c02c92cd00fa408c97483e902a63ed4461894311724bba989c6650d921d2438752efa6264bba99cc2ef25e520de41b8ee320ca4cde10190348b6f16dc0495335808a024a999d2a901c116de022814f1f69159e2aa90668ac7158c2db8566a6630e5c12853098b8e17042c848bb917625140369308a5cb010c0494837a0ca4b9441b462b8c56189c997c2ef03914c8e2e38590a5db0fbc0279322a5cb418c97692e4a65b408c2cc92f2a5db4bb40a98fb52627154c2aa931320a54cae24784faa4af065492b532982a24ca298fc16f01954bb69769057206a4c7c994d3291fcd4c7e0a8931ea6534a9c831532782de061a953c69507e2119495353078c7e190401552ed81124bb49839022a5670fa417d92b325e64b2e96588c6a60f40d403088c3128622e483183e9260e4c7a992c3f10cca013c22d93238992105a990c4c70972174298fc201208d4bfe33492fea63b181c2e8530782a64c1a98dc3e7080548161f8869308ca4812966d2cd208d4c66343841ea62f05bc02580caa62b07343e045998b3221fa989c65f20cd4c463f8880ca61f0c5c18e837ca61b189c91f530b928a241c31749378d160fa4959856b118e1edc47a8936a6132314929423b809605bc04c823b01914c1e9778fb4a60b188c981c3e5031d4c060ca805f24af1a3492b52ff88b61b0297ec66525b54bee1768146a5b71d643604837a0ca20dc96d52f987ce4bd297bc58d0ba14bd601a8402906f20dc83152eb84460df2921d243117520de34a83f108ca10dc2c185811fce41a402e92eb106e23d443e92f52046065434682fb03914bd634a83f108ca10dc2c18fe702a207bc82352dba0ae418c96d9064a5e7065434781c8a5e31a2c91f52ef8aa6100c82952dba5b6408c976c1eb20694b6e03092e925b60232974c03500624ba2975c08d029a00d4974cfb50aa6414a973c031247d4b9682392e3840240d2970c3e9032a1a3c0e4842105da15a43e152df8d1e06541f489290f82190c2b487370842097496ec8c72596071a96dc8391152232492952d98a66166a96bc5531f69091e123823b06f94b562c292d38c4616928ecd1d920cd4b468d688c4a59f01fc966c1511fcd4b2e47a887ca59349cc45c52c787be188c0c752c58d3224a4961c6430e6d15fe12484c9019915e62bf85790ba14b0620f92bfa45e24422ccc8a91192107a20ec3e90839165e2cb85bf0b314af62998594a577)) (q (ReplayFast.packedGroup 6 0x406c5ba84392066243496f8f3d20813dce1f181909e772dd40028f391fbe3cec80d4f4392224bb279dc439011e3cec17691ef206640dc7d791ff08e6231481891ad20a53cee21c92df20653ce6233903680771cfc81e90411e7e40fa002cb75087207fc002803b204e412c9b9905b08ce41aa01dc00503fe2dd421c803b1ef23df417792df0aff15fc7bf403b800a2dd42b3803b1e721a0479d90209e7307fc80e8f39203e195403184390f9a1f3c812902d2056119c3ba9021269640a47a0c41f0e7e4afa79dc46720493ce62399024807707fc21c8f3900763cec822890d25be413c79ec2ed0f813cee233904880771a0c0318439258e0bbc43e8875118e24448ff803b08ce414497687cd0e7e41843e7937f20b900ee01d90549e7307fc21c845d08e6412403192c710fa231c8ff9058800b2dd421c80051ee63de42bf8fb71efd3cce45d92b28c5348bc8ff457f88ce3e02002c1ff16ea10e42b380051fd63f747f080650d0615fc7f291ff25be18a491782ed1fde244479990471fc53cce2398fe88aff119c7f4400583fe2dd4047809108720014799857f08fe4bec2b38f392042407480f80670d02107c917891125da1cfc3e687cf205240b479f902a9e73159c8f88f39208a410c8ff865525be231491782ed235a24440a392ed0042040c3a08fb1209a00fc1248f3a9e73019479e814705da072443e8f39118e47fc3e7855520bd3cf603281031e723cf40e44f3b8802126c0664f3990ee21f48d688c723fe41448298fb28aff3ccc0028b7508724bec239902508e6023c04884390ace47c482c91ff25be48bc1768911028e00842bf906d0ca21d043584f3383fe2dd421c846708ba41242b3906b204a019482a833b00771f34839868303921f3c43a907112221dd4976934b0e7e41ba002c1ff16ea023c21c8567000a4bec9c193571e6600ec81092c9203d00ee0ca8fb700760f9c8284f339e763ccc79c80670d0247fc4a192df245e3d043e682ed12223d0c823d2ed0e72411a01dc09500ca47c47db90510076467a9abc43908e64d5a9c1d0451f6e40729abd0591f6e409297dd05b204e3ede96f8f3d85da0512002cb75011e159c233845d20aa49ec1f390251f6e3cf4835819500ca00dc0758095256622e445e8817107e0444002519fa56622e443a8817039203ec97d4f37891e48725bacb7526ae2dd40f885671dc6467c5ba8f3700c601cc8b881ed03d24e0c8195385824204329c1d039205e40dc34092e5083e3cd446291ad25664e0681885510f9e40fa959c03b25654dfe82f8f3f8eea4d2a79bc1e91fbd2dd679b820316ea3cfc7bd535583924b2c2104fed826e108279fcb751f063b8c8cf8f731ef23cfc7bf81ff26e63df279fc32b1f0e1f340ff8f7c96eb2dd479bd2d3206d2dd65ba919f1dc63cfc0ff919f0ace3fb479b8043012600649aa8feca6b3061c14e80c8a6ab04d406d935918ed3cde07593551e764dcc79b5359852e0a440c7917301993cfe0ff8fe51fba3f8419d92de96eb01d421b867b25c2467c77185670c524d6403a92e1086e19ec314832b06524b945ba80eb1e7e3d0c3e68f3696eb2dd409b8b58a6b307fc03a809300864d647f6c13516e918a67f58fdd1fda0194133873f038e21e443a891f122218a4393400d801a03829bec04926f719a420b519fa5a6467a8f8c6830d1e416a8cfc567233e47c49bcc203206d467e8cf937780924dd603a8092a6e70bbc96f537189f6123c9b7c09b01954db63a686c0a6d71a4c9745369856a0432006c84100194d9e2af85c709994d9624784cca5931a04033803b25924aca8cfd19f00ea458c82a844720d54d8e20b86730ac14d863379350a6bf01d48b1535d8926028a8c7c3c3231d3fbe17782f11fdd4d6e2508400a6b303ac79a535783d23dea9aac0eb1e6a07a47994ee380e23b8c9145341a3424bb299cd2ed0caa00fc489932da35a4c6a98cd14d02fd4bce24b84faa5db195435852e18d3610da96fd1ff25bb4b2c94552bb8cca1b02959c4a1244947768ee91fea55719bc20b52938f021932930c5bf0b8e13da926c3c30649485e133920781c24aa40e351f1a0b2110483551dd919221fc0e3519fa0b210ec82a513d8b6a44f28b9c605252d45c63518436a2c71a5421b513d8b7213da823c69925bd408e03692e089fb0fbc27e49578d4249824a5c0772555249e3ec8926928b012c82349438d0e4b7249bc06b126d24fe1c89292926b01dc8ee493380ee47c2495c7e3227924861c8917292330fbc811462b80d218aa487c3ef2575243603692b2921701b499c49098f924932480c193240d23fe3ec92168ff317f43fc47ef8fb21fba0d3c193034d06ae0c981aa87fb0f9c1fe43ff87ce0ffa202c3e7080923d61989162839706540e541c3832a070a210c3e90841071e0ca81c6838b06540e247fb8fb61fea400c7db10011ff63ed87fc91e71f648b848b78fb2467a3f5c7d90fd5108e1f484228fdb1f643f647ff8fb61ffa434c8b710d1217645b885c909722dc42548dd920223fa454c90111b9214e4808852911f22a444748239152208a41cc8a91071208647a8820918f23d446348db9256236a468c92b11a1211e4958846919f24fc46748a192962282448c94b1121235e4a588d68d8f255c36348a392ae228a44dc957113514c64908530903f248440f48f19242) (q (ReplayFast.packedGroup 6 0x49ac13890c88a97000c0338f27011a432427e913505ba41dc32b80030a96444489b867d00ce3c9c9cd91230e7e03b43588fa51226244403d91db10ea24040d58227057a25147ed815321ce4ab4935539b8a9644449cc901923f644aa830c04b02de1c5415e906126354e660338f27029a05447ed912b21ce05bc31083df03210b760338f2705ba3f6c0a9938da1ce07cc86442dda1923b0475f824302de08ec4a282dd05a60df41eb818681c3099c7f440038a96444427e9135226e019c7938ec11d7e00040168003006600d4018907722023f6c33b939322464e349cb8fa52192077c847826701c24aa47f4539789d213bc2ac538d80ce3c9c076938d1f494e5611e837ca727115c48c538f87c20a94956c1e704ba3fa4847454b80ce3c9c030913709fa44d42a58fa512864ab484788c523b64e3c86481df20ee4e4632b81ab0682079c873538f883213e40338f27006600d483b91010cee2464235912aa71b05bc94382432191152e7608ebf271a44049c791230a9644aa9c7c0671e4e018489b84fd226a3d0432b9077219207cc9a790e68a97152c29f84d909c617427a0c67d1e814e3627e91350caa019c7938061226e19f496086b10e7e4e1e86491eda3da448a9bfd0770cc64c6a27ec4fd21914d5e33184012456126c1139268a4e749cc43553418cd211b448c52fb873205e248cc04f1231485e33492be923b13a448e51ef82de4a1a82ec2c327191d9633386c089fb44dc0338f2726ae41747b6820103d6439c847868909fa1d947d2809501d2485a3b2c0671e4e1d9488884df22461124880912b0aa641948f7476580ce3c9c21f934089fb44dc0f5908f0d12080487381f720ee019c793905d1eda00bc9ab84fd22461d942ab8fa509be444493988b902a644ac7ed84770c42154c29691010936163633184008aaf1a2401780e925f513f689b81eb211e1a2410090e703ee41dc0338f2720ba3db401793571d823afc0779387263e4dfc04681511f4a444441a901900f646b48ed9163271216342c484e92202174433484fd1fb60b040d586610aae44e29c6c66103554e2e21f841ea70f10e40338f2720ba3db40179357226e03bc0468835235a4e249c39100a713198c9ad538788b644449c1c68726ff00bc077923ea6f31244369536d855e0c9a9acd2c922214d5e0338f2700be07ac847505da26e019c793820103d6439c847805f02a2054c9a7901922563f6c7d290650096444482e8942a69f025c0338f2702a63f6c025816f26b14d060a9910120de44aa98fc68900be03b497dc267011a49240e35201a4024062968d1ad07fd4b2626f8fa4a58f025413380e0a57f116c20b505d80ce3c9c21c8443087e4172900c14d1fb520ee40b883b017147be8f79018a3e318842d251ef829e3f6a8cfc49b083e4b442005073807e0b040d550718ca644042a89138a0df154c7ed506d8a664c72835c5e926a1418646088250355019e03390c8a0bf05bc0c4505da24644043348918a0b70e8c129505980de4b92828c69126d9413e0238092a08f198c91591a52635019e0339046a09706ac83b4629844e090c480907680cf07fc87386291f4a01940338fdb040607d489a90770d064884435887506760722824c6072655019e033911100ea44ac233933480cf44ac0f4908f00ce4cd40ff80710406439c1949135209210f42a99100a0930f944a44067a25611cc880847d226a18a47d280670d0210e420f88c5119221fc8ed865503fe07d4873928b20ee0cd402081aaa04f181c2c84f33a3b606aa314c203226a412c8808629088e10f48244629a09644040fa9077040644d40ff90e703d2423c7999027008a448c7ed922110d618a4828504ba0964d3a824d0512245411e0f4908e9e6701bc049820303d244d484790471eda44ac23c846722463ccc888504780864124891904703d207d484790770d0641648808447209d416603792cd0cae1a0c03786b1122218a4888845d0125415613880e6a0a710242f88f7ea09301bc02190490125414626f9110a09f010432b86b1122646b48ed84012456126c11392aea09b12fc2965047808601bc04990472202412e239912aa08f432439f913703d2423c27891110882411c891904988f244aa823c6550e7e44dc86481ff03ea439c83b84f10082444496f8629066a21ac0d55027808e011402190771fb63db495988c1104a432491081ff21cd4076020931a9fd31a0c0e34f85a6ca123c2da84f49efb0a045bac69d238515fe9a092b28a8714f43be810c8077153c2a1400596ea00ec2bf803b000a10647be4f838d4248027bec1f103da3e0c7be8f8509f100ee00281f1000a07b4813856716ea10e47f4901d08e600ea822c24120871b347ee502d8c1e228447c403b80ce00ea815c73f207940a615782e0a04f2dd480e8467000a07a481950258ab60b8a810c2230c99407e2df85c709f540767f490369fdf0f1c0c74feb891e125c98f4fe983d200127a1c7cd208100ee81c9031205e1a043e687cf083e00ec9178f429fcb17142e784f69fc718ec3854fe18da23f7604c82249f6f0f8c7d9c609031d3e1e0c391fd02f13e163e687cf1f0e3cfc7c24fb1893e48927c0c5e91eff123c2654f798c12062279ec16503213ce603492c6800b2dd4002847d26f100160028f3920713cee2f0855e9e732dd40028f3b1e72) (ReplayFast.packedGroup 6 0x14cc2c952ad8862193294cc78305c9487e03c802aa4031c8449251ed91ba182a492c9250ffd4566445826aa2730ef43fe9137a296060289ac6d504ad44ae08b816aa24718ec3605111a2aa22da880c2e921ff0dc412950e78e2e319c06a84b0a1931f44847c82912b541de1e0828a8a8315042e8504d8f6a1ff2825c137060140761db90198f5a1ff2475c8eb12bd3fc645489509fb7253c46d84ac9f4b19bc7bec2511edb087c3854f278ac21574775c05325553b6e09687a3064d3b660e682849d8302c406d8181243e22ee4238864860f0f0c183828e907b20f445d806d00d63b6245dc83d1dd601a476d483d80ba017c0308ff0848f11a49af40b78cce19a487f406780ee4562001c0b70006019c7938ec11d7e13cc2758247006a00c488085591fb5091e00180b709e244440338f2709ca448c22182472191100e34781c6848f091c10090e7016e07ac847800300ce3c9c27284f122464444347923f01de4d3c7b64247816e000c20180671e4e44d4222883d048e41da449c0791ef9091e86480b700ce3c9c0f981df21ce423c0a8815320323f6c03b8246907b02dc03381a3107a01e4106889304151c5632b8033106a20cc8ed8875120206ac7f48389042a1c52449c003016e09d403b901900ce3c9c0a68fdb22560f7c2aa87550c460a940c88815074605cc3fb483d80ce3c9c89a883d222211143408033016e000c272923f224603bc7b690c9012e09d4073483d816e13c400147158d06017c7f481c905520ecc136888b112518ae28688ba880713c4888424782061a3c0338f2700be050c8de856905da4d5211dc67708d6246205bc0b7048e019c7938fa500b64134880803523da023441988750476423c31581c921920bb438a91350caa100c1ef834c880702dc12380671e4e3e9402d904d220200d48f6808d106a476c20182bd05b2412a38ad0c9040202da315c24700ce3c9c7d2805b209a440401a91ed011a20d48d68627263502de873862b048e019c7938fa500b64134880803523da0234419922f106a20f4201823b211e05940b78f6d012a02dc25091230006137489b462b848e019c7938fa500b64134880803523da023441a91ad080618ac028937e8c57091c0338f271f4a016c8269101006a47b40468835235a100c315901d20ee4c6c16f865f227118ae12380671e4e3e9402d904d220200d48f6808d106621d441a91ad080608ec8478715203218ac98d51eda2563e940338f2701d23db4201816f01da448c8ebc6210311091e82691010006019c7938449087e091a826c4030aa644aa131c65700661a0c02d88351066476c43a890103563fa40e482a90712097c1318757913e220411a44bb89ba133a201c0671e4e3f6c25d8fdb080644aa314d1d70355100e8f691352192019c79380310476423c7d2805b0006100c07480ed1eda448c1ef86210eae12cc880844b0caa413422f911123fe231446491db10fe18a47f4825d05494136001852d09ba126c88888bb91761002259c46b2099100e0338f27029a3e948f6913500ce3c9c018805b0476423c259808d0d064b9c8888003106a46b480c807f0b064b8422c8402a3db080486451eb8e9e4a6289bd1ff22214076331901ca0e31de415d44b380ce3c9c22284b3222108ee11d90c88967000c03384b31e4d41be046857ba65a20d227ec6570af50b763688224847708ec0f591348477000c7d280671e4e0b7411d844d088a091e89184dd222108ee00182730d3a019c793805b1d823afc2bc8f6d03be41dc019808d01da448c3ab9399203201f40f391c321ce0c6c18a8153048e3f6c152823b23d50b7616e81df20ed12ce22684dd22450b760338f27006620d48ed93908007000c83890c8800744dc27e913505ba12cc83b80030cae19f4358873f2246019c793805b00c24d62001d06f20320b740018f6d226e13f489a867d00ce3c9c48a92b10af23e9403b91ed00be0184964908ea3db019c79380031eda0b7448a92b10af23e94488913709fa44d425990770cae245c9009122a0e3019c793913709fa44d40018f6d05ba12cc83b8657122e47b22bcc02f00b64cea259c2dd00ce3c9c0018f6d005e13f489a92ad106a46b425984038806440225dc15321cd12ce89b84fd226a41c439f91232256187c83790191d823afc2359187097612cc2bc85a4a0e344ac95692b1122a41c2956d06f20320b740018f6d226e13f489a867d00ce3c9c956805900be016c030908f1f4a4b2688884df22461cfc2bf91012256160c22c9170a55b0b740338f2700063db4017808d01de4e1a837c0671e4e41bc83b8151271941c616e913709fa44d433e86b125da41c2900d22f05ba44dc27e91350cfa137c20f9110a0df13f489a913705ba195c0338f2700063db402e9387122f00bc33e80ef0e7e15ee48b808c85bb0b742bd901885bb000c7b684fd226a019c793844d22461114888912b05ba44dc8ea86a309be423c7d2805f04ce025499980e08af713f489a80671e4e44ac2259101029a41ba2bbc4d50a9715ec2bb85d085bb019c79380e92591000e27e913500ce3c9c001844d088a112c8919111225644049c986310aa64754900400389fa44d416e90770cae000c89b867d255a152c41a88332562476c43a8915120206ac35882270e720d04864938f21cd4ab60338f2700b2017c02d908f1f4a)))) (q (q (ReplayFast.packedGroup 6 0x2e43b580071c7621bc71d836506ee066c1288647000e19946d485cf0b7a26a426687590e1d26a60cd8df906ca057c1b985531b86154472582e9058e26a44ed80ad12dd20fe176928a8ed705840b193068cb718ec38940b9817238ea25dcddf2776384a05cc4bb1c5e00b46d4837706da196c33d86910d2e1a541438e33017236040238045286238dc91684a10ed502e605c94208cb712ec717802d000e36a41bb8365107e01140288d8104a237e432d8e4723d64b6e4378e36a5a3209431751eb81de11249c193891c66230483288391bbe01740464ba38872119423b8e33270638da32dc6650b9e16f43a486c90cb61c3c23b84cc907f12ec717802d000e36a441f865b0872119423b847d1c6638dc6c0806101de128404692d1106920fe6e184bb1c5e001c6d48e47107e011c6c0886f1c6e11249c1942b1c6521be332875b08ee1b0241fc4bb000e199402b847d0d821d64003476b9bf2370c1bb836506da0dcc0b181f1040a0a1c71482e101ce0b046d980eb169512ee00386650092014c71d847109764b6a32dc6650e921b0225dcdc31b0219ec34b86951c2638cc02f814d1bbe029c2b492a505da4a2c088c87d118e108a05cc16301d250a2053c1610285001e1b2837704ae12ec7218da90cb638bc71d80551bf208b40298dc30092360401681a910de21c441f92b10ed638fc0538e37094603bc22680b9000e0232053ce3f1bf206a443892b1045a064c6c0815f08d647ac6308e3307d20184222808d17460444053882098c3475463051eb9b0205840a6940d0282377a3b5c0551bf2390c6d481a910d621d40298dc30092360400a801723d650ac3b58e330d2e384c945814d05da4a946ef51eb9b52390c6fc822d1b860d941bb82570b9e16f41b984cf1c6e128c2a88e4b05d20b1c605476b8cd237e472181a910d619740c98dc3285638cc8f583e91c86173c2e285bd0b9624ac723864d0d861a1c3b5542ba0ca31860a68dde8cb736a472184bb0b9e16f41fb865b094a1344a15822d1bf238ec0238d81005a318420088b910ea01446e180471b0205840a681531bbe38a4952814303c20bb42c18e13251638ca630c37706da0dcc225843f089238fc7198e3709ba481483284df03f607948e38e471c9e0cb46d98e291c26099c1788c60a85716f42e783f709a236a472184a509760d941bb8257286e011c0288d811b8650aca16c1531c5150aea158dc305b650b4605542b87ee50aaa1bcda91c8612ec0168df9094a196c20288c1104a06a2a1ad4311d5150ce02480450abd50c60af91d6a85f12942258400a85b057c08b8ba4a85716f42e585648ed71dac40c54278bae4fd62fd93f48977509c25d542387e213faa0fc16301cd12ee25d836506ee095c2e7816106da16f40b18e431b52391c6fc9423045a13441f7802b033a0a1c709941f04ce50a60738db289770d941bb82570b9e05842de81631c8636a4a138df9045a508c26784d107de00ac0ce86391c2612ec0d48e3310d61a3c0368875038e13946d980db12cd508e6fc822d02c2058ca1184a3094a38dc71783ef0056067431c841708de11b410554279b52390c1b2837704ae173c0b0815f0b7a058c0cd91e90056134471784a513d626ec0568984a84b0ebc1e6542382c2058c4f489eb005512ee2e785bd284612ec20b542388ba116c1055421887e48faa0fc16102c627644eb802aa83b04d40be541b816a05b2a0cc6ef0df21932a0bc66f0cda1572a0ac3cd113a22baa09c7e30d9e1742a08c5d92255503e299859f0abd50360ea820aa8170b7c146540987de0fcc265479b8f2a1e6c32654078bf24064906860ea80b17649f65019876e4062911d2230995500e2ec93ed2356183aa00c5d927da46ac30851b9a372184a9ffc61301ea212c48153fd82f2156c26953fb8d6610ac23f53f9818605e29fbc5c70b8216529fac181047346e4307423384720d4c11953e785324f9a9f9d149229a0ef49e481810e2e4fc606a84fea68b181c9a284fea53f14cc30384250b3e4a6c2c987a3025a4a7a9f7c51d26554fb61c780ad02d94fae24784d0a7d343c478b843f22094f9e0e68288a7cb18c431d87130ed14f8e2ed8fdb27614f860e68206851b19d40dd4289851a0dac14448ff8baa46cc47f53df8dfa132a9eec1cd06514f6e0e693d98b6e0a1a9ebc66b03754f5641785b2a287450c3fe53d387820a1a9e8c5d7116d4f3e10a893ea79b14ec08653cb8e424f261de86010ffd4f1e84d87f1213d4f1624b80a2a78702941175299821e4a62961c63d25854f062ed87eca77f1f6c3d682a9114e1ff29dec6e51a694eee188807d2379423e3e8908f0ff9472606a91c8a77309b4446c86711190d6e1ad82ca8ff71c843fd53b7839a0a1a9dac6750ce21fda80cc5f920314ece10a8234a7631bb42ed87eea75f176c47f53ad839e00aa9d5c1cd041d4ea638b87fea74f208447753a58df61bc4326534f8bfa4d3a9d1c3b10ff94e860d682b105c14e7e0d682e0a73b1c843ff539b855e0b929ccd17f0fd54e4e3d1812d06514e46300901ca71f1b841e5938da2ca1fb29c3cff1094d0bfe0de82fe83070ed42ff813b0f62060c180937f913a218a9afd1490ffd4d6615a8537021925064178940a6ab45543f5534f8f561ff299dc3930bbe1b543f65333835a4b9c996c7f104a54b9e0d682e2a593) (q (ReplayFast.packedGroup 6 0x3b402d8e430c4e18b471080b7011a4c7c1318ebb02723ac2316c16102c60674040802a8c4f145c2e285cf0a0213da2bfc5010b7a173c2658e7b0a2e36f40e18e09000e36c4138925d044e010c6cd80ed0892016c331804110da48aa28bc5171c8614042bf80791c423a3c2808e430afe01bc6cd844300ee37c40af9373256a397a2bfc5cf0b8a058c073827509e9145e0038db10a02390c138816300f60a4407344fd84a609c62e7815f0b7a058c06780c9009e132a0e1c0071b6201340af81631c86090c06440b79b361124a2e8e7b1d5237c42a9814d1bad001e05280b71b7a09c40e184fd1c4201e40ef8006838709c40e18d9b0a02173c2de80a5099e10e422491871cf513f613881c31b3602dc6de80a509fa3ac428b81f7000d145e03b81fb288d13f60e18d9b01de00bc02f808d106648bc43a8835235a09c405b8dbd02c2058c34192b3039239ec8f4807b00ee3a3c7f68df084e3070c6cd802f01de02dc6b98e0904e23ac4226865709fa388402f89170e2a023227ec0b71b7a02940b1807920aa001a138c0b71b7a02941388e2103d601e402b42719c1209c473d84fd06ee02941b282590a2d13f633483ef0386366c28085cf0b7a029426785c506e6172c21c844309fa105c7478ea91256003c00a8695240a154494945178386366c02f802f01de14042e785bd014a133c0af808d106648bca1c845b23fe3a3a138c1c31b3600bc07784492712390c46081eb1072388402f808c838702dc6de85010b9e16f405284cf0b8a01bca2c800704ea09c475d8e2109ea070c73d87510d121cfc223857e816f02dc6cd80d50a02173c2de80a5099e0ddc0b083650b8a058c27b83f100ea001c0e18e7b0942145c313862d0056011c12c45178a02173c2de80a5099e02dc6cd85c501aa13dc0e18e7b094201d400380eb02be10e42348eb1256622f446f85170c124a22316c5010b9e16f405284cf016e366c2e280d509ee070c73d8075000e03ac0af862d0ea3080c758462d888e50e2313ca990406111c75841c380ea0124a1d845d0c72105a05bc0d50a02173c05285c5016e070c02b808109ed070e06a85010b9e171427d81c31cbe02dc01780a509fa077c0f585791c123ac441a91ad23b64e2482e92211cf63af42ad8dd68387079c05bce2100b603ac04a80a503863aec27e8579249202da27ec5010b9e16f42678443089a11247478eb11cf619a495f800f000e04e63a892ee816f0254075805b1c42070c75d86271be206540178579106a20cc8d691db245e04e48ff8e8f1c8613f40e492a10c5a3ac440d80fd0402375c72f80b703ee382205bc5010b9e16f405284cf2712417473d80b700a64afa27ec25d005e0bb417782fb1cbe000c1008eb103e6382427e87392589189e710802f00b651742bc8835106646b491791ff1d1e189c43a81c905da481a313c6270d061a347588ebf120e116c9ad8e7aa8bb110c2268e8f1d6241947545207906648bc0b091ff1d1e01fc0a041c384ce1a249034139832a21d40e381c30c5a04e440b44fd889a1a0c27e545b8c020602a2cc16300de039aa2bc6510d6151562ef83930fd9514e8a783cca8a3112c739544f82be061aa26c07509ed512e30093912296486aa24c4432705511e6f881511cbd365e0af86250319361e6c38d96a88b057c0c45443913e23daa20c62509ed475e02b8da923ae36cc0758e37286238eaa1fc0db18c5475e0378d8123ae38ea8f5c66f009211bc8f5543d87e213d2a1dc16102c60fbc024802aa8732dcc58880b5164950de1bb836d02c6039c27882869ee719943a48f72a61b023441a91ad261a1002a15c15f031544e63009138a853146c0c451238cca448c3874da5806600bc6d2540b80a2502a7b9c6910d81362e26e8d87089611147b94d879b1610f46c34d8f9b1e112c2268e6e9b1f363c2238d86a84302d458e4de59b96052c0a68de4a81b190c38953bb8e961c327b9c4dd1cd53186030842093531b2492540b99c5e38dc02ec66f23d5015e05c8e3f1352015c71d800706ee0d9402e8f731b02112c22684451c5e38dc719805500a612f41288dc318c218ec3ae870e9ee701247178447286238da0a5c1610b06050a02ec0b91c7e26a425d802d1c7636a42e7815f0b7a01740248047008a50c47178df91b8638dc26692b30942230441281ab022e02445ec405d817238fc4d484bb005a38ec6d48d8100ba052c8eb808c8977195432b8e2f00aa37e20a5c83523b646b4016931b1c5e01547b98df880bb0584030805f00ba38cc7098ddf0b06052c19083111c9e1f347144057935200b471d80b91c7e36a4003864f0cde19c43368e2f1bf2392c9dd8d8100ae112c98d88c11072209482e8e2923ae023402f805d0975475e0af80ef23ae38da9ddc5bd0b9601142b249a99c7650c44d4527d82c2058c324927ca60f19bc23591eb897a105a7b9c1ab0aa615446e182c71c9526a605c816302c226a4015819b033a057c10486231ee526a671b80b91c7e36a400385cf06ee0d942de83ef07e218dc3228e2f099a38cc22384a1153a120c4d487390e1e1c2c12887f11c9607e43e78e2893534acc8d689130d02111c97640b99b52173c0b085bd02c602e44d4802b07de0fc47178e3323d638dc26684a108762a7471d847d1b0203bc4c2522d8fe215728f5c0b90ed6001c4378e3a9353) (ReplayFast.packedGroup 6 0x187c4054715858e06aa313c06d1e8117160f982e48b1b49040e345798a324a5a0e1c07701cd052e7428e7308763a52053ce3b014e052c03a84670385052e053814b038650c431341c3a5ca015a0a5c0a708e611e40a5800f0086015a0a5c1c3000e057c0b1814b0b19070e2c684391bf238bc02081c28aaf01b44a140a7814e360226ed2e5040d12ee38080ca880310a4360414b849e0322068c01f24a902e628c870a814f034400384bb09ba155c72380a70eb6015a053c007014e10040a584bb1c6602e48ec8e2f0387001c0af81630196032424d8227049e37e433181c28aaf001c20080a709ba38dc0a584bb1c6602e4030815f02c61a1c9c1923f083e36a407688c523b203246d991ad23b638bc12793571bf110060178d9b1b51029e26e8e37000e052c25d8e33017203442ab84711c5e00d40538693106a1daa053c4dd0976173c2e280a709ea1c5400340a781a2155c053840108e238bc01a84dd000e052c25d8e33017201842e785c524fa15e4046883310ea48bc8118e1309ee052c25d80071c6602e426e85791082391c3438da49083058c6f845799c6e38cc03085cf0b8a03b46d9926b09ea097414085791c25029e26e84bb0b9e171427a84bb1c660184003814b0172155c26e8e3701a211c47178035106a029c727868b080248fc0768db3050249aa053ce4f0d160584709890d1bbe029c2b4842102822324176887f251520d6727883501da36cc03c80771c2624346ef4835a5e2393a200c0d10aae11c4717803509ba38dc003814b097638cc05c80610cca173c1bb83650b7a015c8eb8da9099a007c00e808d1746128441a88331c8e46b443a86c90d224c4c200864d04a2197c0fd81e51c9638a4709877524ae393a2abc4dd1c6e001c0a584bb1c6602e406880850902155c02b8da92706391c3adc6910e2b173c2e2891701ca13da2abc007029636c226ec0d109ba11dc71d44dd800e03440a5805d1c5e00d425d8e330172018426e849b0986475c98644dd800e034471d875b0e290176236805c817310e421f8443017112ee71d84bb0872137403d8db307e2052c3168e1300be03440038f731c8e2a6413388791082155c8eb90671b51155e34a93251c5e112496d44bb89ba01ec6d983f1029618b4709805f01a2001c71d84651ee6391c2ab8da91b364c7c25d44dd87e2052c31680d10d2a001c0b0816300ae00ac9928e2f09ba38ec709836d06e6481483284651c9e0cb46ef82fb149d13763328439089238dc3ad86c082970344003800f00ae013c717814b087e11247198e371c761a54437414b801e015c0258dc301a2052c0f7942c82971374719800f005a0344003814b1c2638dc6e98e47263e38026e9c69506ee0db448b8dcb89e20a1226ec00f00ae012c6e1800701a201840a98e2903de384c26e8691122e09742bc44dd9c26391c26e89431b651c56310852c8af31a3c8ee44dd86ee0db4143941e88c3198c839414b8d2a19943ad84610d81034604280070af2034421c91d9029611142258d8f28a239ac26e800f009637920a5c0d10af2001c21c91d91cee112474c87151d4a10fc745800f0096374c0a6814b1bd903460688e3e9b7b066c026802a9b63132492e44bb8e2a38da068c4bb01a215e40428e3709ba013410544dd8e2a001a25dc0d11b620fc42bc862d009a12ec042837702be0db471b84df051646c41088349030d12ee26e8e3681a315e46d880d11b96013c6eb8e2f097636f46d9805b20dd36f6003815f1b79375e003815f01da38bc6d98dbd89e2391c33e873f25da244c8d691db1bae36f40674e01a86e36ca6e5c57901a2372c003815f02c603246de91a51bad372e92e857881a336c41f88579010a001c0af8163005a00d401980310c5a372c26491d901a211641278e049b9738046e58671049e06ec16c820e9b6336c42bc4df18502039a6d8cdb11c65375e24d84c3099238dc9128e2e9b7b001c113824f120237e26cdc15f02c6366a6d8c061000e057c0b18d9b000e057c0b18db101961c54064849b099238dc113824f1c5e48946fc88c1104a24026d8c68102be01346fc8db1009e38bc25d8681233d36c6067822724e624026cdc02d1b353696719819d00f248fc0b08163005a00d401583ef1c5d366e01a80331c5e37e4264824f01a115e62bc8e331c7e366c0178da89b371a0422291d7247d35ce32a8400922f1b243a587368af315e402b8081122e01ec007800709ba366c6b98e129b37115c02e4d739c8e369402b805923ae2a6443e92b1011a38fc2258e2e95331a240e382671b65245e02b807b01020164003857909ba12f47238e2f1c2636cc71f8da90896155a25ec457097915e61b6805700f60ddc040828500fe00740038e131b6638fc6d48ddf1c6e1a0c017844d263e15e4723883510664ac4364869b235a21d448a92b3256e38bc727890f1c96194c35887390e6d237e8d987ec897b12f48c348bd8fe221b61f0880c8ea33a2c21f8e768e2b130c92e462780de3f922c6c5cf0b8a015c037944c8aff10e498d457b887215ea28bc4390119098e8af922a8387163446088252455001e00394351d3904e61bb836502be058c06580cf009a094a05bc061117248bc9c540078b9e1714280851709ee15fc0038db1009e02dc22e9374816f001c6d8857f009e0fbc28b8dbd038638246b98d9b0066))) (q (ReplayFast.packedGroup 6 0x526e303949aa9f71a4c3df54f98022039aa7ad4f518c90f4e6d883d301e153de2ff83bd1c7e04ec94e54f59a0a3424a79c3b929a953c61dd934ea9df144c07b54ed90b636c2a6fc0c129bd051e0388146a9d7010c12854e98f462002a73c07701a5539610d82852336035438b94d3a9a6516aa71c697050d538615782e1024e0622a6fc39d02de02eca0e82e0a9bb0da41b582e120be45f2a6dc7970c9953667a58ef701d23e3aa6bc07324c92dd60398b74a0c3010483054d58e4251f4a69d14b279118ae020862aa9a31b543a352218be24882897c6fb225d533e0608250a99b04cc180525ba4b6254aa65d17d06e20b82a64c347073a531e0d694c5855e518a986c5ed2619530e3d1812d06595306300921aa97f176c25187eca97b49842c954bb8786086c1ce81ad068e0734129919b0e92082293ec3ab24f952e61c387eaa93f0a640e886b5293e0a22a5bc28f03be0a2a9dcc721277152d6a3e8c00a96706f419454b191560f42a57d1a506f952b63d18e4aa91f1c5ca4754aba67e059a3fdc7ad0ff551aea35822ea95306b414f8254a94f1b5411a54a581b603d2a51c67105d152862868d4aa93f4abc107549d84461b4aa4dd39d0b2552662128480a92f218495f5495a8ae245aa49c1b305cd52463f882e6a91f03549f7548d884a13e2a45d391183138261b483711c11522694e8e4a9db7392c76d817ea90f0684a0e51c9a7924724a2d5485894a4342a41c7e3043e0df2a40c71701aa51fe30393eea8fb18049b0482d905a03daa3dc4250a42121a9fec0c727f94f0e1b882e4a3670e7c3ec8883112246cc1538cf505c217c40d193c302f1460e8c18864a8f31b543f454778bbe1fb2a3ac2a7113d51ce1dc8180a8e345543f652d781ca4b5aa37c161056245aaa34c5df072651a40b5546d82464fe2a35c1a305c14afe06d83b9257d51a68c99160a8cf06dc92f5465a4d6003c9345463824e0b82a30c407281d517e2f69176a34b0e7411e91a48d7309643af82508cf31ae40dc8678a8bb0474091802aa8b3453c0bd5457a3020f3aa28c5e9264951368a783cea88f0ebc1a194531bd950f63c1926d873e49b2169c39d06e20b4c128543b81b605eaa1bc21306f950d61b8836306ee4082a18c37106c60b8aa11c3f328452bb609a8cfc93eb0acc3c049f393e627d43264aeb95d62bb4326542d8dc630da369c4950da55076158802aa8370e748b5918d05661932920c5e9080e49042ae53fd8be205e29f6c78305d14f06428815a905b20b445953b18bd2132a9cec5c709e9124e2488493044909c62de85cf04e2133a9c5c04f091140868c6902106f94e268c083d0a707049c174537d85660df29b9c3ef07e211fa9b0c0db030119e6206879f0cf147fe8ff82e8a6b717b40bc535787e650f2168c21b073a029c1688250a64b101c265531f813a0892986c12702f14bc629a855ca3671bb48d952e78a32134a96dd161021e1e0c2b152bf8bfe060295ac3af03014a8642b8916a533146490e52938746031c12b5289818e41aa93fc0db1b0149f619c83cca4e70e1c9d7893f12a60d5c92dc82f079d495614f81ad1ba60b82924c13b0bfe05fa880c39d035a0a7c88052418b8e132a910c39d024e031c0bc521f8dc24f02907c1b50421481e2ef93eca40b23cc2ef919327d948060da864ca3ff0dc412c51dd8d9a0df28d9c0b1046946960b782e0a33f1ca4396864ca2e306b410851678c0e13ea897c39d052a06e410d8252a25710942cb50ff8e561cbc32650e38be24ff2760c3b91d8141ce1dd92008c57144c31550718fb6483a313c4410c4d22f63af88bc9b1f1a0ca2b4d8b9b16363a7a0c4411e8141be1dd939c9c27123c70947158cc21c52833c061271541562ff941ca09b0e2c8955047873a4b9a7f5c04b1fd5408e03b814281c3017c0704fe980724e223eec041208d1b1e3ee86c68a630fb429842ad83320ab2447c199111d207e0cc881e9d170e3c7454e4b8c02392a71fc3b71c7d38ce3028e329b630e4c6d84da98bc636a2201c06d08053e0e038927a9ee70e449d84ed98b0a3e0a75fc38722cd3af689787c90f9a438a25bc671096d041616b81048c5b0fc43164ebb88ea4df2758c08122e13aa602a925a9d3b0ef48a691490c02392c0bf87a3025a165274cc1d123353a3e2ea85090c210d6e1ad822e9d171774a0d4e7b8bba0f348c0941a9cef17641c5860f23565042735c6250a59397e09281789c9f254c41791f29c970ef43fe4e478726177c42b915502d64a648b04e43839a49fa71fc5fd209938ee2fe83b10f56450c7004e33891e146c27d4e2f87060f2248bc5dd122d38a634f8587086d38862fc860e9c274d842664e098562370a702c5f70bb2183a700c34307a1207640e817e9be3060445d80f69bdb17fc09a817e9bcb17ec3ed8611241e23dc38b914d096203540c04ddf8c1e48343fe4dd787863b626e9c37106c206b41294dc3850e0a2c04b921e9b7b0e7487f82e29b63177c0b64da9891e369628d84ce9b37143407a4d81826605ea5d1c16d10ba254c3f6490d921a13ea54cc8310301250e28e9350922f02bc0b6490da4d601ec27a44c585c2047492c44b7809a093c0dd4355896e13142e843058cda26a2181c30506aa0c0a082c10520e121e602f8fe890df17a4420c48f20d920d60b081631b7920ce2c087c08eb7) (q (ReplayFast.packedGroup 6 0xf043c19523072222041cf815f055e4bac262930d024e1e7c3cb80a505c2527cab381a30daa08daa91c881098a312c8a5c1cd2a45047608e8d07076a35bc30087ad2982452c3fe411d823a202aa8dc49520d9524e84d902f045a3d1a08ec88103125554398951b11020f0408e81a1292504761cf951b11020f040af92eb05ca0b8c091811d033606d4ab382210056073c96b8288aaab22043989554a26f4f241de8601226d55560c4839f2a36131444083c12aaa06841b882b305620b549868dc3008608443ac86bb293a527aaaac1892a36049c0c4839f098a5594aaa82e10346066cab188810782057c97587830722559cab4823784261fa49488236aaab029405881790be25552ab4c88103120f041cf815f25d6558c170819b098a1b543cb949f873e193498686b5293e14743b45567873e057c9be828703a21932ab2cc192896312a9d6d2d7050a4f149d655598ce21c32a49c37105620a2c96b8123292554ae0e88288a5d71f8c975427984f20c92a93c7330e6a1932a88c5330b3e17a4203855caa1318ec38642f7876e180472582f702fd4df63f0937ca3cf012c02682e685bb17a48f3409d813a0b72794d5111e5203a40768f48a8db17c41cf946c91034d4c440504b8f62412aa7ac5330aca15842cf91d8a9bf02c47a554b591d615b2a35c53b0ba12206440818ea3670e0c1e74881a8d62204402818907ca4d848d994f4a8d70624440952718ca4d8615792ad8f3a49b2850c863208721440ac4db383360684171488d89f613e424a92ac9103202c0c784c521420efc4408c49192a35bc10a83b9111922068509043077e06241cf83e51b662204986488d81b62232440c21507220ee41578189073e05bca3582e5110222143c1914d129e1fac2d39360a9170abc76d4db3877206241cf84c51896036ca918db300f249ac9865043877e0abc0c4839f098a54ac98683e520853b6e30083bd1db5410e6008a1d14320e7c0b782e10346410c64193af25225562850d0a1192a341c06d94b4a1430f940c484c529be0ee4a458215127e55542f8848f214234248d9c0db2a11428609383b902be46cc3d6833b1c5a428483687c0a36708541c8947d23662182821c39f02be05bcab182e103ca410c8cf8fe10fc20df2821c48f0a3a24343b485c320853b6e8a691491db5558e170867505c955863d1859aaabf1254389555d911e18baa35c39f014a05bca355535891e147427d87292a690d761ae947caab7453482a5201824e49b417382b324014ee606d93b928f90d76433835caab302c43768232aaaf082410880732385124e249837ca86f2194a91888b286d55566ab944b19e9410e821837caaa722ec07855518bde1bf43fb509da12a427439f9098aa9f4d3caa6c95f10ce37b2aa5c7df10dd55268a48e4aaa8f06f4192506b8daa147483552d187620f3a0d3d2d1034d551603b8140aa8704841725541809e4a1aa9fd16522c154f628980f8aa771abc3a355398d3e1efaa9bc6a10f7d50de0de8268911b548ca3e81bd111936ce6d982af2a4651f40de8865111650daa5ad5051add522e62594b52296522a3f7c85d0fdd0f4e05683d2911b223413455358a3a13ec396864d283219cc26555338b9216ec2af4ed181de3b429f8c8d7108e12b407a848b27e120762ff881caa63086c1488252aa5f49ac007925e925b10942c9484b909624b43a354dd80de01cc142520986e20b5412944c5898a063a3fdc0e91ddd1316262839d053a0d2c0d687fb0782086c999917d04a60acc38287090fe20b9c95c931705160a1401289a88ff713141a587fb055e1e7482347fb898a0e7414e834b0ff606b440287df288a4634a9887050dea1c243f8904728620b9c159917d00964c5c00c80250c9a5374a9492650d2e0844049952f18ca34246828cf50e4214349048479216554be10895332a5e355c19d850d241211e484a5533aa5e35b2a98c4c5053a0d2c0d6879d1b7954be19d87ad2141537610482070d6e024a3fdc1ad06960a741ce94dc87670ecc3fd41b7873a06dca67552d873a06dca75552baa46325aa94c69d0e6d549ea258c96aa4b520c39b55238c020ef4157832529fa52263d1812d291154860578168aa3f0e4c48b551d8e2e4f229e0d3c110c5545e3d59138a2d30e4c8b44155821e0552262c4c5031d537e64b944b18c91b4e9d286d30c9913161ec84c5031d4a761de8601253a4f22262c3e32a2e06742628293043606b40e6917d039e0624a6f951b94c6512c57c55198f5633f2787c43d1e1d545e262829323361cc440554e5877a5392a7ec2af064553b6045815a898b063c1f184c4a9c314342565463814a53b25d1c3930bbe2e8a3f7c9530fdd12ee25d8250898b4c0c1ce9463035a53840d6839d098a08440c4951705c205bca7e8254aa2f06b426282111ba653f63ac880a898b06b40ce839d00e653f48e1863f0312537c8be837109893ca67678f2901de3e32a8ac5b50b7213faa1bcdb7286e09a2a89c7610e9a13e2a88cecf1d8e03ac77a550f891e13faa31d303035a081c1048189035a0e74a3194fd03420dc41588dd322fa19943ac80c701761c2c322863b0056023c360550d80e20502a85c6b50c995426099833b1f1624d47fa550781a649ac12b55058f5a44e2a81c4252a03181c27a54ff86e20942a7ec1ad29970e7402280432995) (ReplayFast.packedGroup 6 0x40dab22c3b927e9590e3b084f4ac8314442858c74ac7f171c27f563da12e3bdc0a98fbeac773fe477b814d1f7d58e646e8612ac6f022c2888450905b20b41e853e38dda0e449f1425f8772097aa9dc5052a7558d627d85d10a6a549ab19ce8b230246cab18c3b1116a4d3aaf5c3b91bd955beab788b6a8ef0e4c42b91551b6251dc05295ea85fb04d48508dec84bf453444d889f02f6097c17e562f8a663a728c8d1910fd958b609a93c095db04cc576562b876a5332b14c6652339589e19d815aac4b19d43d0561b8e3e586c32654f980de53e404956238ce206eab10cea9037619c426554cf835e533ab0fc5ed0abd0c4e189834c820f0c64083433187560cc2b0ec04324bd006e010801b01cd586e068802501cd041e083877d057504ee1da813aac3317ac2ae53fd87464ff2ad5c1332b55397e2f683a30182397ab0bc07d237d37c606d8df081ef210c07b547d877651f2acfc3c32b3d58568a68decac271b8c75f56118c0e3a72b07c15f10dd58361c083831819020e2198082ac170e041e75609870e1fb2b03c04f24d1581629c85d0ac0717b48365601ab1a4b923bdc69f0ef557fe28380f8a99b218c44e94ccabfb0ed41de8d08abf75304431889d0f5a5332afcc21507122242afbc5db116d57d61c695f38f161fa2af8c701252553361548333299957be31886712aad55ce1de954e9103181c4409166aa8f03040bc5489878607341de86011c865224192542da33a1b24ae04d6b90c22194448888b054e551c1344c47988e355462486e51ad5311e62386e12859311eab98c46a7130cf49c4904cabcb06bcaf248f5874a0df2198c33111e957b60d88208aa171aeca85474584a21b24338870a8e3f008c00e80e68d531c7c3548744abd71b5412a55e98ef21e82acac3932b29579e025812aabcb0314128477f8efe14ec15d559d85260f041cb959caafb0ef4abe55e3856e0c92af0c291039a0f0ca7255df88f2083a953c5b5254d577614881cd0786466a262c3b10989118e2318092abb714f43c055d98fc20ae41be55d78042004c06555d58042032aae9d14d22924722ae8c3812b7d573e1c283cea26b084c89a55cd884a121aa4ac38529290b2e15483310595572e1c6921eab931e2498555c78336067410455c58f720c9aae1c043019557063188736ab43568445555bf87620cfc1e642ff8f5a0bfaadec13502b14efe8a6914928b64f2406a93be909321241e8555581aa5552ad3c2092b4e083a9dfc717051d0bfe1db8335055218047259139277e256c06a8213113a0bfc14255bb8cea01340dd55b987c63d1aadbc7750f7d4ee614b82888f1b0ee49dc47878f0e1e3431755b58d2a1932ad9c5ef0dfa250aad8c1cd231d56be1e181cd052e0d24ad7886712be392c9e487a30e2e4f62ad7c349052e0ef4300945b02fe035409695adab52375aa38d1f322a622b42d39470ab570ed444d914d05fa05ec0de80d5050956a61b88e42a0871cc49f34859a0862162835c0a520d509ee1d58e2e813b09ec04e55a7808e0a32ad2c1150236208aad1c315050956868a6945aab3f45348a48edb06e24722acec21b12aa256443091c8ab371b542809350ab231b54269485f90be22daa0ac5df2b22461247ad41511e956662ef904cab2f14ccacb49558726177c42b915512a947261de91c8ab2f1e8c2ca5595aa3e464c90f5249876a49229bfc6310f4145e64a388b692ab36c44aa87ec86031e8c9d1413b827617fc180937f02fd0b2e1e491790595564e33387a0aa7f54fc1e4559192a2216c82647ef8bbe0e4c3f78db0ab1f008c00a80caab07013402582e0aa33560ca8c8d08ab071eb43d88d62aaf31e8c1805549aa9222aa08ec11d031d3e567aa8efd01d23e529d6c383046117162e282e88ff73d1c3fd8f8a910313fc212852c82471b2c27f411d87c6047409182af2b2510067cd8f6101d23c52091c11d0742062498681232b2a0ac4159811d074206242f9958f07ca22041e087df288a4634ac1816f23ce0b9c0da8371054e55e4142828b039e078ca9391bf004a100457c4123ab2a0ac41b88189023a17cc1f2888107820e843ef9445231a5644acb817902464eb2acbc11d03125644aca82b105660dc41d0958f07ca22041e087df288a46340b791e71b860b9c0da9526ab2b0474ac9d2ad0311564619d8a62ab1f1e7408e557981aa4b5c53181832af1563600c800f019910062008a6329ee55e2200c02b25ae073c0418289041e1a6c200558b804a005c06455898c020ef40bf558787421e74ac2c5eb0fed516e1de945aab07201408e46b38a421acc2138482a36b104c09491b4ab0317a426885c70ac955fe9529228aafb0f34abdd14f298155e656a860722ed55de39893eeaaeb04b40be55738dda354a08ec11d031d55c605880f8aadf16a42b8556d844202f49ae411d87ca0472ab5c66b0cce0b9aab4c213051d559e21294bd8c0e52f208ec18f07c60472ab2c71701aa0a22aaac7310511548e20391b4a29719b438644c5916a1ffa08ec11d031d08de9aa8860823b08dc44083c1023a452c6b7427984424f1211bc189023a0abc936880b110206240af839f0782047411b8279055e4bac3a684c50f3e43fc925819b041109e6157877504f24df211bc80b11020f04a4f811d098a08daa4fc19f033a0a1a262d14b15f108de0c48881023a))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa61dd8ddeaa4320bc1e854bb8bba5482612c29529751c561c28c24807b00f438a541187165042b47c0e304f1576e15c95daa93b1ccca4e565f86ee029c36a836504ad527e019856684b7154412d4de5877a37926e1d49f1b850d6e1c4835aa7e718049f95333873a4cca46fc5d711bd591618693f6abb3103c158802a9b670e146d9556b82c25762ab1d5632c8a28aaab1c3bd1b7b17e46de860ea847160cb47539daae62a8a85ecf09088e3c6a83ecf8f217a41f299fc3910fd5483e2eb85d9139d30961c78c24a34b536c27a4db3a67e05b2277c693273906ce304818f07ca18240c78f79073e06cc394872d0e621d4c3a6874b2cbe13bc30491a5091e17c4b3894090aa24d4c6d99200a34b0f8c1cf815f07b2483c157930d024e49b4a1195630f2e519c8d2864d06fa0fcc1f894738b8613da812d02505c1508e1cf930d024e49b4ac19563041e1e5c06680252495483e1cf815f07b2083c8e1920f003203449be917104494d7e06d9644a327464c9d751dd875e37b28a3c07d24f524ae42b8db1014a0e7412b83711c8d12d67238db106e2451a16ac0db28e506ce304965f26a64d7c2778189031e51141ec966f22e20844907820f03660b5428e85210eba169498685ed0a66049c30384b529c6508c27f892b0eee59da16ac39f09f24a9c80f87692d520fc4351930d024e0b54a7a856508b2169216ac79705aa4774326535facbe13bca8984650d2a0fc43b0860926a65aa480f92a70b4a06240c7944522ce21bc1cf812707b21254ab5935f29c55aa62e196a78b9a13eab52c8f90c215a6e093966d26195a4e3038592ac7f16fcb1f568f80fe10dab44c019001e0322b3bc6a30c9959b62b0855f0f3e59ae0278416acbf18240c481272d363edcb1e5653a2ce10da369c64d043e1b4ab03d68d2ab73c24b478f1aa9c759ac2b254db8b8e16e42b0535fa31a536a991c3a10fed47b68f6895e9b7b4d7c47b45aba64613fa2a0c6130b560f42010c02100260332277c60909de1d2c398872d0e521d542a094e31f6e36f40dc961b056649b40c4546783365a4aa32c39d04a6519c12b53858be61fda2a0d38509de1ca439687310ea61d2cac3809d09d61824407839507b2538c2a0827127621044a3254e38f3e1e5cb0d54af9c5a39043e78e4ca8cb4df4b0d538589de1d2c30495872ced48261d8907089df13bc90487671f6e1d848b852099f6e1824277969d101e482415083c104360a1c1ce93850ed2079412953ab87e24dca904c60909de5a7440782a11f6e48249c2c75922e1482627786092d3a203c150839d1f6e541c03d93730c125a74407818907b20a841ce815f261a1acc90494aea6e7170c2e684f48d67049c88044ef9f6e13bc280851d0ece1d743b084d92b0e182440796a50312561c1ca80d502be17b498693ab014a49a4ac1837520da4ffcaad4541ad124c347bc44ef9f6e1824a71946503125a6c3b4930d09de1e7437e968889df4c3407180e52d361da436a80a7101e0f64a4f9373270a123c37c86ef2ca651b4247840709061acc1f884ef2832521c3f08540a70b49a40268210a6e74c342f68127073e581c9b991d92a66157c83683f50b7e14dc015946d27094dce9b9965ea8cb1824a7181892d361da409385ed261a5194264926b091e01ec48684830b7e181c2d2855ea9c71824b4d8fb70eb2561c40783d929c6123c2f489432762502404b8413080e4a1c09396a701ca59b4a4356a7921a49ac303807725a658eaaadd55b0bae2e345b194f71735538e30487592b0e203c1ec83952d363edcb52949d0312527c093930d2ad65a249348797002e560c326837129c55a9630494652d474c340c44c2587263092b50d1b1041d4c361cf930cad371d7c1f2969aaca71694303886f26ae13d43f084312ca50ac629b82b0a4a70acc929569f889643bab2fc4892cbe103c3f186cd28395a7637f9586ad37561c4075699930a140c4bf569784a601340655695870a05b2b46d68d21ee10fc8844fd19e2a40340a68fd0ad27067c1295691ad1a3c24b47c43d1e215a36222844b21d54b461c392d0ad172e1c2818b7cad13479c93456878daa029ab42c38325a15a0e1de93f4a73b4e742cd568182a23fe2b3fd40716b559f635a91c2acf7199c33582e2a107400c87282fb210559e61df83c1236148261ce92089cf70e3c73d567787c6203ab3ac3a10f361fdab24c5b52c91377e2fc8ddeace717bc265540d8c6a5032a43c39f290e0b94171819b28b959c62f884caaab717ec9fa860f077a0ed447b955b1a0559be0cd819d041959b63cb87590d6a1aeca4e9652acb3066cb2c566ba30e0b9ab34c417002a19329c2c65b086e13d489d85c70b721c4c3cf856485630ac49c2465b8c62196a11cc5fb047205f2b33c3af079d59868c39660accb1e7c17152538f2e494ab31c5d70baa2e12b30c55f05be1572b2fc489080e1034389565d8cd21572b2dc011001e039a2a0c54d0a81550e3cb9542a90b521486f5659833a081ab2bd1032226111478a4bab870a0e0c1c38baaacab17ec11c817ea2a30ebc8a854b1a29a52c2b29c64d293e586a2c3c5871239594603b807929f9593e1c1838713f1581e2e3848f2c0e157ab26c5111a65592e1cf815f283b4634a0e837ca17b099c85e52898e02147494456498b7213d292dc38724b652e2b23cf4b045a) (ReplayFast.packedGroup 6 0x2323dacd8f1cc21d7c3da473b8e721ed4730873b0e82398c72c86991cd21f7c3ad8f389b5b385c01f8dad1caa36e41078e5d0caa00fc6c2843f0d1e017c9a38e5b0fbe1ce43da8e610e821d6c72c4db983ee38b26d6c7e30fc2066c1f88dad1cba19acada4dad9c2e108c01f8d850f8e39a4346837506de0c941f886a70896083c6d6869b1cc636e497687390e761ed47304db980be244443a81c701c209746dc4dad8fc61f840cd864d036a37a23e3c7e10b1e19ee34f87bc884700fc3f0836f06ea0c8c21181f70cf6361470b8e5d1bc61a0c6d68e691cce3a4c7298e1b1d5e395434f87c70b02396a70dc7e125da1ce43da89291c363982757c68300be244443a922f1fda4a2a749c03f1b0a07dc72e8e6700be1f8c2e6837b0b8616ec0cd83ef0cee1dec72a92d52de61a6473185c303360fbc2dd87e30b9a0dec33b877b1caa015401f8d8503ee397473396ed0d06194c31386b11cb6396439d93071cc1399e22584451ca6395434f96f29b5b00fc33d8d851bc6108c0fb8e5d1b5a1f24733940b029a37226f4c7e10fbe1f24b128e669b5b108c0fb867b1cba385c6f192b710ee46b401f8d85048a090c7308dad1bd25bbc7294e1b8e76398a6f4c02f0ca250ba33dc42303ee19ec6f4883d0f9a19ea3dac7e30fbe1ed26f4c1f7007e1f346cc4de78fc61f7c39c873b1b3a1ed612295588cf7108c0fb837506de0c8c01f87e10cf61ed4a9c8da28f6b379c34f87b49bcf0fc43f187e10336193433a883d1bd21f1c2c08de69bd31f3c7624de78fc2170c2e487bf0b2920f60a88dee8cf70dd41b78323007e19ec41e4ddd888a112c736483d8fc220f43df8da2907b05443f087bf1bed19ee01f867b1afe05446ee467b807e19ec34c8da30f6b05446fb467b807e20f421181f706ea0dbc19186a50f6a0bbc6bd8def0f8237a4222867b0b8617242b48593084223148d687cf1be6154497a8de68f6b19ec0fb803f0b8617240e4887d118e1f042b485930f6a37a40a88d8c8f6b00fc21087b5088a37bcb72814f0aa637523dac03f1b3235ec21e814f1b12154c6bc442386ea0dbc191803f0b86172410781f50f6a19ec35a86910d2a166c2118ca11d5d108e41e836f06ea0c8c7168e3506f20dbc14384231bba388c179856b107e340c3908cfe8847495c43e88c70846378241fcc630f5631aa3dac19b06ea0dbc191803f041e19ac0fa87e30fc25bcc326820f107e170c2e483f10b360dd41b7832323d61ed470d94fb1b463a4c21f8e80a9f7389c17882fb1bc5386e6bf8e1b087e38628f5c6bf1941389e53987ab14bd32863ef8623101520fe1ba836f0646396c70e83f10b8617242cd8deb05de29cc52f87ab1d5d1ed62e185c907e2166c1ba836f064629445518ab70f6a39a471382ef1bed07e66ca8e89087e39d20fac7e129f500fe3f0836f06ea078c0fa81f9007e5be4b7e8323107e54e46504dcf9cea111c74b4ca199420dd41b783230b8617242c987c09943011c1b383751f6a328433b85510aa60b940dd8dcf1caa5bfc6f44dcf9f6a32842a9855108720de41b384411b9e47ac72c86d52df5373e3e78dd9029e37ca6e6ce2d1b8a053c6f04ca1994210f46f38e530f9e39fc0a785551b99328672a8de9029e373c3e785551d2120feb7e96f9007e10e40fc81e3107e5ba465097012e061f3472a5703887a1f3472957019d2610f47404ca18b8617242cd804706ce0dd433b84170aa2154c17281bb27fa32847348df7029e376a650c36706ea0b941b783230f9a385c6f18e551b920bec2b58ca1022e2f2a498c93110f55bfe0a78dceadfb011cb7e803eadd35ba472d56fd887248a2b7dc91904ad5be60fe81f51c8120fe03a803f0872413a01fc1f503fa390401f81f903ea078c41f4db9926a36e298dc5850f793ce63e68e5a907f20fc70a494b88ce160c4a548b99c5a1f34728483f90ea38b479c8de10f9a394471e8fb50b0a38d441f87c0807f07e40fa81fd1172390471687cf1c9a38f42a88e310caa4c6c2aa803f1b895bde724873f1c715bd639f8e350d363922b79c7e30fc2066c1f786770c995b9e3e796e6ade339a4b77c7c92ddb396c2a88e66add7189440556e7adce5ba63e68eaeadcf15443e68ec4a3d739848f58e58adcb3a3473c843f1b315b8e32a86531cfd5b8628486e111bd5b7eb6f8b970dda2e0ab6fc6e50dc62e12b6ec6910d3a082a211c06b0ad6108a2c6c6830b195b6e75884d520d9568e1b895a2ad7b0ec42eb96bcadb31c8483856d787221b8c46f56d58bf6175c54c43338266486c19990a0a3c7123c8f156d3808a48a2928c68f24a1450e1d885fd22864b4245ac8b527455b462f0855ca41b17ec308920d1c955b3e2e385b90ab95b360958562ad97180c96456c9ad922de42818b82ad9314442858d30ad8f17a42ae4b738a1e14545b956c582660ed4b2a56c38bce05e28abc5e10b3a455a8ffc39d035a47fab60c5df0c1646a48b0559191f2215c8aa8db128aa0294ac856bfa82e1c2c967c7e3259d5686ad083d0ad7b0e1c7108ddf11f2240c8aa882f29721f2c1e64e098566549c70456bb870e1b8c9c691b2ad731d0c41588fcad6f1824a22886ead6b4f24b59d20d0c2558c61c0833f2c614de63799378ad631c0c3cc87f6ad5f0ef49a748a78fb60854453906ead5b17dc30756ab8f5615d2b29d65309f1)) (q (ReplayFast.packedGroup 6 0x5602729c3f307de502426686d51c5b02945d14e2587e60fbc1fa85e90aba4ec426687830daa02943f74a51a436294270dc043271537ce85f856b1ff137a636486cd05151f76318863b0e1d02360b780cf044e1f7202dc05b01da11340464de18cae1ac26eec3910dc6175c3f64ddba5f6063a6dfd3630abd36e636495c10e151a7e34f890e9b5b1d9cb754da1872645fca2a42438c46090a6c2c6091015203e3ef880e9af31f7c4054d73818e0622630cda10f92368c16c8d9492333a843e48ea305b23a5a41ec5cd28e51f367d891a10f99203e1f2880c8f9b1a043a092ec8f6b040c81147b38d02419a3bdc5c90ac91d6e3d9930a84e71f8c13995288e770f94408467b8c3e1f7c3b0880a8b3337746c6843d1b1112f691c8d91088a3a0a16fce751d1210ec74b41f38fbe1d6a01fc03f033607cc0fd867503c2077c0f294ae847720f472e403f807e07cc0ef8e3483f71f8c3f083f12ced00fe01f81fb1b2a07ec01f823b1b1212f40f981e51b321a040f08d850fc21f7c3e78da12c4a0b7c6508d790e724ce211dc1f308321f8c2e687e10b860fbc33b924b09ea07cc0f081df06ce0dd411d44bd83e6079401f81fb1b3210640f081df06ce0dd421e92391b1236446ca823b8aa2154c172823a8843154c75341fb83f607cc0ef81e51c8107ee0f981fb2de61a84b73842088471cfc724442183e607ecb7986a103c25bc20fdc1f303c2077c71681fb03e6108475681511be61f3476281f78b0a07da210c1f308420b7c0a981511ba236fc76c87cd1bb510863f087df2c4907ee0f981e103f61f3c72941fb83e60784222868100c24b040fd41f78fc207da0fdc68125da1f3c39c87b483ef1a843de41f383ee07cc0fd8e1485b31f8416c437b922646b470b42db8fc254e20fdc03f03ee07cc0fd8d8285b31a7c2c087bc83f707ec21082d9088a017c2cc42d9884221d4488887d256221dc8d681fb0d0607dc0f987e10fbe19ec16c842305b65bcc33b83ef03360dec3298eac88470b6421196e3101d0b6616c84232dc637a473a42d98fc21f7c16d84bd05b2115c71a44bd897a3a2216cc67706f20d9c2dd85c91232158412b82d88cf707ec0fb81f30336108c33d83ef0cee1cea1bdc37b089a5bd4358437b8fc617341bd85c30b763a0c750877b247519ee0fb8423084221d4488887d256221dc8d681fb03e65b8c33d880f901e113443cc44b1ce1203e71886830d62017c01a8d73011a143471c467b83ee108c2108877235a07ecb718de90fbe39b473f87c91d02187c4198349101d10860fd81f703e61084226844b088a38f4211867b036a38c41f7819b0e771f8c2e6837b0b8616ec71a8e4d0ef648f233dce311c7208ee754805506f20d9c11d442183ee07cc0fd84210d06017c0e482ed0fc238c42118e4d0e761f247288e3d0f7e20cc33d8e348e7719548e944238fc21f7c16d442183f607dc0f987e30b9a1f841bd85c30b761f7c0cd83ef0cee10843bd8e510f920b6c726442188425bcc341805f1c6a19ec2118e4c8cf71f7c32987c90d62394471e87390d3239244058f410c3e38e2211c5511c791086b79805f122248bc2108e490d364cdc71a442181c236dc488922f0cee0fbc341805f03920bb443c825d0fc617341bd85c30b76066c49a8de1256e04dc7288c610ef638d216dc2db2c490b6616c8ea884870f8c3e241fb83ee07ec0f98e40847708ec983825683ef07dc33d873b08461f8c3f0819b048610841f8864d0cea3adc6d6858f0f7936b63e58eb8884307dc33d82432de6387c01f8e8d2dca36e43f087bd0f7e15a41768420848736b433d81f71c3e00fc10784230c6236e434f86991d1a3ad470c87c105da090c6d794491d364b7c21c91f11d4d155e02f80e9258d090e75a8e8d007e090c6dd85570872110cb7289191d35090e121804d00ee025c06680e7052e4dcc28d818e9c3316147534db98cf607dc6d6873b1d721f843ef87cb1d6e589416f81f982a637520fbc4230b860dbc1ba85c9033619ac3e381f70d6a1a4c1928145194216420fbc19b0cd61f1c0fb8dad0e76108c01f87e30fc25bcc3268e3503f210fc6dc8e5106ea0dbc1928de71c321afc55b87ad14a138666508e1c9bcf0bc453987ab084136e60fc843f0fc21ef43df85690b0a0bb470e8421a5ba49420fcc7e11c321a3c2108e810f7a1efc2b4858505da07e494592cb18c1108670c868f06de0dd43d1930105e20c9443e88c71cea29cc03087ab0842328422187611ce136b633d803f1b3207dc6c147c78fc61f841f895b48cf71cec211803f0d4e083c6d68db91afe362401f8de71b1a36542c187c70fc219ea6f3c683007e10f43e68da31c364bb43e78d951bce36842c28f3f1b3d386e21e806d25a9385e32a8de988964be26ecc3f10ef536e6211803f0d4e083c6d6873b0f9a1f3c6dc87e10fbe589416f95331bb20a8c31187c49bb33284a994db98fc21f7cb718ead1d8a38942c2934b00be1ef4761869f1d223d0475087670eb536b639d8dad1b7237643e78eac9bb3156c0a98dd09b7336b439d85510aa61f3c0a98dd89b5b1cec6d68551007e1f3c6d04dad807e36523e3c7cd1b451cee2118dad1ca61cec72a87c71cd25bcc34a96ef1cb91cee39d8db91cb91ed66508e5a8e7736b472996f3007e361470b805f0d4e1114107873b25aa1ed26f1c02f01de) (q (ReplayFast.packedGroup 6 0xb927d8d21f0dc2253c46d84aa9ebb0fbc1fa879d1e7317ac2b2413b85520cd43d8813a9e1f0e1c9cc4ef387de0fd42f5855e9de31f7c0af85f322ed374e6e990469db346040b542e5855e0d141724ecb870e49f2762c2af068a0efc1914ec381aa05f275ac3b11bbd39be2f880c709a114ae285861085bf0a4c8c540b9817239bc29582de9cff0fcc1f793de85bf02e473f874d05bd3abe0a589d48173181430e80b90fbe201ca27917681733abc28f82df0c0a0fc41f984f70c7e191439b871701aa230475a880d14da02e489b89d494db2c24ad7944b14d93ad60c2880c9d5f209473f4ead803e005c92e80569d270a4c8d14e9195a24ebc4ff4e7f87e20fbc7378e758a3e11fa737c8c11cea29e40c289b5100e39ba73ac62511820fc41f9860505be13dc38b80d5156e0ebca694e6f81722aba731caaf029626d2515c0db145527ae4f58ac70dda27da4f5c6e10dc627aa6f9cdf321553956301859295830f0491b49f382962bca460c0170872007c04989f307de0fc4560968d0ec20fbc1f88ac111825a32560c9f315821d841f883ef2ab538961f783f52c312b0631b863f08720fbc1f896910d823c6a4f9c3f107de27cc7848f1108763c524f9c3f107de27cc221844921d527ce1f883ef21de10fc88149378bc6502216fc60526ad052e05c865f0c460fc41f782df1cfe18940a542df87e20fbc31282de918310e4412c63f0c6e1b0232fc0b9087218fc31b83f11caa197c224843b088e389478986c10ec63bca32fce55126e197c41280a51b6221744a98e9090b7112c7874825926e02e41c986450c7e18dc1f886491582209442e895328aa4ebc90f86d5094a27cc5758f5d053e10fc21e82551d9607f47b14825926e2b041c98e928cbf0fbc30988f910ae455442d91691b624584a2a8037014a197c36a84d3080a230441281a90ace566451a81ad13d6481c4c24e55926e02e421c863f0c6e0fc41f78e5521d225c4783844521e21b043b190a49cab02e421c83f107de395473190ed089a25c47824e678bd21332731c3f107de395405c84390c7e18dc36087632145395605c8441088610e41f78e5512e23c2a72ac0b9088610e431f86370d821d8c71283ef1de124de49b861a9ca70abc1ce939e9c4b10e44b84a43a3263a2a49bc50107de24dc30988f910ae45548b48db122c2515408780a50f06395249bc0b9087214b42808ead017210e442b89710366504449b4971803e005c049493792e2547c51a492b832e066444847f98bbe4e1ca2a40b99c4a394c05c861ba82a3a222a6c2af068a391a05cc61b0c2602e42a68e2507de23e442b91551b62515405286d525cd02e605c87f911f2216e42b91551b621294a2a47f98c36184a2a6c61b0c26177c47c885722aa4584a2a87830daa22dc51a898522d236c4052810f240e47fc4f540b98c3639bc42d8eaf014a186c05c8e6f10b6389452187f9016a153473891608a9b186c737885b0ff2153405c861b1cde216c2ef83f112564d5cb2485f51cce5a92495c78b0c360fbc05c8e6f10b63894324861321de23e42cf892b26961d3487a87c921e11fe61f8861b07de02e48748e6f10b6389401486490c26398c47b88f9227a59248a491551cea1c5c8b0859f0f0a408c55e934b20121fe487a8137126d290e1f9921c92574554a2a86d50fca20544fb8a4307ca0f8c49540b98172186c737885b1d5f3abc6d840b98c3639bc42d8e25017214644c2854d0a4226622a6c3930bbe5b8490f86e10b624e1a05cc0a5017202bc056854c817338943f286450c6e1d7405c454d9c4a146430d8e6f10b6398c71283ef13d6184c47c8e750b3e153c55e85f70a9a39dc8ff8a349cc7398c08791691d5f215c756c8f90c25398e7318e71ac722542731c3ef07ea398c8b04e6f8c4a0fbc7388e6f1cfd216e75685df0fca18dc32483ef13263a2408e88b70f4225442b1885b021e45a2756c7e50c6e192431189931d1204743c587a102ca00a400b83ef022e04ac7e64ea3822e3a22730c63f0c921ef230dce251ca6396473085011581185e30d861722ed39867308e590726168c748895110b63a4e48b89929d23177c45b8e889cb339842ef8e931cb23a42749ce610bbe3a4c748c8f91d213a4e73085010bbe0fc41f7885722aa36c4a2a80a50daa134c74888f70b3e399c8a48abd2c921c5c7494ea18a2a2612749c7f915a13a462cf8e809ca7168c7304ac1958217a47294e819d02183a736c3b10799398673683ef02ca1f9431b8029002e19247308993023a1e84b664e8993263a0e08e8a3e9cff186430e91769cdb0fbc2fd8e7f1cd93a062fc85f715d139b62ef860e9cb30e4c42b9155297e36c2712ce591cda2a9c4bf8e810a02142c7128a9c9d0339b455386131cb20fbc73fc8f91ceb215c8aa92db22d139b672c8e6187de0fd42f08e610abe39a63c1810f28d139861f783f52da139661c98e59153a39844bf891710ae23e47028623154d399e1f783f510ae45548b49161021e398e3c185649cc3396454e8e610726177c551859d154e398c3074e619cce2a8c2ce8e609ccf17f455b4e6391f2215c48b897e9cb3396473185fb0a362a9a731ce530bc639862fd8aa69cb3398428086211cb22a9a730c5df07de394c2f18aa72b22183a72cc3ef0c265b0447c878310ae45548b48db128aa043c0528e558daa) (ReplayFast.packedGroup 6 0x25a4a3e873113b124de8c893c88c2f1ffc1d883bb0e62280a279c3af236513863228637200a1c3a16fc9eb15fa27ec3728aca8507188c0c442758e2e0fbc16f84e10c2e09d414190a309e60b3430291cd0bc624dc12486d51c72029c8bb44f393922c0c1de85d920e10a0e13a82df0c2e2c0c38b83f107e60a0c27b86052d6a0b3213ac2df07e60fc413a828309ee185c3038adb16060ef438b954d27910a0e27082df0c8a18dc1f983ef09e64024b388ef10e1909d631f86450e6e0b7c30b8b0309c22634141828104ea53924c6d0a313920fc41f983ef227a13dc26586050e120b3457e8e591d11185e270863f0c8a1cdc16f863707e20fcc30b86050bc624dc27b86d505060a0413a80a722ee1f7c38690a329ca3aba30bc61709c20b7c38b83f307de0b3428a8a5f131a59c436a8a79ad72184a52fc5152d6927561ab834f046926361f983ef2012419c75746178e2e275416f84e107e60fbc4d293c912be219c30b96730e12402477886072ae6263230bc9a507e20fcc30b860709ee0354a2d4617934a18fc014801f0c921ef44c681430f5604d46fa8df70c2e202a270c9d50c461382408c03f04a5138640586450c7e138430286070e6e0b7c0c783e30c7e19243de82cd0052007c750814327ba18fc32487bd14be4004809833b1c4d1d4656895731579138631f86450e6e0b7c1f983f109ee1f7c13a8ead22fd0b7e4ea862109c2204416f843912e214b43a88ad5059a14041f883f30c2623dc9f98eae8ea310e431f863707e20fbc2f791770d82362c3a88d8685bf0b34270850105be184c6f388f685bf2044322863f09c21cdc38b851914f2146416685010c8a18dc30988f711f245248aa8a8f0e162a4c0af839922ee43c40bb82de95273abc7e485f90ffe27244dd89cf069e487a547d44522fd29e616684e10a021c5c30988f711fa240c8a4882b105e29e4778819094f30b345318501152629e42fc87ff25a20d3c54796e1150129e65818ad10dc21d0a408c4e10c7e191439b89d50e2e1f7c40883f107de19ec53c843912e2166253cc2cd0fbe38942968a791cc5389628085190fbe191431b870b21e916662cc96e49bcf0fc41f993f3156d298e79c87df15e527568828de71182275453185191369298e05c82cd0bb227546f3850101720b3446087170a323a8c55b49d5a20a379c28080b9059a1c5c53189d51f92460430888f711f2452442b8e2502d6043c7794e25869e0e2c3ff8a4b0f3a38928c0c0b90bf60b327e4c14b14c614047578acb0bf241c4308834f133e4a8447c49d5a20a379c38b8fc913a945fe2f591769f9302e416685011f913abe7578b08a20b379c0af84e128be02e41668de709c23bc438b88c10c8a18fc39b8a790c6e1c2c28090f510212a4e5499209161143d6579900b21e217ec30850f191ee23e48a4915527923a44584500b807e0de41b3829304a529e677885010a322b545558aaf156e0d9c1bc803f0bae17e483896d70762279c53c8fed8526031c1284de78172191431f83f10052007c1f78fed090211fc0f88203040a062439b880b1de2181c2798e61028656b452f88c107e2405c7f9900b1bce400a7f6c71701720b3446085fb1fda23dc8a493c9156d3fb64608aab01720b341f983ef1d1e2a7430785d30bb213344da816f1fd9428e1f983ef0be2031c2664ac185262b02833c7092ce54026322863707e60fbcac584cd09a640162f7870c9f93298c751c3bd20e13a867508ea29f5b054c7d64ea18a123a827e3c387243d3cf68ee914f2849297e099813514bd3ce62e98a6302be45da751cac70a16266254cca150bf60ee454c4e899d1226642888aaa9d131454287897e96e75b242848b729cff0fc41f78e7f27d210f4741c4451e0d39fe1f883ef21d2216c8824e6f826a59526f8c347208d2be688888f895e7175c2ea8aca95d718348d5941095ab057c2f8917687eb0fbc1fa85e90ac92a9e08b815894c717642ea89ba947f23dc3094a1d877237c219ac73709f10b36166833513e720140c749c58bde39fa4c9c15d10a222bc1e6461ba3ba04d485043b387e60fbc3808e6e866b063c1668e8905460cd41a082a3057a2bcc31b864923810cd657982bd0c6e00a400f864906921e8453181410f1604cc7fe42cd90162be416689c51de2181c80442cd9e7a192431b863f0c8a2b54575861b065e0cd450e89f3147e0e2c0b28993154e3a0c1a48a6305520b3444a914907662be2741c3ef07ea1e0c3c58f3915e5186e30d8af3100a192431b863f0c8a2bac19a8a1d13e628fc0b289930052005c57c87370e4204ac1a08fc695ab186c4028af2866b0cd457c4aa78052005c095433593e605941f195af147e264c31f8029002e192453187bf066a1eb40958fc893e70af47444993821e27cc2f6899295174594a124993831e043c1fa83ef0aca264c08e86370c921e8408783ef1516191431f86370c92201457586af154e2be4a0790089517043c014801f002e3a0c7518093138a3a247f6847d0b3e2b547f7834115160f8c0a1813520093a0e08789f31326043c7f68e830116419c5534e839d060d0485193531e01428e087863f0c6e19241f783f5057a17b42b287a1031e201436090678b3e2be4804d57315a93fb61f783f52c3d27ce4e2811713e628fa7e6c3a702f13d761c3944693e73d744f942e5872a)))) (q (q (ReplayFast.packedGroup 6 0xb341f889850baa0b7c7508017003e009413a80e71bca269213ac0b9059a0fc44c285d505be3a844cc801704ea12c44b683b92db2269231bc3bd237237b21f8cafd002e02e416683f307de18dc2e985d70baa0fc43038751018e428c28c84d10b4a1c244608aae87e3174c0af8017072e02e4166827507e2007c1f9802509fe45dc53180e701a600fc7f6463781720b3431b85fb0c8a23dc8a6863e8c8b02e430782cc8c7f02e416685fb04ea005c25880d50302516c1da95dd14e518de05c82cd04ea191431f863707e20fcc324961b09fe13e430385011d0223dc8a689691456036cab98a1492d3415454c4029877e00a22fac34523e914ae2fc906e89c30eecb6c43b387820a4c8cd42df900a0b7c05c82cd0bf6183c47b88f9229245541d984e1161222dc525852b2d8a29ca295cc25002d138600b80b9059a201416f85fb0c1e23dc8a4914d0766086c1e082a123910ece13a86450c7e18dc1f883f30c92586c27c84ff0a42181c2d288c1138a0ef49a78aa285bf005c05c82cd15e60ecc90741f38bf214aa00bc0b9002e06220a5c10f02d500a61a2936c802f25a4014815f03e617b48bb8017004a033498680b902960b7c05c82cd15e617d40a585010c2223e48aa85210c0e13842d288c085bf0b3457985f50a020b7c303861111ee23e48a69155136a1fb41c6839113b926d65848ae112ff0ef46f6402992d2057c0f985ed22ee0e64322863707e200a400f8017004a201438787f7019a0f940bc8607028615547308df30c8a18dc3878adb157a27c437290ba92d3057c0f985ed22ee052c05c897f0c0e16944608969156d25fe28c814a92eb175c99f497187ca0f8c10849698a32181c9ce48a78776229a32fc0db284d0d763ed83bd06b913864f38a9d275e2aba269c78307eb0abc1a2926c829709d41f884f901aa0fcc0a5950307ea02e416684d3100a13845708ae90bae5a0a270c135047216a42eb92110f562c22269c27507e6052ca818adb2ae62c0a1fac27507e20fcc27a865f0e72134c1f783f30b6a132c804816f0c8a18dc38687f107e9052e32f81f301720b340a584d3014a1384804897f1d122b542fa89690172184c166496991fa25a442394a5140d25a613a88f711fa45344238a5101ea03540e693b889c313840a580b9059a18fc31b8e890d8239fa270c65f0296134c00f92e489a70fcc1f784cd09c2134a0a5c14b0cbe09d41f8801707de00940648f848297197c0f98ad50bea0fcc1f796710daa052c40280b9059a25a4288897112e925a64b48a81133d25d63ac8e7e829702e4166865f100a0fcc1f789e7156e2abc2fc85d70722052c4da96710daa209a412c5d70c1d197e05c82cd12ea297c32f89d9139e209410190b0904b0fbc32f89d921e60fc488389751e3210fc41249d98c8a18dc3878759139f191431b89cf0e26201438749cf8cbe25d41f883ef220e43cc88e843d104b2a744f38017004a0334940897e8cbf25d432f8825100a27ac4ec48258cbe0b7c1518a8e8cbf02e41668825100a2bcc32f89fb13fe17e430588f711f245248aa901d116e27844ee83bf13770d24a45465f81720b34412880515e6273c5688acb0bf2182c47b88f92292455480e933f116e295c3c18a3506920abc32f926d1375273e412880501720b343768b090bf2288c53689ce904b25d441249d993ce2a743728aaa92eb005c01280cd1b0e2a4c05c82cd07ca184c47b914913b226946c590192b5e25d24eccd87152602e416689d91e9202c45688ac70bf240648378a572b5e28324eccd8701720b344fb89ff0bf2406483789e12b5e27626c5c985134a25a44cc896d0bf21b948394d8785461afc5474a9387e209d427c80d507e613d42fa80b9059a3a844028af315252bf605c818895274fd430783bd11f22c248aa8e90951f09d432286370ed2201438941f384ea0fc49b987df0172202c290851d03e623043ef8aaf13ce191431b8713153a1bb45474a23930a267c376896883e7288c0f982a3144607cc3b083e3152611e44b84a93807e0842547c7671c892a062eb8391104f209c3f64a2384ea4eaa408c37910212636220844d1e0909d613a8617859a02e631180b884eb09d44c686170baa2bf4540461784ea185a4e7ca2315963b044fd4275951e273c2fc898d04ea1c5c4028af31525185e54789cf0bf2185c3084afd951e273c38b85f907625acc3ff4a93a3da4f22547c717139e2a3c13a898d130a1cc44b683bb0baa36f2547c9cf0bf2263413a87170a161cc450683bb0ffe257c433947c94bf5a6428585111539280e2aa82e093d725c473f49cf84ea273c4c68ad10e9a1d543a583f107de280c55b848313d602141f790b1214a184c25288fd108e03e44d24a0387e20fbc28190af214a10f485449eb8a16269230bc2750e2e23dc8a48616939f1d4c13a49c58a422ada4c6c27507e60fbc4c689eb0e9659c24c6c275131a1d4c4e2498d931a1c5c1f983ef1d5e17e44f589cf0bb241c4308834f11f2215c0b680a51ccd273e4f58eaf0bf2263438b83f307de273c2eb90710c220d3c47c91550fda1b549d849eb8a3a09d24c6c3f307de14044c693b09393036c7ba498d84ea1c0436a8501138a1c5c4c68b09134a175c3988a2b2ac5263613a951d12be219c4c6899f28fa1cc4511498daa3a257c433895922aa09d42eb87ed0722) (q (ReplayFast.packedGroup 6 0xe4004880f007e09ce353820884871f842dd87df0b921e84339855e84774a0c2af406980d208ec60586e1181d08ee37686e3198901a66638c110dca336201cc03900d21d8c4074069807200243f187e100d208ec65080172cb2542a11dc7df0fc2002412195930b761724b2e8017007e1f8c3f0823a8487005c01f87e30fc20d9c1ba967b047759643268697040d07e6332870a83eb0cdcabe41c5807e07146ff8e0f058a37020e2d23505860b1c6e441a98cca06fa0a3c03f1bf636ac1168e4480d300e40f88009028e07141bc8367007e01a412887e30b9a1f842dd87df06ea17240fa90510c7259ec0d441f583ea18940a380092afe0dd41b78325120e4dca0fac147001255fc1ba836f064a241c2e685c30fbe202c3a69642838b01c403485cd0b76172433d8ca1136a1d642678ebb0aca07c408189c50281051e00480690b9a170c1b785bb06ea17240a3867b25a632844da8759099e3aec2b281f1064607d42cd80752669051e004836f06ea051c0fa81f10645051e0a3806f012601140249532828f170c2e48595001201a42e685bb028e469c0e286250311051e1bc8367007e00240348251008a051c04941c5848e20f20dfc7590e19051e00e82470fc617343f085bb0fbe17240a381a9802e564c2ae86691d76193435a870d1b4a202a0a3c0090b9a0d9c2e183752cf6414427f40698b9a170c1b78375008607c4049807500e201bc1918069028e05bca208188828f396c6f5814f1ba101a62e192d303ea4b6201cce41007e002401c820d1b3208ec0348eb10b063a9a034ce5d1b3201a421081f91cb901a66cc8e8d00c200fc7038e790b32198c0a98dd500d241846d74069807e381c3ef80691b5a3a6a034cfe92486378a01cc009007207a401f8e071cba387c9148013008a01246ea8e7908c221ac43a8069028e386475c925700da01947468dbb12963a9a034ce1f06de0dd417683252516241c7464039807e381c0048e5d06ce0dbc1ba8def00720af417182e10ab639e40f4866300820c8c70f8069035621ac43a925712163ae416d8e8c807300fc70380091cba00e416182c11d6e37542aa8ea6807300240f48def1cba0dbc3ef83750646387c1778ca9194e3a9c1f28623193e5af46514009807200220cac093008a05e201cc3e30c4a1f12004c03f06f6002432b865113f637ec45e8e0a8013002413989f105b20dec01c81a905da00fc0ca81bf122624448ed922f07c6090c0e28e10848700fc16d87c10ad2494470181c5806618a20dfc6830fbe1ac439c880d07c25bda0cac37b04e6277416c81a90d06108c01f87df032a244c3588739101a0f841054195848607141bd827303521a0c0ca81bf2615090e16c80390f5a2ad20e2c7a7007106fe13989dd05b200e40d482f505f2108c197803f0fae1f7c3d68d4904160f8468d8387079622ac0df8c33052231fc10c889e837f085c44f403980120dec16c827313e200fc3ef80391c92383471183e10d06017c0e48875101a244439c8de0807300241bd82d9007e1f7c33e81bf00be072401c88751bf6159c48883e10e7e363c406875f1c1506fe13981a98486387201cc67d039221d448887df1bc21ce439f886d1c710026211837b05b209cc4f8803f0fae360c6c88d7f1b3e35f4341873f0cae37843138913122236348ed8875123621e46bb807b0072029425e800100d206ac4808d7b120e368c00481a9038900261c48009032a06fc17c82a90b1a1d6c392458d8d8a1b0c3ab44bd807e35f43418de11226476c01c807b0cae16340d4c25d24d500e601f8d7d0fc617342dd87df1aea00e40d489011b3a089c3af86170e19108e1bd82d904e627c425e81ff007e385471c8dfb1c9236dc211865710f3099c032858c897b07fc037803f1c2a38e46fd86830846378404989130092010c8d68e31256636aa1bdc9dd04863a9a16cc9dd05b2390412189f685b3277416c837b1c790b6616c81ff097a154443c844d088e362243cc8791b2112f625e8c61089a246216cce3913d6111c16c8e311ca215443e48e4c93e327c43ef83e10eaa20324fdc03f0cae194c70749f79d4e0dee0ff8d95089a3a5a139c37b13e21d5413949f1848638f21bdc9dd06f6079cb7b8e4086f727740f39373007e37ec0c98e491c8219f432b89f1033a1f7c0fd81ed1bc2360c48991db06f600cc0d58e310ce619bc7268e450ed21b0c6a28aa92b910dee01f8dfb06f637824f8c1e71c8238e422681ed1b0527ae7208e39088238d24f3c5bb0b924d8a4f0c74b2859277612182011c79276603a92e4939f012491449c58fc20dbc1ba832506461a4c98d49b5807e1f841b387df06ea280cac949a58c621ef24cfd45702d9266619e8f3c930b14cc2ce855c92db05e42af8561009e19cc25c841692d315649b248c1a3e620d68a7947c8ea3145490a4649802e095c12980972395191621893448c7f0dc41b182e08c2f1c4433784cc8a83005c33889a887e7005c41a805687e3004c95143ef8eea578a16fc2df07de3d8424f8f5a87df128c25290ee85bf44547b484a121f10b360c9866300824e9a13ac38524f9005e00b8616817314542a040178c12005c0c740258a2a184a00fc3851cd9005e05c82cd1ef2007c1f882df1332005c05c82cd07e60fbc2f880c72146134428089a50e120ef44cf85d71bca5b644b6401f8172) (ReplayFast.packedGroup 6 0x55cc5e54183aa0a2fbc19d8182899714bc2658d0113a355cc68744cbaa0a35a43d89210860b0c143f78b9b2a0a2d8a182cb1b28962c3a16bc2d3014a0f0410d839526fa04a48c6946f100a202489782f9023a12c41f080c1018a479ca328b93162e1e0c36a87ee85a7086c8be4283823a2dda046c21b02520e541e0808d05a6597c1be408d843602340d69144811b012c09483c128de086c1f083950daa1b24053937d011a132433792b914c502361e081290daa029c10d8395231a012ca3783e10e9602343128a5710150236141821b07820c1438392b9050a199409486d5014e45ac16b824f009645c40e780930872417c30e8985000a0234853428382de0a0a182c3c102521b54053916b072a4634025875a82530e541ba803f05c20f041bc812904a205bcac182e3102219b4087878300121f8c3f087df0aaa156c09083e114be09cc4058625060a132ca3494e51609132ea7289d0860b07ec446869108fd04a61ca8375007e0b8408782e30f061f8c1bc85cd0fc21f7c1e08305030a188c3128809229629a4094855b02424ec4532814709960b7c5d244cba8d231445978c3b2ba62154a5d4305872a0dd401f82e105c61f8c1bc85cd0fc216ec3ef83c12d4605bc0f480cf05160a1413983050ce6132c3a9880a94d30e541ba803f2cc929960f483e114c709cc1424a5f807e0de440882510e960f8200cc019001e032a52bc1ad043654c48be93330e0a1fc48f3875a94a3181c2128578949721648b44a35a8a605fa515c5e1080e46bc2d185c70abd288e2fd85d915d528562ee80af1b6528363849292940f0eb4b194a03875e513416a49ff84464de21fcc3f9049a063a4abc5110c2509363118d0d12ae33fc0a281350499255e4ab8d0b0bce27fc6528127117a4c324ffc3f919c60e0430186230a6627eeadf89f79d3a22aa4d4c6032c5d255e1fc8ce3070e0ebc3118343079a511c4558cff0a66180c74e8d0c929752f427c812d0e2e4a721fcc15f030a0f641f28d0516c2255c60d89f718ce34341de89a90c2623dc8a695d31bda0de467f83f9129526a628589a919ed255e6868b61030a3414ab989fb12ae33fa4fdc3bd1b7a4fd438b80d501b612c463349a9891e0ef42fd85010a2233b44d481811bda035467f8607084a4a5a4d4c86712be4f2438b89a893ef17ec1dc8ec101b60b5410a8cf710ca453444588f704da184c38b85010a2233b424789a9aa0626a24f8c0c71e6d27ae2ec8e2093cf169c0c049dd8bf60b524e2c387271a0f3a4dac3a70be604949fc49a99a1a55cc67f49578bae342c3ef85d9179a057c2ea894b90de33da48cc4252d25150610d82852316150412846dd843602ec07193c487f715ac22943f98bf217545b0850b0c2223e446b88f72292453424d86090fb629a453283bd02fe516c9e48e4b01ae036448c812d025e035438b87a30d0a306c9a28881016210942458ced114612a425683fb07f21dc436e93a692370e1476c801e9233516ca3e90e72791244638b84b084c742840bf424d9a1a15a43e087ab202d017e42b915522d245d43f540338066017c13181c8847f08fc126837c85e70bcc17790809217498494d4901812e012c00b48bd8f3a53d4ac348b980de4cd2446c6c90d3607ea43cd6d5069e237a436c3872ccd209e30087a68faf21544a3880e899b177c6d987d71b41102e20580c30999203e6d894550faf02943e2c6d51b511e9e1de914d2292516c3ff80d50e2e38ca3cdd1651d95019e3019062802f005c033475b802e38223abc0172cd11cee00b95d88e4b005ca4346d3802e1b4a341c0172ce919ee00b941c8cc7005cb254657802e5172326c0172c6918a600b95268c4f005ca9a4617802e48022ccc0171119163600b919e897b005c96b4461802e506a211c0172041108600b943487c3005c6e143d3802e26a2182c01706090dee00b93a485f3005c87f42f5802e506216cc0170f350b0e00b91b68583005c92c4273802e492a121c017243107ee00b864c8057005c01541c5809201d422e843710de105a01cc0ed247d00b65008a111c76289a004c1c5005a00e43538009007e4c1410441f78bae17e441341e9809647ba0e2c1c500721a9c004803f042201cc0e28009007200b40f493351b9907a60fb88b8838b002401c802d0fbe07142e685c31b5a07a43aa84f483d3188c39d41c5838a0dd4758858106de1a8ca11832723621f7c12186a31d6202041ba836f2846160419391b10d4e09cc0ce81fb03d219bc01f85bb0b92084499a856483d31f7c0f4427386ea3ac42c0836f0d46508c19391b1033a07ec3ef866d038a07a60f48243852e0a6440641e986f20dbc8e38769194107161ba8eb10b020dbc3519423064e46c43988ca08357040c994402d805a00e40048e5b038a5ba44838deb02a206ac6ca41c58fc2170c2e489572dd106ae0f48e3c805b00e43538009007e083401c803f0b9a170c2dd87df0b92021416082730ebe1d9c14f82d905860354037933520b2469c267802d1b4e159c70584a3287234cc61483d317b100b616082730586002401c82d900de4cd482c8e1d0d061ce432b8de11226476c2dd85cd0ece1d7c267803f06ea0d9c17082f5005a06ac12181c485eb16ec2e489e70abd0b0e16082c304e50b663b38dcf00924d34161c5c30ece1d54b534273801200fc13980388583))) (q (ReplayFast.packedGroup 6 0x3cf44df494194c6186c4f648f1a2ae250408b88f092833cf451c48f1833a066c30d88f102ba0214105894110ae2a3a4a0d1570c8218e4745916902ce2ae456e80a51456200c36048f190a222bca1247c38292051c4bb452f8342066c9c1426587020e0c4ed4149828e09940a48127030d0bee0568166829309940d0819b02920e843ce82e884f71f444a083d0829305240a38641002a192c01182fb13f229ac13d81910192272c0568f4b0b3a1f0c56e87b11ea109ee3c6832f0a5e052417d8a6b13f209ec457882904ca051c0ce8015003a06840cd8023073e4c3417480cd0f061f443ea87b10d4e2b7410585330126548c2d1818e85f714bc1c3826502921e3419781a103360bec4ef927307a2295445588ad115e452442b91551052481c4d5839f05d21e0ca5c87e90faa175c36a8a670d4e047429487690e2e4f2453742fb8a5e0e1c93e88ad22aa22ac8a682650342066c17d839f05d21e0ca5c87b78b4e486a17dc52f070e49f44578851115a455442b83ab0f1a0cbc0a3819d002a00740cd8023032203243db93af240e26dc51580931362082c04594ed0d4e0bec77347b7802a008c06489a71b42285436a8da913d11c361cf96c28a830024437452f8292051c526944b152909960a4878d028e0d320a4cae90f1a051c31c819d033e192c1a3814913c628b43db88f109962a443d0878b04ca2804143870d033e06840cd8e4d0a5e1502386c6470c724eea132c7d909960e2457486470c7206740cf81a10336085483f903f1c9a0df40ba817115fa15047e092270e1a1d2c15f89472196099444f48f186de0c3418791fd031e2a54311957314ea2a123dbc147145a278c00a8027004603244d6812b015a045c79641498f1a0d1c0a4454195fa431a297c17506f905260a38187065e18e400e864b004614bc26581490f420ebc1e488ab0f6e29942a080e713ae21ee06d8f908f6f051c0c384cb02922ba431c864b0f420ebc1e488ab229a063c00a80230f6e05bc0668175231a172431188368f6f1edc52291dd24e628e4519851b091e21bc90e80088f6f0ebc0cd868d15322c12346c78b15fa3afa297c147031e0cbc00e802307520c3418783c30a5e38bc07388ab115a45348a4868d1f26036c7258a268d1b007401183c301ce00543468a271c764f2450887171c664d140668a0b084a02c40498a0501163b1a346c01d00460f0c07383a905da0674a3e8a4723ba036c4e48db51f1204c4afc868d03921dcc43d88f10f6d29d69fb906c85f70bec581478dacb2571c0a3819f174a303c53a86bf08fa11a423d8c0b0676293455e87a30f1a375c06a913915291e360a38a8d13c6280410a89770f1a2a5255ec19d003a008c1948abd1596039c4854c0f8686302eb2c95c7002a0074049847d212d2e96b2c8015003a4b3258bc5f31f992c0e1e689410fa52bceaa4801e95df427c81782c71f752bae0a78fae85e70bec179907895b71e741714ab787221b8c28788de9393289c00e802301ce27244d0414787b2051a1b6c5e906de0db429989850c060d52293c78b146506fe2939324828f2bac0048ab7037e051c2e187df0b922bbc56d85d70f16291c2fc95730c1e28e447b859f1d392bbe0a386390c962bac3ef87a11c992ade57581bf0fbe2c1457780092ae64a7c56e41bf828e2bac00486390c961f7c3d085bb0b92168c55b8560828f2c0c57583670fbe191c31c81a103360d2c17182e1037e1e0c087812715e6051c4fc9469134d2c263d68a6a96070d2cae34aeb87ba2baa533ca6b0dc6299a57ecf4f045a40fa579c01500460322575c19f03420df4574c015003a008c0af80c900ad2b860cf81a1072e519cb43837c95b728ec3c58aee95ab1c241d2946695a3191c31c819f0336563c385825889770e5c00a819f0336008c15084bb28cd2b2e00e802702852b1e38594668b5747842d54abd833a06849264ab7802a009c0c2812a901f215c8aa880e955f05940c34aab8012478a551c00920d90ede1db94cd29812a76a91816f24392a6630083af067a0e040ce819f2c1655f450188ab14d62884549c3c3277d2a3e45694248997057c3ef83a7231911860af87df074e1184265918c950348a41944a739156169c98c4a6d81160572534c601140529964ed878b13f1298e4ed8117134d11860af846094bf4efc4554a57957229f471d8acc8fdf45441e84541833a067c9df89fc8a5f0f0c4fe89d701b65682265c3c3054911861df839923190f4e1e1821b0516057c1d1837d056a0adc2a080bb018200aa169c1cd23e906e605880af1759060e5ca87ad16bd04a6b6f8b27165a1b84597408d82520e541b9808d273d04a609483c104360e548c6916b05a6060c0dc4305860a3b7480081531f550c161828ed502a23f0a182c14f029a3bf20c1c3c1011a0b4c10d812903061824182946f07c203047bc4305849e0b9c33687f10d921d2c6b9870a85af0a2c1e9828483070b4c046818305ae093ca4842d7ab0e060e16983c1025245ac1ca918d0436060c0dcd145037201343ad418385a60f0410d839502520234a37824f05ce19b40c180bf018a1bdc33d83e108c25374b6e4183811a0b4c12782e70cda1e0c36a82d7014a0f04094916b054e45bc10d946f0e1618ec3648de907c20354060952d009e45c43b28305023a1874311940f0abe132c3f78183179e) (q (ReplayFast.packedGroup 6 0x6468a4914d0c0206440bf43d78a2a5b5a12cc12d2ac109360cf819b074609620c8d3931c950076016801d07ae25dc7d9898f13421d444018994803b00741ef84cb030d03263019596803b2a4c016824d0996258c00a802312de0f6c1d283a112ee259c06483d1115a215c74589810322190431c8015003a009c0958a2b140925be0d0819b15b600b44b78a930fbe46342658015004e2acc0958dc6956700b4265896307162a4c0cd8dfd049a26541638e6507ca1fc46cb8977000e268472b86010e7a1312549c02d15260f944bb4a93865e00b40d0819b078e2aca126c4cb005a0a64151829f049a259c549832f05320a8c265824d005a0a7c4b38a930342066c559cab307422b6a559c977067a25ba549c02d12ee25ac1d684cb12c639ecad98980951f06c4a984a8b839e039414448dfa5261b5446f4a89841e011c104406386360c541be400d80c602540064a85856a4f3253ac86f1d6100e6221803894e714d48f14a6f852a462a535c3a72709092e125823d261d299e30f84770b49155e13385572552100a532c3af236629ccb5d4a639f8a053477f4a5b8c123fba52bc5fd2d550b2e1c082ca837f17a40df423f807e08fa205c5f1081522f62f588bc93330e044cc485b888e216a52ac3692b45293e06a8f28930b1d24b1440678b3a019a2fac3bf0be906ae2f089848097012c0d545ef8bde5ac2210c66725090dae1b5842090230fe45e6436786ce2042526c03f1bf50b2e1d582ca8b33181c2cc46d38b1a1b4a198c381066128ee1da95fa94731994af74a278676412a50ac2b32a8510861bc84209423101c9b249f7856e1e024f6c53313bf167c48c49db8fbe583a4e5d29f0a81272629b855e92e7086caf843c5874a0f1247ac7df11e924b60578ba2921702940638ba313592416a0a8a2c8cf719eca12478f868e28423abcae1028d1d461a1944b12e60f0c4b586ff920a4f2a1e2c6ff28cd093600a80230192563c14f8ad4805b00b43ef83c5074a09348c6942b07ca2b82126c3d904991c7e51d8a89142a2bd2230c3810ea10f1600a8023078a0324265824d07ae051a22dc1b302390f16126802d13b60f5c2658188861f14cc496430b8716245a126c18f005b200c4e489ed099600b41e1830b049a512c57f430b804e00741e181410c9619043df834307520f4445588af229a2144185830f061a0f4445888d1115645248a693c92b42530438b80d5149e4d1428986af01160c7e20c8452861f55cca258a5a861b1684895430b8c9619043df8a6f026649240bd8ae501aa53b455985a10a3e09ee212890a8293188c95e402d939200b43c1834302921e8c13d414993920f1c4f684cb07520d0c1e2819d02920ca409683d111564534185943b144d0c2e1e888ab229a04b4ac441498c0a05242d1859d25a505264f684cb13920f1c1e2830d257a27241e389ed099600b41e286470c821cdc0a487f113920f1c19783d1115645344f684cb07520e9c0cf819b04b2519c31280c704021e3c52b850d24ed05264f68461029100b64e483c713da132c1d483a702be17943ef87f70daa1c7c15287090492189430c862302f20f14016830f063e0cbc4e583d113be22ac458914d10560c2c3c7850d0e861c8495f8ae486170e9c2f2830b13090c7e32386410c72067432583291596261422d8066861f191c32086390c961ef4187831f130a4b2422dc757038a116cb37471f8e3e272431286190c4627dc0164a33868656824fbc0db1f1d00b638f83c70c8e190439b8a27005a0d0c1e8901f13ed28561c08a689393201c40189ed09962a541d4944b13920f0c5264a11a8962932502c6c1012659ba4f6c807030d27a61d7949493bf06740cf8a3314fa2b3456183812b7e0ebca6a88ab1526282a4edc19f03360e6c128814693970d1c1e249c9940225dc54694d5152926fe4ee89b781b6460a4d8c0db0fdd26ae0999000934f0e142ee816a8f1f37b456b47898f1e1e2431749898342066c1ce82e0928317641c2921291e322b43c18857134d1f0e3c189408f6f2c145848e4a85a70d1c169478d85c639a4170468d8f56450a33dc8ab229a45240b84549870e0cfc54588b68a5f46a4b5644cd8bf6486a1e4c7b10fa105c6a2d95652791052e0a4878d02e20d1c4b98967028e25dc0a587830792266c76588ab115a45348aa87b7267d0f260b8879d029505c60a4814702961e3431c864b02e20f243d0834d09960e9c2f9830f061a05e44d0818f0aaa1524ab989890c0616521e4c015004603344bb896707060cbc31c864b0f42132c1d489a1031e0f240c5c827115505c60a3818682971f0c0a4878d028e052c0c5834d02e2063a1b6c60723c509962fd882482e309941d7832f02e23cf44c4417192de259c2f6819b22ae2614301859d02de05c4185868d13350c2e0af819f0fbe132c2ac830b2c89062e0a5839f0a5d052e3e1878d065e051c3238639002a067c00e81a10336008c0c588f1068e17840a587df07424c8c17486d51006043c053870f0c3619ec1b68a5b28962b920a5c7c30f1a0cbc5d58f3d284a22ac45688af229a215c428814b099a26ac52d89a7a2d225060879156899b1f0c1d7878d065e04cc4a089ed137e39ec2668ab89283455c0878158829729ac4e58add2436455c2d3814a91e31f0c1328027002a04ac0a3818b0f1a0cbc8ab894111e2) (ReplayFast.packedGroup 6 0x1e8c096830d150d243e4d785e70b46176c53f898928c2251cb0a8a868ba7174c2d1899b121e061a4cdc3af0fb20fb41f588a3114222ac4308977133605fa487c5db0bce0ebc2e985a3121e219c0bf8ded025a266c4bb88ab22920324a3087a715cd266e1f383e902a23f3c7e5845d1dad243e459886c8ba7252c3ec85a3021e174c487896710c2455434f85db13120e1c1d7898f868628d24c4c9af131e29fc29284072a46031c2b185c713ca1e0ca28839128f1243e2e9894b030a274c475c7d92b124a74ab988610e2e1a7c47585db0b3226e22e9c94b0b4605340a7890f07c6168c0a6814f026a04b408789890ba62a5c543860322ae14cc95e87831d3a1e8c49c87d08ba71f642d183ed07d60e1ca1288ab2292228c2e985db01920f9c1f49461080e548c4e090eb1e1214dc05e80c3132b01d400e4989829e04d4096810f0fb2168c4c4869f0bb6263c1c394251156168c8a48a2b01932b3c55d80c92745263e5158a7e9313053c09a812d12b222b44bb8a97150e03247254977870e50924a5c7d90b460fb41f585df0726228c45088551156251c4309169209a1fac90d810f0f06252c4b38135029e50948ab8a8692cf56240bf83af152d252e087894b2b1229241728a70929705340a783e3121f0f9c1f490d921a6117477f490587da0fac2ff88a111ca1eda480c39307ce2c044d1850d015e3ec22d9c3ed07d616cc434885d030203ac0b648eb884a2702446c6e128a91fe637087f890f710944a5456d8ada23acb5747c7830a27023dbc3ed07d204d42b7478f872a493a3bdc29f03621aec10847678f061f523adc11d17251d5e34a84f88ea3086c1b082b504a629bc026801c8e7717b401685648e3f59346aa46d3815e26dc16a4435891e0e9c2f789b502be17ac3ef85d114e609344ff853700460674ab6950f086a00720f9c5db03e51a7e1f583ed11411a0e3d388aa8caf146c8b9456d8b52169c3d5856c8c9b0e0408b94aa8c9717a4a349161021e2544a3193668c9301ec8b146478bca1fda320c86f1d7518e61488dd68c530f0c14b834927b508ae1ab822b133d189e2ea81f28c2f0a4c1f1808c85070a0c65c45bba9a229aa1efc6e107bd1666302851b2685163628a940082471b2409145278cda1b2c0114015802a2402265c01511190f4e00a83d2897b005432444bb802a1a7a00bc015002d0f5600a875a878b00543e3437b802a1cea19ac0150da50be600a868285eb005432b42d9802a1932161c0151bb1093600a86288487005431341fb802a185a0d0c0150b31067e00a858c833b005425e419b802a0dea0a5c01505f1051e00a82f48257005416c402d802a0b0a015c015121d009e00a8242804700540fd401d8056005600a8189003a066c0cf814b07460944a338015004627f43ac93532b8d008e00a802d0996263c1ec8fb2802b00740a5819f0342005401683c5074a519c36a80a711ea201c4bb89950ea2268200ac01d0296051c00a81850975005631c864b00461e8400e814b0c8e19040ce8a91145a24141a08e4d213e0d3400a876712ee0f0c500961b10f5005600e8015004e275c09581171f8106760118147003a052c97183a3049a519c36a8335033a2c1219ac33522ca259a19ad6092466176c293419d93362a645224023828e00740a5819f0342066c8a2839d0daa1c040ce832f068e008c1748783066a0f4445588ad2292455491987b6866b0d2c3c78a94804700740a581470336067c8a2870122fa008c98b419d833e00740a5917d00464c5c4c44147803a052c31c819d002a009c325819b028e27f419a82070e3e1e840958187072e0f54a338ad10eae16ec3bd471f833a066c00e8335040e052c0a389fd25c61c7a19ac01d0296051c4fe92e3066a26b438fc34b0e3d27f600e86470c720e8c0638ac6935b18e432587a1003a051c19a814b002a009c01180cb25c604ac2f1871f072e0f54a3387570ef713243bd4147803a052c0cf819b028d0cd600e814b0c8218e40ce819f03360824360847d08ea11a423d8335028f051c12883a3030d0cd631c801d0336052c323819f066a26b4ac7870b20b526b631c864b0f4200740a58015004e031cb6643358c8218e400e814b0c8e192c4c4816f25c61c7c046961b0669242e1dd915c920b1e2c516471f92ee00b44d68905151a25dc0168a91135a00740cf819b0e3e56548be914514fa1b544854905920a2a420a3c01d033e066c998814693f3486c8a7913e93c71c3c53543358c8e190419a49d7a5c626b24c0c0fd006e00321efc5db1389007600e829907bd25be37488c292d717ec1eb496787a24b4419e8a46803b0f9400e880c8e3f4b8c4d689e3151a25dc9028a9087bf0f7c14e801d0e3e20324b1d13f026651623b3c15f0746463238fc29f07bd09360638701049916f63118e9c8b7716ec2de918c87bf0f947d9801d07be266c4b3897712d6263c8f988ab115a45549d78981104e26821efc2a5003a0054011875507be1d9c06689631432047438f49638c9618e432386412c3638ca1efc9e313f20f7c4fe4767854a1d9c3af8755003a4c0c4b1864b0c72191c320961b0bce18644b78a01144249cc9958a0a92df25bc5488b052c9e29a24b7d3cf12de23044a18acc92df4cac53e4963a5c625dc54889e3140226b49038855229a51f454a43df9182275a1edc78b24b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c20393fa91b324742cd44518016114457b48d38b3e4a6a43dcb170be653d453547c7824e22f458b445190f6175456787c70ada11444ed8b0690f71f1c4d183e707d217ec3e1860f11fa2344b1b8ab5084a167c74348698b3e15823e3c02515cd1146228800b15ed1f0e1f683eb0bf640b22b6c0251382002c4e183e707d215b42ea85d7137227343ef8965135a167c4d985b38a2258dc30988cf11f515b600589c313a617e43ed83ed07d640b2228c5fb08a114be00585d70bb62afa228c3eb07da1f642eb88a111f220920c8c1cd0321009609a8024889f175c29788b686b3002c0c74025889e0fa41f685f70ade239c47d88ed10d205fc1ac87c30bae56244b38b07100a268c0128b00889f002cab98af6819328f4005811d1321002e005844f01920fb41f48ae7156a268c2ff81350ade23a447688d110d226a40be92bf0a0e144c06a8a29159e2c0430295768017113c2b683ed07d2114454385fd077a04d40058dec88a30ef44728451089e1f1a228c8eb089e15b454380c915421f6c30083bd1316022c228880715bd11461f383ed07d20fac2ef8393114216cc4668450889f167422747f98866024a253c0db1b35113e227856d13ca29fc2b680c914ee129c2838978894f15b44bc856d019229dc04589b4889f061443d890f089e032425387f911b2234c4038aac91b3201c4ce48d38bba0f9c1f580af11b212a2253c90f089e03244d98965135e234c1f383eb0bb6129c46cc8d9119e26a2487c44f01922684487850710122aa2487c44f019226844048996889f113c43dc87b0fb620244038afb01922aa40c28625132e271c30083bd0116177c1c985b3121d113e22789e5819200244d6444f830a201c06483e707d22a6c56489b90d5e174c4c188cd0a26113a4dbc7a3029126be37088d3900e273243dc80916011f0e1f683e910f5174e8aa885722d21f0c8b0456d819200242e988d31536178c1e3856d135e2a824d6c9fb10dd0526301814891a70ebc2e9860511a626b456289e510062b3c56488e5157614cc74e886d915621b24d6c3c70bc6032400489ad135f123ca27906c935b26dc1d783c7030e4a244d691b31156209c4d749b7819200244db49fb82c2058c1f383e91d0a39cc2198413003926de24785e311a618141e3818702be15b42e8853315b125f641387d691a7188c2e980c911a626dc4c148d3a5fe234c2b68965019200240af897c91a71abc1f383e90a26234a4f2c5d30b3a27924f7c79d20ad27962b68aba8017002c2b749d782be15024dbc08b0a2626d6312890f87ce0fa44874989801217424bec86f1315243e78a910326ee43ba482c4170355174e48785d3120a200c58049058ba625f4487849b01920ec448288e515b214cc4c495871482180c4cfc38113f526263f881ab1dd6455a482c8030ba717844be890f093603244db8989160e1f642ed838706862414a128ae7115a14cc2e9915513a622dcb4d8a48931303243ed899f13122ab24cfc97d0c0a26d44cf85331d3a232c4ce8507135126de5808afb136b1f6c4c4c601068626224bec97d0b3a26be2b68ae6935b15b44f749a987ce0fa40458450933f15b456f497d8c021f6c2ce856d068626244be8ade93130fb41f585db27aa25da4bec56d121e200c56c490f8192243c2ce83e707d215b455085051369243e4d6890f019226841f383e912fa262430185330d5e267a487c3c706863804ad088ab1352243a4d6c9ad135e0f9c1f489b58d5e234e1a1844f2a42234a4d7c0c9156926b606489a18a0a14344be47f987ce0fac3fc499f889e3a74465499b881e503a4a5c20103fe1222472c3ed07d217f43d594b5269d192e203864b0f064904b6786d51c5a487243dc69f11ca15ba2bcc7830fda1b54920430f90ae547a064c0c9061e15e44038a968af30c3c2d185790ada2b9c212856d15ce18141d7834307a222ac8a6817b025a4b222bcc30f0192168c4018b011346181428f83e707d203542bc89d3068615b41e88ae711621094528827b105613dc27c8acf092a1c5c34c850d21d21d0c01586d514d515e618789a301b628a406a80c90b46179430283af0a3e5254567848f0af238cc2138733080e5144013870325e2132a187c94b0a3e1f6c2d1887b061e262a4c7c343003d2626475898a929718043ed80c90b46147c403887b121e0c3c54383430fdd243e30083bd01aa036c4758a13150e512c7008a5d115645348a4817f0ffe2406725812d11e31c5c3d195b091d71f6c18740c981922c1c3ed88eb061e2b7a475c62501922c1c2d1887b8c020ef43f4c87b01aa060489c88670f46257ca8e851f084a1ede98495028adb17fc8ee886311ce1eda064c5a30192169c30085ff15ce147c2b689d30ba6240456784072a221e0c32545d38726202454b83af068654fc47889768adb061454b834312ee22b48aa94b9116e1e0c524830d824e455a064c0c9030a252c18689d2861f0fa42b68904861b168c4759573025a2704301830e8193174c0c3830d075e0e1c4c7816f0c4a1f643f4869f0bb604b409a834312ee22ac8a485a30bce284406447e9915a21b2186c94b135e2a5c3ec830d22aa1a7c2ed812714fe28bc1c687e92ae62a1a3f4c40703561e0c0b787e90daa4a52186c3bd0619174e4a587d907da0fac2e98a97077a243c450830d92b22184725817f1bda) (ReplayFast.packedGroup 6 0x2c549448b7f0bb65824a5c86590c5e22dc447423180164584a2a83e10cb25572115c1a5171e08ac58a9289030a2dfc5c485db0c02183c2a088f922222d32115c11516762e3c30083bd072608c48a6914928b61ffc130822b05ee2d72118c1a505420e5c5c7860110aa23dc4a38db122d223548b09455014a043c5a687830daa1f0c9e18256845708ac3e188ea834b2e3c08a8b3b0c020ef459485b316d646cc455914d2292516c3ff93cb01aa1c5c5c588b3171a06944018b88834b2e3c08a8b3b165208542d98b6b07060ef43ed91b31156227c17b88ad11064534ac4810128b6037c06e860122921ffc3fe86850ee61c8c9e58b8b01aa1c5c4598b8d034a1edc2f98267074e0cfc44b815f04622dfc2ea921284631f7c247851d0dfa5544ad98f7f09f206fc3c180a50ab6154453a835b057e3ee20d2c00b130e0ab440f882111c20694118822f0dd60294ad98b7e916746cc4569155275e2dfc71996bd17111ede8d988b311ba2c545038b7f1c6627ac5c445b3822a2cec5948215171e0ef42d98b8b27961c844ac895d253a222c096826b037a21a459d8b8f16521f6c1df8ec5169a57e415383e3064516ce2d9869f900a2e322d9cb29022a2cec5c7869f17161b8c9e5895922aa51546ee85b316291a7e3db8b4d171e2ca4476869f16291ede5c7890f0f6d0bde1de87db229a452417b889e921f2e3c3e18b2911da2c540c28b890bae180415783bf1db623dc30748ed8722045459d8215171e0ef43ed8a4316fe23b48a69149113e0bdc1538b5d077e0d2476d48ed90aa251c6d8906b28a923ae1ca82af1c8e15b2474c2c127892356acc8b15251206145bf8b890bb6183a434c13316b91e9e0c2880a8d3f06145c485d70d3d1e26157834729111ba610d83c322de53949be836703b2066a341cf79171108aea0a8b4c822b2e3c30083bd04562d3408a8b6b07020f3c455914d22925624a2d87fd0ffe04b406a87a30e2e1eb4ad88b5c85ff086c1488a0c822b04541158b8f0dd220145c582ff100e1e245c442ff87ca2d34594838907820bfc34147898782180410d8293141a574c5bf88f71d1d1ba608a85b304562e343748b8e8edf047ca9146e98bae2d3434fc8b722aa1a7a174c3c10436046eae99178822b002c1158b4d04ba2e3c1de8987162a0e2c7bc8b8905d22dac1e788ab115a453442b958928b6209c5bf85dd134e5a5408a811b00190f86005838b079e22b442b85df24b627146d891690d860254ad2878885d33de45c48b1504562d34a0a8807171908ae5c78601077a08ac0af839f0dd22e242f383e1171a1f7ca258b5d07860abc8b792eb06fa2ca41098221030a2dac7008343070622ac45695a1098a28d48a4888301aa1c5c09687fd0f46463c0ec81d705f204ac17a86d505d2068c9d643e18c020ef40c28b6b25a20e1c0fa88ab115a2d748a6914922aa0f0c15795890ffa1ffc09687a30e2e0cb40eb930d056205745bf93af243e2ca45c5821b052a397c1f046e9971e18240c7944b0d0756bc5ae422b971e18041de8b1510d22ca47bc8b8904562e344038b6b2c6646cc3418b7e845721a459482bd0c02261c5218b7f04562dac4048b8b11e61e9c4a3422b8016177c1c78601077a1f6c8d989c524b622ac37486db045645348a4889f2b121ff43ff810105ee1dbc342955c8a830ef4a0396551bbe15045ae4869801609741de898710d22dac1c283cf115622b48a688572b12516c46a88e91712209c5bf89a7016603f400648e9801626048a048d59b625a545c685dd13de2dfa434c293011a1f0e1a287b7a8962d7234fcb4d282a2c5445688f92ba209945b585b3830a2e222b6c86112b2392cac485418f4604b401440258a32192a005c02502ca002c0c4452f8a66584225cc48f253112a629c89f488a30eb4a4a43ed92da17421f5c51928a100562998a51091e548c00a921c832346cc0c888aa87d310943ff87fd0e2e1e8c3db415d817a030c00e40c98cce1994535402588a203240ae802487cf17b4299886886b314cc469415d8fb6175c3e1402588a203242b6802502ba2b7c1ac8abb131617e41f383e9091e0fac56c851529e6184c50988f711fa10d48a6914911a216fcac4945b2436392c9e49637025a035452e87a30e2e2a848c7956d0a32101ca2881d70fe21cea1f5c00b13e5057622880c90ada05740af954b06b2260c1f383e9253e16cc54d43598fb617543e1415d8ada1144064815f02ba272c564415d88a203242fc87db07da0fac2ea88a311ee1834285899c819311442b6802500162b4c0ae8341019105761ac800b1322047451e815d147629820aec00b02ba264430087db09521a7c430947d2b5e286a254c00b0bda2644299815f0952503c2b28aa50a8214cc005852f157e2bc428387df1352181c83684951196009c8a687bb08625624096859a8953002c2f6839902f214cc0af804f0952158433984b90a5e105c57887df20da125494d87bb004d12e6a308540895317b40af800b0b3e154443d8af10a5e12e4551415d8016057c08788eb13221f6c300869f10c2516c1f583ed114621340ae88d500160f9c47480e901da12a455f48eb8016043c3008127147a0ccc53085ed02be0f9c1f488e90a5e2bc43ef860720da125c016813f08664b242a983e3219d23a6005954b10162396437848f0a3a1f8400481bf028e)) (q (ReplayFast.packedGroup 6 0x694404806889a313446818c91076a49fa1adc6e129c10c3e16a921b18c501a606e8531061e1ba4ace87732896505442b885d12a65154034856d06b6481467f430f81ba14c434f872328fa53cc430830f1a991c8e06e85310dd3359caca8d508d3f3234aca8c808a6306944048beb01ba2fbca798bb5289656bc5e544af87ca3d3224ec08b2bfd106e07d8186859b022ca9e42338a4a168c32540fb834a061407d42178116144c357884b01f1069ea2d88bb01e503fe8c1945a81f7069440680fb01fe14a43029577091e069c205819d0b4614dc54e41a78c0a55dc39880e5091e14a42f3815f0012174429b883b02ba104c8e640ff834a203407d8c6f2512308c10a80dd0722123c30280db0a52179c6948601104e242c4a38717121a250c98686d52be632ba07dc80d034a03ec00580dd0a4634a43008d1d0bb61f64302873101fe308c9d786ed0162251c4a7914d2292221446d958928b64f24725812f0262035406b868509f6122c25788a3046624fc3b88217059903fe6948d1d0bb6057c1d1829504361a7c4a388b7289632bc3748ce081f706944068d1d0a46002c06e8c6f279e308c06d85db15061f64694860128fa512c89c886110ce33843d287a922aa257c45b93c9195e1c5c39181a70a0e344c43487e70dce127447088ef1142231c20d85311cbe4c3409380fb025e03fc05d801d085213e44998fa890d318143c185a3261a049ca6d890c834f002c65782af279e308c2ed8a83068e06b482385670f061f9c37381a69077407c29b819c903f386c066926925e51f0e69280dd18de53cc69447b7852a25ca3c6c0c709711dce903951f18691d46a0a8ccc8dfb101c2d294da8a9b2fac2a68cfe8dd714542858d4c834b06940c746db84360a54ae945798af21faa34fd14d2ba653041e18ce08cbf002c1c888f711f245248aa865f27911a0e0058391077a175c308907111ee23e48a491550cbf392c99f87ed0eda1a1432c86db118518be6228bff1182308a313cbff1406308a0f9c34511d506960d281f31ac515060638e9283e706940c480dd0a8207cc6b485fb0bae359c28a83d70c22311447b914d2436340c149821b0a2a17ec1a48dd7011a03546688879071a1b8446f8d508a8306240d281f31ad2175c14d96c504ca340c47c834922aa22dc668808d055e3114115d43d267d07ce0d281f31922175c9af80dc83e735a40d2c18901ba08ac0d28d61023a332c1c681f31abe0f641f294f319161b7410d95d329ca251c90f8d4b27fa0ab60e7802c83e7047466582a103e6322c10d83c112e6352c2ed811a83e70474665947d10c2455445b85db2512352a0d2c22b031203740d282ad0526086c1e085412ba623dc0f9454184363594ae9835d8a2a28fa156c23107ca07cc47b914d09a207cc47b914d28fa23e48aa85d7077e0ab41a282f683e7175c2fc81f30c22140428a85111a9a27c469c42ad8bf223dc47c914d1db64554a3e8371055e323462b8515071a237c90f8c80834b08ac0c480dd05420ab410d83c106ba574c0d2435d854225cc1e0821b1a9e574c47b8626855b08ac0c480dd055a0d74268914d03491346a3e94c118c50d762eb826511ee23e48a6914922aa51f4ac48e4b116e04b43d1802918ad0ab606e8c8f28fa453447b86272512353a115c22b1ac20ab4ad7944b19f90ab661f839101ba04746658c8b042a0d741548cfd077e0f8c2d9422b8456202a118cc8f29e63592115c3e5046208ac19783bd07c2175c268835b04ca377c47c87cb05591346acf81a487c356bc1f0422b81ba0ef4115854107c2175ca2584d08a830cbc1df8541072216cc132834111ee522c62b45b3877a1f6ca3e80db042a44e43d18d6a845708ac5ff4541877a0cbc6218c8f06820854a3e80db286e333a268d43f27e908c6005823104ba1ce41de95af028a0d6c1f085d7072247140998a591b7a377c0fb87a50f521b6c4b743e1a89634021add44b182d0d4e2eb8af904c908c61188c8f28960ef42eb82652caa377c63188f9025a1e8c8aa802905ef22dc62b42ada2aa25d2118c0dd046205141f18ff528fa04cc8a681a51a0108c606e83bb045608541f1947d01b6219489c8f8b11161e8c49994b304d108ae32f8c42834b23dc132411583361d42080d62b2435037e1ce81ad055e1e3206ecb8f0c02045459d81a502022e2c9e5895f12c2237441780dd171a037c0b68b7f1d1e2e240c28e0116d505b62f9870920ae123c06393fd0ab6134206fcb8f022a2cec0808b8b2796258441783bd162a037cae78b6a81bf03745c688070d05037608a8b3b171e04045c593cb12be219ca2d80dd01be2584417895922aa215c390929d034a089c1de898723e62dac0b68b1504562d341c6921f0bda2dfc06381851712175c838959b0fd908ae4c381a5044e04045c58b8f022a2cec390929d2796256442b915512be219ca2d80df01ba05b458a8961105e47cc5b5812d12ba222c1de922116fe487c1a9826b037a3b14434416d80160e4c2ef916902da487c07e8037107504060d28101171a200c5c4822b16d608c49448b7f0baa0ab45a6838124250ab60808b8d2d3a0692118c101171a200c341422b8d3e040600581a5171e045459d8601077a1f6c4c3822b16d64b447278387115622b48a691492b12516c3fe87ff01be1a14130872305ee224408087730462) (q (ReplayFast.packedGroup 6 0x65c0cc8a370702227a255d5870f3a4c340938e010daa02942b188ad07ee235c25546a9953e02aa147c34307a222c442388d1105607220f3cd510a1a0d0c1e888ad1162235c42388d11056072469e851f03ce168c14782cd188a02c437284ab01f21d1c1fb80850d4e1222166c3c3074e057c3ef821b1cbe0df415a819d0c710a3e6818145069a26aa0f3c34307a222b4441850d074e057c3ef81e7078645bc1578c4506fa0e0c10bc2130f89079e68181450266188c80641c98a1a1abca9d808b059a129422a40fb81fe037407d8c8d06860f4441a8d6681f703ec40b80dc81f703fc0c780dd075e03eca798a0f0157180428683431c02568445588b101b2035c8a69149108e20acac487ff1c961b7c097871d0e321e942a683db011202ac07c40fb875e324406e80db15c614341a180fb07a220b445588b1010e022c044914d108e20ac69e817b1b361aa428f812f01520bdc43b8623039242b486d81e7210d03fe0c787c31a52347469280dd1096308c37280b12896085c6708d130a3e188c3c48caf07120f0c1de86e50c0214344928717016203fc06a81cd05120a3c10983710f8a5224443894b11521f5a425cd251a52347428695e11a5233843e087ad0c4a0a4485b4845892a009a121c48f0eee090a418c5211d61208e1a189b0904329b463b481ba436340a40cc0c10039205e6a894f319011f5e1fb84aa8edf14dc3b747c581621b9411a47878e0a1bd4011477394ce577a36fc6ab0dbe1d1a3b6c16d0dd509d6aa482748e4f34a43d68ce08dcf0f0c9db46d99ace1eb467f462f9c36497a19cc339127917169488920896b0f6c2a644af90ae12d21f0c511280109b614f95ec846332443d6883e83eb17ec41889dc82d31454a5040f189be1212006c00d02d2003407883e11ad103c60fa800d191e037411883c701e2061c6b4860114064a241c18c4283eb00340fa80dc84630034693800d034a037440481f5846235a2078c00d01e205a669383af01ba05a46b4860113f234040fa8c43236622ac8a6914928b61dccac441f5801a18044fc95e11a0105a664780db146635a207dc3af12c503c600681a501e220246b240f1801a353c06e81a51ad203c40c28bed0bba02bc39c850d01f6310c06787110dca12ba07dc0ff01aa0f0410d82930962574c38b884310aa4a7407c814d02d103c64048230818718041d783df0bb60e1c4e2925b079e1b9c36c88ab22924e8c9e486850eda18ba006c0dd00d2069400680fb03ea0ebc8d988ad10ae481c455826d034a181403480f1001a03ec0fa83af236622b48aa88ab229a1c9c2e295770e62035406186d513ce5822061c59902be123c28d85e31b52514406180090ee320ec48e4727878e1ce440645c5904e359a0facc4525a21dc445540fb81ba01a400680f10b8a07d41d88387079e22ac8a680fb0e62516c06a93e68c5f1c9c48f862e81f70ec41c380dd079e22b48aa88ab229245340fa80fb243e30d4532945b0ee74f247258627825a035447841f5870e189c93981f519e5189e0fa8c168b8b35449398c4484db209c5f7400d834a01a4078800d04da4b8a2bcc4091efd14a63f091f684db031c0af85e30c0a146c1368e13049a12763f08a7284db4ff436e8e3301ca00b2006c069034a03c41e3800d030e037414a83af04360e1c1e788ab04da35440fa95d3078633ca136c7310a460ebc1c383cf1162211c4559149229a0e8c14a821b0bb6271492d86d514de0d9c1298769014a030424e826d03ca05c2136c7830c0a179c0af8d3d1076168c0b794db0ba103c603481a501e21dcc2bc826d075e0e1c2e283ce84db47cc4558771042a03748f988ab1112123c30283ad0a52189c486871701b609b2313c3ad0bc60e1c4a186d5138a169c50145798ee603c403481a50af22ffc27985c59156209c64845798a3603742bc80dd23e622ac444914d091e146c30283af1882085406d82d504da169c38b89c5121a1f122bcd1f3115a45541c383c70b8a1e1c2bc86268f0f30ac1a180db0116144c416477381e201a43b983c72512061a2bcc5a70b4615e23b9c069001b0f1c406400b801600323a8c00b0f0d1ace00588228d3f002c40b462f801622922a6c00b11dd14c6005930a8837002c40c43db8016208217bc00b103503c603480f105ee037429883c724e618ba17bc3c7155e0e1c1ed8bb51902176c1a19425115a455417b96092972049c36a878322010f6e1d780dd083603741ed88c117dd0f6e46085db138a1b5492d878307b61acc66840f180d203740d280f101f615346408c350b8b1b8c1c380db28e115362ed86e124e627141d68bfe81f735349398c4081e3037407d8387075e15345f58d4d191a0e8c2ed80db24b60f6c1e78783199a22ac4588127261a453442380a502f6127407881331a7205341fc85a31f7e0abc2e2454d875e0e1c1e788ad22aa487c298cc81083723046a840fb81ba03ec2ef80dd0d3e56548f99389075a22b4660925b138a0d0c42b87830daa36cc8b480a5021e47fa07dcd4d08a23232034c0fb00d2106a119d035028501a60d28809034a01a4298854d04651c8e35787d28a9b1c8c3a88d67072a512c67f854d0ad91c8e06e92050fae1c8c30b8771904e3112391c7d7104e50546684233834a14c403480dd101e1f5c42282330dd3209c6488d671a7a036c04594ee80d3) (ReplayFast.packedGroup 6 0x4f45424979835e25e495d82549367470c45449af91521a5410749a18c0e13e427b9309092a26824d6c7b913ed248621984312362248430384fb092e173c51c86c1034208244bc823f05720072490c433124126a614e89a913574b9449049a98d921cda490c92104a922a610788a9040d268e10782070cd6414212dc25b0ac9268634c8736847708ec2b04987a54a00644c3499d8b2e14e449449978a760b043bf49918a1614443ff940719cd262e49a8918914b3a4c4528252930f57540a0498388621a44a80498180f201bc1074979835e08224b9c6311fc525be10789678c0e109429992c903ba4a6a4b2c0092d6d21ce0b0887292c73df412a494b8d96459a321c1ad286245f215dc64305760f64a41493fa36249942cb493d80324b92490c1af01250406635810118bd126610f801d093223b248fc90104ae048c38543058b0610cc9728304921f504c39b490ba4d601dc21985969203095c338825091e314a437b48d58efe181c94d88d500120df23bfc5c90efe0df2477c5cd2a060022476c01d0c4e028a475c5d70baa321a3fcc9190ff25a4a474c5150a163212470c13d0582018a46fc0c12cb63ca246ac77f0b22165421991be84db1aec13648c38eda0672460c39d24a922ee212949a8f871e7c3e148b38a66164403f92bc915319ac36044f5891e147427a48a5809a497a451c40f08fd22868a6914928b6523c9e4489780924aaa447cb3716fa13845bc476d82c251aa05fc76d017e0072444c21f04ad221e1d7960a910b009c43d487984ae095402882c090d301dc8de484b8866189a410c3430676208241ac13f027a0072410c341193d1c1ea07928307cd0cb6157832c8def1c1c37b80228edb1db400e40d18f761ee4068481b84360a4412846a58f761a9240ccdad0eba095a40bd3e910b63a0c87447ff8a22142c69a47ef818e1f5e43784b900111f0e20896c68edb0b049ae46db84360a4436d471d808a2c5a38cc78714d51bae29c87808dd303040d782548db70e8ca6746a9ac7e5a4a33ad3c50039189e05d881889a30f0c36d446380ea118a1f4c59f07d112ae10d829504a10f560cd8a8f06690c3e12882550cca3db2175c52107d10b3e30482ce85cf02ac0068807059f04140c442318c7e4cb41734169835a45f412a87f1286104160068105100a02aa082c0ab030a003406e83d907c608c4082876d0a2a31046b3944b19fe56bc64685b307124d8466641058156003406e84ab020a0bac0c2823102d229ac3c183d9162e02940af839b0fbe0c3c0d1804d0cea06ec11e861306fa23dc47c88fd054e453444b884701f203d406a89bf059e18e43e142cf98ae1bac64882cf029a5622187c185046205a453583e3162e02944df830f07aa184c47e884701f2021410381d1293a009a1eacc570dd62ffc6488e2b213640bc7dd838904520ef430982bf28850c3e0c2823107c60f641cd80c704a654c43098371061e324476d88f685d7037400680ab020a12ac0c2823102d2561a118cd63023a1aa4ad7871c82d31fc436a8b17014a05a425b861311fa211c2fd83e3046203e40428207039a23dc47e914d108e20ac90d80f919fe02143a386a712e108c64df8c570dd62bba0b4c185162e0f8c3f892ad05ce0bac172867107aa1f04052830f137e130c11890b6820b02ac1f183e509a205bc00686270fe23a4ca058105039a081c1048f8326d64f72082c62701ba0034055818502de13441e083e507c61fc4749940b0736156c3c987990be605a40af87df020a0df4211822103a200b4103808f27d61ba20b4c50126a205a2313c0ab07c60f9426883c102de06140af800d07360374535930d023e04943eb96230c4e07341038f8306464f741b882b726960a1a313d30d0e3a1c640b484b90c4d1c6653586d50c2623dcb47802d039e2a2c38c871714f11f5e82b821b02d21f0caee86390a52408c9a593dc8f871c742fd861311ee4534ae9881a8e3b358c6658a3b19f91c668a4914d02e2359a268c0ab07b21342187c5fb02d246e418744d182de043c055818501ba1344354930d0972189c30988f711f6453442889dd0dd62082313c5150a2234e2268c0ab030a03740b486a90c2623dc8a6862701aa05bc06e80ab030a4c34354816907ca0f8c30986e911ee1c648a6802d13ba4f1464883711db6134238cc3e3011e184c47b914d13ba1fec375c34118ad1ba629685a521591b6608f88e900591aa66b18d5f29e6322a313c9dd28b63242255c3e5015505a60b486eb1abd0a3614684b714d502ae006818f100602aa147d5411efd079e41388ab1c0102ae055818681ff0e9c82b80c70e12189487140ab81fe063c055800d091e146c30280dd1c0222ac4588847086a1ba420385a3243a51443f8816f0ac503fe07f8186832f123c3ef90570e12488a07fc0ab031e003406e8d291a4a53cc6378605086903ee8c781d9084502ae05580fb01fe0d0c6b383d11156452472586d90686359cad080d507a20a3c45540ab801a063c07d80ff01ba065c0558be5070a35441d883cf115645248a683430c02530451a945b1c964f243138cf281570374006818f01fe03ec0cb81e7076252544de80aa83cf27a45f7419783ce065c300944b068638043f78cf311560354147d14d2292562448093c8832f079c3ed83af0a1a0a3c35485a309560d0c1e888ab0156)))) (q (q (ReplayFast.packedGroup 6 0x3b477b47ef811e11e48de87f88f43034c93582508eff24d44f647538b8636e2378c3bf0a511ae690594ec822b075c08a83f306f90f4e1498ac103ae0f4a354c29304360e5c45246a580ee46fa350c0a723ae1a7636a813882033ecc08082ad8c120a4c1f1808d288a0f0410d839703121b7415686a1101623d4299859f13da4a6c18c869c8d43109430383c10526086c1cb85210e625924a8184b1076623bc2e380e506fa04548df86a10efa2362156c6dd05260f8c04686070782086c1cb800906fa0ab4405873109620ecc07281150efe580c72f84e9033a55ac3504115856e076408a42ad872e0f0410d800906fa1b7430385f30a66580c72f8495055a039448e819d09d600b4ab583b30d42238454246a1a37e54dc2cd42ad8dba12c45608735004e0ab443d469d8c0e23543bf877d020e1efc21885928b9f14cc11d929a8b871f7c2e145978c0e165c2c986a9062e1a842e595248b8717ac83645c18f0e095a2bec4251fca15f22c1d6c519f515f64e389c489df18d48ca421d835e53aa080c101043a01bc7d9829d072e1824a228189248a49ac0738251066b027c01f9602843b04047d983d91f6e0a741cb8609043a0cd4215859f0d7e51ea215c6070ef65114004842b064d0cd62998101066a167c4c54335820224d430481890bda3ecc7db821d0c0e13bc40294450a6600242e088d8864f0c9c3dc87bb06690c9e96c83270862270210ed445043a1fbc0c4421da88a14cc1ec829d072e181c10e859f131610942c889190632539c47a880a843b06242f68607288a14cc004852d08de087446c8009110a202a277d289031111be30389e508de01e403b8981134613bc454446f93ca26cc947869d134510ae03b80d32a0e018c3ac820e843b5114004818900ee237c07388e1013e26bc4d1950082031824080821d0856167c0478091017e1dbc0c4442b92ca087212dc53328661f5c049421d82023ecc1ec8fb7053a0e5c304825b0afa09b404780910d7e51140c489bd0bda05e4016811f10f2087424c874b0df614a435c802303c610ac352426d900a14cc1ec829d072e11bc0c485ed1cbe024c0e994fd064609b41948371082e0344af486f10aca05bc12b457d84b604047d983970c1215f40478091031226f43d0457d84b604042998fb31f6e0e5c304852d08de160ca2281890bda397c04981d300ea0ca43dd857d1399160e29981891cbe1fe2237c4ff2da64d6c0c4425b82023ecc7db860904b62014237859f0b06062472f809300ea181c299859b0b831e8c2e08e4b12be219c46e89dd2c82184a2e0c7ff0c2623dc8a689dd11d616d6b628c6a8b0718247d98fb70202096c237859f053a01c42c1922925ca06bc12a874b0eba13e2237c80507b20a741cb944508de023c35f87530b6a17042e181890b9e24fc1368209035a26a40b78920935305e41f386272bd24f322e7c08f2a1a46f48df93a102f2503c1be840d047a173c10447538a6611bc048808f0ff2148494d842503124a3ca8689d324de498a237c8050a6611bc049807100e601d43eb818904da165c2da84170abe1574093928488df397c0c4425b82023ecc3048d8508de181c2cf852d288a17ac3ef8533053a17442cf85330ea612540d780430092011412d825488df3ecc3048fb708de0402490c02d043a028a425d2ab0ab61fda40cc5eb0a66503c2ae81030fe221e23ebc07100ea4b223a9d229012601d44e2446f8a661d4c02187f900e2024c94d8425258a2684440951508de3faca074753872e1d4c735808f012206243d0c5ed0db205e23a9c3d9053a268403a8431084a26a449041019f661824080829d1ae6475c3eb41019f660f647db829d072e182408087a1100a20642cf875290331dec00480831e52475c40c875d0ec20dc412a820f035e07540e9833511c25712041c4ff137a074c04147a18a660a741cb87a10b3e202c2f5884b12de246494d86b708da04fc09e84ff0f721e1c43c940e90970a742cf8f2909fe559a3d0c52d1e52202c3d0884a910b17ac3dc87bb0f0e22a43fb930f043e009a425d25d0bd6002429989ef20da10c424b84951fd6221406547a1801e26f227fc13f137904067d98fb7053a1824080859f09fe1d4e35f896e8b9f46c429981dd00fa16448e185b50c7a46f43d0856089ff0a7422dc59f0a6610944b7929b13421adc23692c511021254b678027101504067d98fb7053a182400489f10ef627d420b884b0a021d843a9860708b6083c8d8951509fe173c0c4861311ee45348a489fb268a1e8c4ee85fb1c9604024fdc39713f601f48de817890973ecc14e8f291f6e27c43bd89f5082e2014299860913fa06242f6816f0aca181c22d95e9250a4f3442592d893fb3ecc14e8f291f6e27c44fa925d0ef6105c304829d1e521dec004845b13f644f495391b1134527ee02588050a660f641cb855f0aca160caf4951306fa08f44b849f5853a003c0d789712cfa081a4f8cfb31f6e0a7430494450a5a2794299880b0bd627be30384f91346504ca9449eb86e2087c19387b90045279e39b802311021ee498449ad8a7226b2118c1ad046127968d889ae93b7119423396a093a713e45ba826d033d273648784f8938f181c4df84f924c2166c3dd890e938b181c27c9261258a166a4e1c26d0646270615b8334937f109489e49bd831226e6313816f136b) (q (ReplayFast.packedGroup 6 0x22cab844e18c2623e442b8045019e1e848e88f4883730d4c5b986090a5a01142ea8fb309c21f5c1f281b88faf1f5c257c7df0de2125c2f5815f018210c42198027095d06e606781b91e911fbe4088e8b18350d4e7d9880506a50fa629083e88a130d0455343538baa0d4c3f785010a12142c59f821f8776087a3f7c5d5084a1f341a94259a292453430393f32b12096472547d78baa1f362fc861111ee453430393f3241a562412cc5c704b11e8658c8e8b16590d4e3d083528f7317540fa47a18a1622121a9c045084a181c2ea86130f422d0c64d8c070dca02c41a98a788f4317541dc85c12ca91e3e37280b113a90d4e38b8352837306e405780b1173906e6a108b0c816b06e458d80b516611dfe2f5899a8ef7175c94f8d5c8ed7014c42547538ffe5a2a38ec2c111d900562cf801486b7176c1ad464d867a1932125c03f04950bce3d182f28b73171c2dc41b3a58606ca378c15f2c050a36026828c80d31f9403446eb877e1e3a18ac3152c2d1ace02282ce88bb11749bb4639843618e2169c3c305a50236149808c8d3b0ebc51a45b98b7225b21e4c33b079119e621d87cc8ceb035480f8e9c847b523411e869904f5028605082248b8304b44f645ab808a2c9a0fbc3910dda07da2cbc3bd084a181c8a69149030205fc06a812d291a498438b94e90b3515f635988c8843f4fd46de80d5043d13fe2ec85d5176512be016887a88df2c7459c846f1685126647f93af0dda16c47ed446f8bf223fa080c39d0201116e1d691b288571484a46435391f24fc447e4335989e1b8462843279ab637746ae42ad84da4dd2150c1bb00a2013458b426d80861c720d9d279099506c6104904f041d045610d81148247167c95e40459f660ab40224083814e1a74b2f4045810614cc7d9804505420e5c30381b30246167c4f68521084a4a6c3eb928f0e961d3439687290cf2541c23f8023137e00ac3dc91bd0ac1048e15094f9035a0d2ca658093086601cca898208820345540d84083820201147d98805066a4a7c0228fb3024618240c483e3077e0a841cb808329f210aa041ce5f0bda0024a22886f07c6181c1df839704da1dec041832702f204fc36c433597360d4c5aa41239f660114402810102460dcc2eb833486e72e6ca258b62866b17ec307832111f25aa48aa87ad168a4f445b14321ad8a2d9215dc6950b21087e38b948c843b3af489341b1a67612ba091cb3528962d0a060c7e32a350116304804501821e340c440c192ca01167d9829d072e182402283bf0692030409181b103aa01e48ef95070f420fcc2948787101506c60d8806f01ce1e841f98335031106c6236965b040e083c01f81b10d6e008c4058495057654bc92e9602824703047d9829d072e0024091807901ce1e841f9809f0c12580c0c4412381823ecc14e8397008a0d241df8609024601bc922821d24d624043dd82bb1015048e00480c11f660a740228349077e1824103820f03624664192832906e6070c0c4809f2c0503067d9829d072e01141a483bf0c1203040918091011e51144de821f03aa078c128825506f2238422d89ea843f0a741cb8349077e023c4de809108da0c840d88425043e1eec19285b7056a19d210fc60708da0aec011821f123d0c861048255061e1adc3c3421d8b6e0ca410e9228824703047d9829d072e01141a483bf0c12048c0ea81d303c611bc972832112c511be972825508b71c1440541238c1214b40608fb3008a0d241df81230362011c23681a108b61eec540446d8f72578a22dcfb30c120304303852d053a0e5c39b86c90d9e087c12b84f708664b92091c52d053a0e5c1a4820902461eec8cc876508b5048e2db832909fe0942060cfb3008a1824060846d02450c86128825506e227ac3f8878706421baa236c1d303aa0a741cb83bf084a11bc405823d08ee11b42cb84ff103111be14e83490b3e25ba091c6090a5a011406081d51f660e5c09187650d82116e332927910164a9c3fb41238012182402280c103a607547d9829d072e0d241df8971036206bc1f988e113d61bc41be8023056a12640c440c19f660a7402283490c12081c10781b1035e048c06042bb85761ee4011878711110aeeaf185b70b81048e1a4829d041e1adc10381b1072e181c212823d08ee202c4f3821f092a048c12b81390b8508f62128607137e52349308fe5121d03067d983bf0c12466419285b706520ad427f813f0ce9011602280c10efe3ecc14e8045248a01bc935917d072e1e84073809f1f6e541c51c83f30c0e1824296823d0ea64a3a11ec0e7013e3ecc1cb87a107e6541c00d843108b60aec38540c1847a030222dc03f0c0e541c1f987870fe6581211ec77f008903060228fb71f660a74304852d08dd01167db8fb3053a182422d80c123622dd40f181f129ae01ccaab8631008a02443b5860709f25454440934508f217342d5404580e63ecc1cb86090126010c0228189162e258a060c45b01823edc7d98609011e024414e839707b251140c4857d08f211ec104803f035a265c94d89190fde041c1be823d162e202a2bec425107a109404789bf134215f423e91bd237e229410448a981921b02060c6090a5a116c060957f138903067d9860908b63edc2198431053a062404980c112f1116e7d98fb713e20a74304845a914b4e540bc4885973214245c348799f1e) (ReplayFast.packedGroup 6 0x1c7a322c5d5089e191238fc5f70c1e23dc8a6820d20aa2d0c06a83d28ce32c5c08795bc8cbf289c687464596aa0c8410683e71685170e2e18f78846305bc11845f989463b322e1c5d50b5701342c5c305020905a614e81688b0b5b1468644d38baa134a281c20d0b6913ae1f1900689c3083464d44d3841a1382182c3bd1cdd08361dc8e6e837318d44f1404d8c1201340c7417da2aa3772026c305037208347bc8d5b09a614542fd820d0c2623dc8a6921b19f6184c47c915511ee45342fd8045037208340268c3d02fa0c9a269c20d170d0c160dc8f79060a06e4304861311ee1f5c40542e584ca46a46ee421f821e1e7417241b9843e06e402685010ea61cc4a4680d5041a20143bd85c10471087e40284d31ef206e41068609043e140c2eb84ea8a074a7c4c8421f841a16acb31821e89a720140dc820d0c12134c2eb966309d71dec38f44d38bf2140c30741b9808a08342758c3d170e06e42eb85fb0b06184ca0088f917d2455426944eb841a20142fc861311ee45340228739009a0974281921b09d5140e47b804d0536140a275ccf914a61a0c60a44d3a7a24cfc2698cc8843f087c5c244e5a59e1c4a237c38307022c7a211c0d52b590fd614c872f2a550c1694f8b72841b0fd4304818f041a142c47b914d0bf6486c47e882b108e23e446b8305008a17543048f79084613ac23784e5183913ae02680450bf623dc8a6817d1b09139605886e5095a03d43a1848b01aa1c5c440417d8c0e17cc3ef815f07820a5c1a481cd0a4e11b43dd84eb02fa13942c393490e1e0324338820889cb1eec0e68dd7051256b41b59313027e16142c7866f08fe06c20bec527039a162c06a84e502fa0a1c09695a88b17073430382892b5a135c2c544eb94d6527409580230192569a211c8f70fae3612106c609031e0c1447b8423041a3de2211c5fb0a0222142cb8b72841b0e640af804d078236143ef88f7229a17ec90d85d5041a2d9414b8349039a11b429387bb09d604f409f831906fa108c11080c9003a09b410744eb839a0d2414b83c11c8656b41b8828709d6170a293c1cd27ba0c940968ec314a90c1618283f486f32c5c3bf80cc860b1824182818e86e70f0c927430591ee45342fd921b060a142c1b94305900a3de402688f7229a17ec90d8045060a0fa41f1837887d3343c47f8c1c86f30a6c1e085fb11ee45340e68731050e4f9c1b880d52aea0c8a182c04d11ee0a6c1e095d304420de48a4914d02e20e642fd83e30bda0ef48a4815f0a5e09641f484332db600b4182817886e72014026829b11f2455447b804506e61ee4281c3e32b3d045601f811489ff0e0c6284499a75e22dc609446f91ee23e48a6885724361fba1fac5fb0baa183a1f3c345011907de3c593e2813b181c212809d291907d63768d70813b027489d931e814317ac2e180c10141013602681f5167207dc27f88eb191212bc94f82592c8228fa0fbc04d03ea322402681f5167207dc4748c85008a2ff42fc83d72802321c5d9820d895e1f320fbc04d03ea32242fc8739009a01140fa8bfd16722824a01860f176623dc32f8259095e321a0fac1f7009a07d41068d5b170e14542d391b905a908361f3947d229a23dc10643e7970614ac4af88dd041b4a7c5b9861283eb3ecc02681f703ea175c0dc41f59f6607dc1068fb3009a07dc2eb947d229a23dc3098511100a07d2106c8052cc507de026820d26be17e47d9804d1ef207dc5c2860f06131f5c47b41f783ee08369af8b8683ef083410f85f903ed087e2fc860f2cfe23e48aa897527a21e0c1fa8b4a841b17e42d581f78c1e23dc8a682d483eb4a7c69941b9900a3572026c1f5009a142c0dc85d503ee2d0410693ae83ef07d4113804d0a1606e42ea81f70f7208364a888dd041907de0fa804d0a16140c28081b90baa07dc10f8b7a841b17ec30741f5809a142c28185010baa011458e8b25043e2cc2026c1b9009a07d4184820d01620f9c64c86e519321754304861327fe23e453c80d511ae1c5c256848b11010f9e2ea8498841b0c240fa81b9041a2d02184c1f5009a01140dc8fb3163a300c60295950dc22e7430988f922aa4f449188bf70f060d2c29985ed024e0f9ca71420d9ce24eba026c1f5008a06e40268e7109c101360dc804503ea08342fc8fb30baa184447b88f922aa0c24a009149203223fc6348bbb2792392c38b87a3009a14ba184d149203230145fc93d1077e26ec5fb420d88de2d020fac20d0baa07d430988f922aa23dc02281b90a5e1ee2106c5d503ea1e82026cfb3077e0e640af8607008a14cc2f6859f018200243788497044a1bac294837d056a013446c849702be17b40608533268a191421984d50046007420a873b0a4e564c1f28768809b0ad42f685331f660e64022813f062a0c2400e802d02f25804026804f0e76564c10647a19ef2184c47c91551f6601140dc87a10f710dce1b993af16411ee65cd93af16611e861cc861311ee17b42cf80090de2125c12c843309aa00b40bc83e30609138664e93af180d0d4e212825883935b1468741b99f6620141a98b730c2623f44238045037207246a38b990f42313a0e4c1b906a62dcc30988fd1056234442381c911fa20ac02285d50f72223c59886e52a75072663f81c9168506e61a98b730c2623dc304852d1f6606e43eb83e509c11f5e25782588f43))) (q (ReplayFast.packedGroup 6 0x11462b81a505cb55cc62f4045834a316c2b4804518ba0b943598bf6808b069462f8c5b0bf601145998bf70a2a500c3098309175d08ae0d28c5318be55cc62b81a512822ebc0af89cb017106967d980b90c120624217928902be1d0c13288f922aa23dc0d283bf055e0d1476d85d70456301a0d2c15f0e86175cb6288050c1206946354743900a182464e81a5aae60692217c0b91ef210bc91085fb0ef6512c3a183bf055e0d1476d88f704ca184c5a0851519311dee5a18c0719360f5c64e416b826a05aa3a9c15f0dad1d0e6348bf905ca319a217c609031251b40af87df072a18243ce95870bde1f1c98681270de60f642619045099202f4331937d0ac6008c2d2842f0e771adc04784828c7b18f49bf472f891e0faa37ec2091512588a2b2c5c70ac906d60da96648acb17a437e85648e4f1eac393471f8f622d9238dc51d093a13d20d2c6d70349124e2e684928daf21bc00480158a3200544f6449d8e5a123c24e819f028e10449d8452b8a56204471f8bea8d8f4a2405c467180864a1a27fc38709fd191643780aa8c8751d476d463f8f161f4449c893b11c64554ab7461b8c663f72305d0bd1e291756029841680ff01fc0a145c38e0a1e64535441b883624bc3c845b592621e42254d15912b90b5e3ca84a885430d0c30d416982d21d0a0c0c3430dfd03f61d385f3276a0a82059c7ab219253c200fc37105660b5a005c38507621f6c00f88ad125618041c285dd0762007c6d9869d123622ac05980fd229a002c0c0448d854e4fb210cc48d0e361b5c10c86c68b57192427d459790be51f22c2c5e10ac1017e1c9805e8a5f16742974583835a45f43218e690c7d140e300859689a755ecae844238a3e1684a4c43d3895e019a13ac7ad04e90e863ef884524050d9e1d287050cce1fda16cc4e705b10cde848909509423d1a193c7830619087e72f802d26b200720e4c12d029106e62c2904c82d717542d496c482d31c5cab44021804256340a140b982d207242d58d5b0372348c0b58cfb066e02e20b5c1690b5601346a881b9043e05ac5f484d30b5605a40dc8d230392356c664833d017302e45c3416b82d216ac0268d510372087c69185d91c0a0e1447c885702d641340878cc907421e74281421f9a4617dc6ae85c3104906e602681690b5635440dc8cfb026e33ec0268d510b0616a42ea41b9809a05a42d581c9064e354409a83bf0bee356c0dc85a9170e145430988f7229a238c95f85710692108c64441b99aa2087c5f481350fbe0efc2fb96ad041a08e447b8c8901aa45341e98349052e07346eb85270512088c9a58f3f0371087e2ec8e051cde23e41a78857209a05ac10f8cc8864f01340b485ab1aa207246ae85d72d5a23e48aa8327187a0e5c2eb96ad11f2455447b914d026a37b41068239069e322406a87ed05261b544aa836707a62fa20e4c1690b563de40e485d71aba01346a885a9026a17542da8cfa8bab0ed43d8881c8b6b35442698cc91332201469145ab9ef20134ab98104839301340b485ab1aa25ab4481882f0392380469141c9900a05a402685b503923544b5685c391ee45348ee41c98b6a05a402681c92d7a353a2dac1690b56348c6ae81690b6a33247bc804d02d23544b5688f922aa160c73782af068a0d3ca1e87ea8b6b01340b4844f1aa116ae2d58f788b0b045c1a08858856b0c9415a814286070cdc181450b868e53f2281c347273513861a2902889a70abc1a392ac89670d045a3449984420dca1f4c3830702304a17bc79d1be107263d58eb482d33ecc2e183e9039217540268f79020a0bdc0b48d85093216142ea85f70a16183447c88831cde5b141ab834f0f8a307224cc34b26c1108e14b87a30a4d0fa60268f79020a0bdc0b488050a1617542fb860d11f2455447b914d09a65b1482a83e9051b035482141c9809a3de408282f702d2072421185d50a1617dc30688f7229a12641468145257e12cc14b85b4893317542fb850b0c1a23e44418c1319b61e3c737428d8baa142c2fb860d11f621441a08499069217542fb850b0c1a23ec42888f9110623dc8a692bf1cde04d4ade8357069e056c08787c5010a2c5c603828d052e4f8224cc34909c204d4ade8297039a056c0878085162e0a3410344239ef20134082816905ee20140e442a3826a056a0e4c60910160a8c2ea85f70a16183447c9155093223dc8a684d3039241540e6955485ef05a4598804d1ef204142fb85d505ee221447f8b9b08462d541a593610641108e17b8b9902d22cc43728885009a3de408285f70baa182c47d885111f2220c47b914d11fe2e6c1c483410ce20294ac6802127662d0c14b8321028641541a4842285ef05a40268f79020a17dc2ea860f11f2455440287b8846320145cd4169809a3de408286450a060bdc6c28399053a0d2c118816885ef01347bc81050c8a175417b8145053a12ce09a96c519520d048e242f7820a140c2ea85f70c1e142c47d885111ee45341a4829d0c124afc09a905501ae036406a863918be28941a0815b2b7a53b4042808901d2043c0898c7f212a58f48e295b905ee11dc8fd84b3118a426484987b32121140e2ea871f0e5e17541a5808d0a051cbe1cc8345298d1c7e402871f2d8a343c2278ca88e3f17dc30788f7229a4afc82a80d50c7232742278c5e8c8b17540268f79020a0c843228b9b0fbe) (q (ReplayFast.packedGroup 6 0x214447c88830c120d040ac810f086a2c5c2df80a504d22df42d286af0ece20da134c34f06ae529c397425387860e8c0af821b0a524ff4063829304a2240401f805110e60cb2106c805078217c414b8349039a081c104852708da03243dd919906d6099423a847b050e1b2430a41db91fa20ac47b914d008a0f042fd82970692073410485270d4e4dac2dd41a58746057c0d2411584360f0c294814b0229069636e8731022b0a5410d83c30a521dfc0ec81150336094a0a3d4f716ad02ce303947f01ca02ca089c34114d902ce27a851d0be2123c477876d086217440ae8539028d01361a080b2808b3de40d2815f02260134ab98045089e3272089c15f009a044c00f81a503b62774433895f2d5e27748a688f712ae218c47388651116036c1dc85fb041a04d42d485d70ade31440b5821504d1076e0d2879f089e55cc5cd41138d8e044a026c04d020906960ed8113803e02e40d282e502260d7450f95730d66323460183e1193218ec288801518f50f862fd87df191a123c00a87ad18f60f845dc435d8c1206241ae83fb805202e21aec1a50a2a18dc089c2e5034a02e42fd8c9b02261acc6488c070b1a1d4c5de411385ca069464d8515144a01142fd835d0b5204d430988f711fa23ec8a688e311a22144414834120aa15c42b783fb0546056406c80d70f5e107c04481130af90d7605c82e5034a326c28a85fb0c2223dc8a6924918d6118447d882910a223f4468804506820fec63f83490a3208aa172c1a501720b94a7985e90bb2175c379835d001a1d4c5f8435d8de602e40d289dd10ce257c17294f30bd2176406d91390f464f2438b914d11ee1f7c30985010a22123c3d68beb17be167c1ae46f3834a2774433895f29e20b922f4d35f03490d7630386d7209222cca0f42e5834a27748a688f710c2220c05c82e519b64d7c2ec8bf312ae351c3c6872f0972313c36a80a507124eca172c1a513ba45341ae41a58172069459f82e501ba2d0c02286d7253e057c59b8b0d0a1e288a172d5731685069605c8609034a511436b80dc834b55cc0d2426184c2190a0d2c0b90bf62d545cc85e917361e5c3598b3105ca2adc0d245e9973217a406e848f0fbe17ec3788e77163517a63ef83b92bd639bc4cc8861229a219c2d68f7916e223dc4af815f074e05b430985e90a1e1e3cafc8b7d077e0a9c39784b906fa1bcc7ee4461808a17ec295846118e51dce14b8349039a42543b990968f67086c14983971d26597c47843fb811653b435783fb0e451eb637881048f43505458c479f96a61e5e2eb820c8f2b23dc47c914d10ae4924408940518351ae634b832888571cc4215460d8d7218323c8d68925c918362fb85110c191e3e09d8b648eff0a548cd477b899a32a23bbc7ab0f6233923a1ca6b0e77156c58b45618bd615843b5855c8e571ddcaed4725870e4e3a24ec51d09391c1e1e193d881430ddc05046d38a1a1b4a295c3af0a551b660228c588d070e8c9ad463b8c021a0a307c5ed0e0d173e2cf85ce8bdf397c36c45e9ad5e2cc22e2d647217515963718d5c8a570ef41dc8c72834b06945be44c3825a1a7224cd01f03664982217c6d50e5d0cd605a8b86865b09340ce94b685a70cd461e42b18e62540a11cc1630931007e00f80b883b718244f941bf8786075c19641b583b20cb200fc01f1f6500a63a98104803f3de40da85d7057a00a42fd860f11f2455400f82af068a49b47218783025a1fac1a79654803f06d42eb85fb0c1e23e48aa88f7229a3de42f8815f003e0af4014829b0c124c3409386d7020a0514737905505620d3c06a815d0fda1fac36a87830aca06fc2d285610ac614d4208814b03b506d600f8f79085e0d1415e802905360abca3683c1261a49b405e82d31c861e5c3d1812d106a06d408280d5047216a4908442f82be201421782b38dae041200fc0b90c12062415e8029031e0f041ca83e307ca202c98680bd28da049cac3879d0bde1f1c95686f30992158c39282b3003e16941328980897f2944249c607091e230a0edd0770512076c1b543f588864422139c879215907ee14482850d220daa0dac3f5073e06d4142828b0e5609cc3cf81fa836b0dc40da836a84cb1adc35e80228243048400e422184424d72131c5332369050e7d68ede805309947d9804501720e542b48609041a175c2ec8143077e0d14131939b0f3a202c014957317e900a69108028828708342eb8569028a050c402842f82d627420a1c3b91bda453447b8613041a175c05c85690c120ac40a1842f077237b4433895f041a17642b4852b02d62f3a0a1c16b1a1614545b14029868a0abc1df85e9072a057c9868127098649b424980bd205200fc3758fe1208a08940df863b0b4a4ba401485f503ca01f43b48143097e04242af44c3868a0abc1ca815f261a049c93680bd205200fc0ef86eb0bea089431d92e8885f4c340ae8127261a561c3ce83e507c61bcc26184c903f6158c2d289db0e750b3e1f291c484d34b7c1344263821e0ee42fb8569041a04d42d48263103a0cbc3d1936d228e47d2132c265059d0c26247851d0c0e13d44868431028f051c4a1426584ca3de2172c2150b8a3772026c6d7009909963a9804c84570f9484a41a5814a12e2022c1a5008a0b9462b4045834a08ac05c8045100a317413288f7229a175c62f83bd1b7a5204a2d4045834a) (ReplayFast.packedGroup 6 0x1b620d9c48f0a36181432b81b309f50a3e28d85e3051e36a227ed68925c2195a1f9c3e10ba10ede318950885a7178c7bf41438286400a0fac0b5015a2fa209cc2d302721b942b2413983ea356a094c129100e1e5c30a86e50f4d015e0b083e5033a029c36a815f001e015c1bb942902710dde02b83f306ee0d9405386d509f90b861ba803f05c1060e3f186b30ade060c1db481d8b4e4d5240cc57d0a4e4f3c2b847ff8ade1acc3eb85fb009b1e2c02647f386b63fc4ae5436186c253fa230c6d9133216fa0dac3c30f7606d21c7c5d311590a0e2308b51071e336a00fc01f0505060e00f81828fdf007c57647eb803e57f23f4c01f188d1f8e00f8b5e8faf007c59e47cd803e30023dcc01f19291ebe00f8a168f4f007c5c8479f803e35523cbc01f17011e5600f8c648f1f007c651477b803e33d23b9c01f19d51d9e00f8d068eb7007c6844745803e34da38fc01f1ac51bee00f8d148de7007c60646c7803e330a359c01f169d18ee00f8cd48c6f007c66b4615803e2caa309c01f1831184600f8c488c1b007c61b460b803e2e9a304c01f17b917ee00f8b928bef007c64145e9803e2eda2ecc01f1915175e00f8c928b7f007c63845bb803e354a2d4c01f1a09163600f8d408b17007c6b6457d803e355a2b8c01f1add15be00f8b948a83007c64b4527803e312a28ac01f1a7d144600f8d428a1f007c69744dd803e2dda269c01f197112f600f8c788743007c616438f803e334c1c783a110c2215c287801f09ba2f0c669951f09790e8600f8cd30bc2043c302897f2b125304666812d029a32942ce85330292455c4f6855f0f76096c9418d9307410e3e26e8bc30a2221548a684d285f70e3c17d44d389ba2f0c4bf84d31999144600f8cd322d2143e4038cd889bb007c669818508c1134e00f8cd319b6201c00f8cd919a607261de86010ba625644308e4b02fe1e8c0e444bd92fa3312230ccdb19620d0c00f860119620ebc66983d1115645348a4817f27465abc09687a302923332227c6010fd10fee2d18562822b0454aee829108da0fec1d184bc822b0a4431c8097089e057c1d184d308c22a3c08a44d3897e113a266d57316e112fe3d3880c889f113c25ec397030d11b639895dc889f18e404b82910436113cb4b84618daa1bec0538114889f0a44aee8639039a086c04b80192bae497cae184bd035e3f9c332820a87f7086c3a2918a87f319947f343e18fc21f8c01143d780ea10da1b5ca75230d0d76274854a86af101c9169450843b08743c189091d7a44a2196d3bd18650c8600f8cb919d6134c6a143058c160c14889844921ed0c16226969e85cb17b42e742c59dde42540778f46856703b47c54295803e5832146c3a30582189c1284269a1721f3c84b4237871a1e2c2ed823728f9094e14a87311515076e1d78a5f079d064630285d082fb1eac1de908e82d70ec40c8411d803e1d6a05cc01f023901a63d5871e808b546400fcf790c123fbc02280b902d6076c0be81db02d601a400f80b902be18240c7880511ca08c6ab98cce83b701a400f8cb3008a02e40b5823100d2007c0b58045100a33742eb96c5195202e42b4826882fb175c146416b8c123fbc0ed817d02d6076c2eb8069003e02e40228cb319b617ec28a896b0c22304c47b914d04a61dea0b5c1db0bae01a400f80b902be05ac5aa41db8c123fbc0ed80b902be0aca0edc2c500d2007c05c80451966336c66e851505fe03f430988f7229a076c3bd42c580d2007c05c815f16aa0aceab982b2841b123c98e41db91ee45342fd80b9008a08340ed406994b601a214bc76103610a36182823084d31cc428e848f05361edc1cc83c10be20d240e693e715160a1c0718371005a390c0bc83f11076588414b84dc84630414059c15f0e6202ca0bec5d70172057c0b5c6d70b1501a605c815f0dae0414ab9806882b3057c472406982b205ac05c815f02fa2394034417d889e05620b5c1590172057c7d9817d046205ac1c685d7017201142fb96ad11f245543f587ed0daa150413483d70f2909a602280b90a8209a2118c17d02b2175c190417d9f66056405c815f02fa05ac1c685d7017201142fb96ad04a623e447d915510a21fac3f686d504d20f5c09a872f0462351a134d6ad11f6214405c81350e5e30cc118c08b0c1a0b140ab417d8172057c5cc816b0bae02e402296ad04a623e40be8b3082d71b5c0344159817201140ac82311f66201413485010a22352424787312a060414146816b1a1d0a3605c880504d2123c2888d490a020114398801f0be21edc205962110760a5a134c80504d202e40af861311ee453414688e502090a36022828d20a908c60ac80b90be201147d982310a0214542888d71091e351c3ef840b097e04140b582e507f108c6118832c84d309a4687432d8172057c1598569026a05141a082ce846336141fd861311f621442b4804504620d0409a94ed0ee6351a118c6130ad2007c02280b905fe03f40ed415982b208c45b8415981722e6c0ac87df091e1e3c3d6415982b214045b88b9b1732143c5be82e5808a007c05c82ff01fa123c21a85bf052f0a5c1a481cd040e082423e8a9c82b305645b28269a37213320acc159003e2dc45cd86b301ba03f42fd80b9008a184c47b914d041905665b88b9b173201142b480b904a62cc409a861311ee45346f688fb1052))))) (q (q (q (ReplayFast.packedGroup 6 0x352204acd3d0a220ebc1a182a123ba043c8a688ab16fa38bc619880327fa351c044c0871a6900de1c383b1079a22ac8a493c90c02453495a869d115a455442b916928aa45846d886590f0a00dc5798131025e02543d486c30969021e39c83c7101a0ebc39c83c710260d0c1e888ab229a021cac4812d1bda02ac3009149136e4e8a043c3c7075e1ce4a4a808310260d0c1e888ab229a1434458882b0dbe0e9c2f98ab102aa0354416884902f6022404380a5015202c4097869f162e30cc435876b0c4a188c91590ad05be09142b341558686076c1e888af10a222c441588ad11ae220c455914d075e525404183a70fbe14340b481550daa0cb453595310c721e0c0d181ad02320b2c65f41db86860f4445888470a1a31fc28880db094e20b405280850c4a188c200416982660464096850d078618e40e6850b03b630cc19683e902d21f120edc3af292a020c0af821703b505560bf817b0b62169c25680a501d2055458b42178c0214341d783830dca13cc0b59153124a22b406a87171106085c183408381062f6cab98be28107020c5f08609100e2f8c3048bd11c0214bc455408381062f8a0ebc5ff026a0d0431f4083810655cc5ed40838fca2c442488bdf0106182c37181d717b2033c388884b0a1a3d346d68f6483af12445ef80830c161b8c00492e317a20f94053886e81074b8c5e8860917c612445888bdf29e62ec41e0800905265394041851b091e512c08c81d706ee2192041cb1129e62ec49718bd107820a4c10d95d3128e00245ec80832b962f0437584c3a8960462248c60925c620245e843018bfa0c02230c3c71eba02aa08cc11919be1dcc230880719dd118608c8cdf0ee611840c28bc888c30e4c08c8cdf16b21dcc2308ce7122e21744a9888d101233b2230ccf112fa1dca08cccf1023211841e888ab22924d3c674852f0ee511861e3894887b71804261411987560ec467841138ce600ac9018491082d03662f480d90a821f943eb80d7101503660af82bd0b7e11842ec85490bb6238206bc565100a1ee41c682bd0c020ef43ed87af28962004ab9879502be17641df860711d2251c4a6914d22920d4c12c88a110a2233ca2d817f2792392c25e84190bee036406b812f0d0a1e9404585070226114c08c86ad07b60d242a686c50c8523a645b85db11ca17da470c6d70bed17a6a0a85e890031b642f48805282a1ee2115c3e3045512361e4848d144d13861ca84e089530eec25488008ecf18044fc45a98b52063a2ebd44b0c6d16a628a88050ae2512c3b3458b876a227c10995aa8a2b162c28a944b0b5114560c7880b05ee2384141858b068255cc17381890a2a56bc2eb45158a6651f406d8863227221443d18607095e16442cd859f025a53b428a48e181720bda393c3e5212d0fd6b2b83f50e4e3c4246fc003219a1cf485b48dd8c6a269246cd02b2071235637993af0d8d2346860873d2185230eafb860c916b15c44048d708323178c2478190914b0a6483441f5844e07d419a484b844e212ca1c80ad17b1223e34a93e49113009c43c488590f22412440c689267921e60d5805322ad212e425943890cb1784836485f85ee116c6a293cf185d041e2ce8067020e4b2242dc3a32a8d2166269878b0b19212e05780b10c1520ee3dd92d8903b1f6c3ec8570902f05bcb4782f48dfb1bf484d47a7858e4f1a3d0c3471ca5002e37f800a8eef0ebca588dec8e4f110478d43f5889a0fd233dd085211615ac7f943678bca0d9a262c4c5102e216c4c644a1a1ae437c2508f568b7b168c8c345bb8ce6191a262c817098a112421d8f12898b3c2c22190ec88b7356c22d944b19ed116e2dd84c51a3e19ec6ac85bd1ab607cc22d467b8b7613144038d1e8b7b131468f82830b76201c6ac8185282a2f9a262c4c51a9a38ec6ad44c59ab6180429985bb0b3a180c17b83431362512c74e8c8519ee22ac27995e11871116e0c28be6863f0e14a23430186861eac1d888b485ef0bdc18f80dd060226645b6431f863e2db4180c2f706022e5c3d381850f410c7e3d38603063d0c363c584c481f70f0c07d43018f4e0c0406e8603061a2db418fc2f70a6616744cf8b9886030c345b6899905ef0bdc5b0944b17310bde1418b9905ee2db43d38301061b201c3d34301972e07cc18f42f788b62cb41418b99061a2c6413a8b61055e0c0417b8b9688b72e641868b1904ea2d8414187a70f122cfc22d8a0703162e0a186c30d050619ec3d38b992ae60374301834312ee22ac29985bc861b1e9c1418b992ae60c3233dc79d172d13161c389770d3a2074456430d861a037218fc18516310c0697f8b6d03e62d84180886712be4e42180d4c116c107ee0f881fa856b013c9bd42958e4e1ddc694426f87620f0c3c481cd0de60a5458f826f1812035489c95a101ca113c3d1832f056a4f7214ac837052a18041d7808b0f122c7c237833d2c161314ad0869d11561c5c06a8300852b380414a88ab0a26141430a8827164d0a5670086af115622c412c88d1063d09be41b81db075e0d4c22788ab01720a541e741db878618041d78789039a30241c0833d2c16076c34e867b115609bc180c12d22920c04ad84837878e38ec055460b8c162eb2227c5a1089d182e9718ba10c162ea4a258b9f161653ccad78b9c889f147c22748258c020ef49e0817e8c17202430545658172) (q (ReplayFast.packedGroup 6 0x34d4407848f0261022601b8b7d018602240978fef0bca002401b8c7f075a02542b4851b091e05649a880a50f5a020c3269587197d056636a8037025e02540618739078e1c2415280a70dad04c63d68082818700dc7f78d470186020c4018037025e31fc04a8fef1a920e3c8f940c3818600dc6a381590129030e0618131010600dc0bf8095075e0d0c01b8fef02d634d40b48fef0bb60c9c787417f806e351a0b5c3af025e00dc7f78c7f197e582c455914d05aa169c2a4816990063522098c0c3026204bc01b845118fd04c601b8d34825f00dc098812f1a8e02245be412f806e04bc0b58d48826300dc0978d491fde025430183c7086a061a097c3c7030e04bc01b81311a6a49cc5be4131806e04c46a380b3012904c6004815f1fde00dc04a8603075e04bc1ef96131a6a32fc16e839f024e16742dc412f806e30cc06183c7030e3fbc01b80950c0600240af85e70746167429985d1091e125c2dc8089005a094c6a340c396fa00de0978fef078e0ec401b917b079e021e12288aa806f05fc01b812f010e32f430080c3010645b45018c7d04ea05a2061c087025e05fc65e800902be030c63e916f0985030e3008823006d021e098808301864884098808301860e1c0bf8037010e32ec3db860114063152061c38702fe00dc0c58a31196a180450180c2831704c4041868d03b504c61d88fef078e263c45588ad229204c206fc34701bd05fe1c0817f1fdd00de0978fef16f60e1c01b817f8762582c4559149067a0f1c30089991c9608bc34e4037969204bc5bd897b02fe15a40ed8343006e020a0bfc12f16f60e1c1e3817e8303200c17b412f810e0f1c097816b02aa34c20bfc301015505ae4018fee825f079c7f740ff8a360a3c9a884fd1c65021e971808707623fbc09780ff02fe53cc0b58bfb104e1d9c45581192c1609ba0bfcfef01fe2c940b5c3b103163fba097c12f16f63fbc413886c825f0ec47f7812f0ece53cc08c8c7d104e578445591b3186104be0af86d708c1021ea258119025e060459b808718e904beaf0860107620f0c3c481cd02d604bc455914d22924efc0bf8e4b06e2530a0b5c32f067e05ac6044217817213720edc2bd003e179c1cf815f00120f1c0558603024e167429983ec825f5094ae88383181102a60548155100e085a054c155042e04bc0548b7a825f055410b8809025d02a616581c9015104be10b8601025e0b54433895f2d5e076c2ce800c825f055410b812f05fa30c4617959501510bf60aa82170bc2130c16586030a66167474e8855063e0bf418580a8863f0e5c24d83e7068a59848148c7d024e547c04142fdab5e31520edc601042e055424d84c30596180c2998e9d100e251cab985e105aa53cc4308d4510be076c2ed88b705060e5c04183452cc25312165d573100e00320aac4c3042e04bc12289471156055416595d116ce53cc68b88032bee3462165c24510aa0b2c5928b4916ce1e840878127134e020a165c60101b644e43d187ab0156180c2ce88b3104632ac60f818713724c320aac217025e0914455815518da2cdc4f48bfb110e020ca648c5482ab04bc00482cb05fa05546558c1f289e45ba0aac49b010e1e240aa42fd85da2c945a4816916cd0b2e10b812f048a22acae895e1183d091630083bd229a4524ac487fd2d5e08be09687a3029202aa10bc12f0c020e8400f84dd057a085c37d8813110e0e041908a031156134425e421789ba007c3008341042e16342ed88b7128e45348a4945b05aa4f2406a89110979085e26e849b100a145429682ca825f04bc4ac8861115a085c00f95d10df60f940b8c60109ba0b5425e939102e2073408c4217825e2184ac4812d12b218041de96af0ffa1e8c0a4800d100e02aa097c49b10ae3a2c0419155275e04bc8a688ab042e089c122801f09ba574405886fb068228ec08c82fd162e563400f838909ba220c1de87db069256bc25e926b01b60854afc822f057e3dc217ec3bd10ae3a2c0419155275e04bc8a688ab042e091400f8a3b02320d04433895f021e0bf43a281250fbe1eb42578607092e20d4a5692d8848b04bc8a688ab10ae3a2c0419155275e085c433895f0c020ef4b5787fd020a1e8c1e94217877a16340c291b31a3104be10b824522aa4ebc6a2945b01aa215c74580830bda126c300831f16f60b5463e81850e62148c68c901f065a32f498681272cda1674097432d910e58c4455852f1a750c7e2c6801f0dda57d2122c21728b6035442b8e8b010618043f282450b52145426e82d5208612f2122d589025a25fc08286030b3a12bc964421790ae3a2c0419155275e09144b0882f2d0a126c18f8217030a346210bc0092b1204b4ab994c10232085c1d385ed02be041430185330b3a1eec2e888450ac10c7e39c849b0df6007c26e83078a5a0d04165c50d04550916ac4812d28b603541de93c91c964d3c38b87a3042e16343a284af2689085e0a481048317062c8d941db9a72174c6a24169823200248b7815f25fe020a0aac4d3050631546048803022904c62e9934f015504be1e38095077a553c05540a9830a020a04acd3d012a020c054831f1a3502a604a80831a7a14440548cbf022e0d0409a8a4b100e3522054cb7d012a020c69e834b0a2220244038d471a924814619829d011a0404a4b8c7e812b144404a81851a35025669e80951eba) (ReplayFast.packedGroup 6 0x79a129d2670e7e1d04862422fa12a0acc777417d82fa00fc02a862d06d611640f081df212d05f601f80550c5a0dac22b84590cee1a8c0e281df04e605f401f80550c5a0dac22b845903c219dc35181c503be3ca49cb963c843f151c48e417d807e0154316836b08b2078433b86a3038a020410f8097003a497c0bb802d045d050e0be8142843f020402a8097003a00fc316836b08b2078433b86a3038a131c10f822f82fa050c084c1091239087e04b8407262d07d60fa8c3c82633e540988ed11e55085e1a184b284270d0c5b441e794c6050a0edc79325e106f6b408ef683470c14244801e8317141400f41838a6e2654930417f8932093480f417d829e054476b4171894652120b5d0510eae1b020b4d2ab0b76105a0b3c5e50129036606c87b882b30ebc4c9415580d20372098c0ed01d63b22097c48707ea007a08ec4a11ea6127c7aa411b8906131400f4119ac0e007a04ac0b90113063c04480950ade04c40c4856f0112046c28a809502be046408e87df0dd6084c3008345077e1c8494e812d26da53f43d181bd0951046e0448119100a047208cc56f0112025408d812f023204c63c487d6823302240c4930d01320e7c04a82af068a560c0938119020a057c12e86d7208a2304066412f811202541a28189073e057c375812705c1046e3f2880a823355cc2b741078f363f1a068c5750b5e15ca04ac56f28961f8a044c18f0112025428a81890d66057c40285fb0ffe041406888b70bb623943cb40d18d66025428a88050bf60e343ec856f01121f5c1dc8183077e251c8a6914927920d24130945a811302242b740a98bfe05f204ac7391af206240c1856f10160ef404a954f0143170c72f85ed02be04143d68533095e03043038497106a166c068821e812b06242b783bd0c021ce44058d790d660d040c183bf05da0e640af8615071202243eb872127960854453895b12ba0a9c473882911160df413580a101ba04d43d58a570e464b7a044d5af0305020e0168dda806f0f641ee837c803f00dc00f818680bf148c27c4037806e201c02f8089006e007c04180a9071656648268117068216b42ee81671a66029408d82fb18620e5c04a8c7d07820a4c10d8e9323ae09440d1823f054e0b2444a88990b16214c08c812f0f66180c8e78106812b046c044801f010602a4acc8095006d046e044801f010602a4acc8b7a8153017c5a4801f0106022402f8cbd1b6200dc0568c09101232ec65f94f32b3a315204ac8091a8a53cc6a4405f80be0d141df80370bc2022400f8083001202a48b48db103e6043c052809509c226d4301859d0a665984131862507ca2df412d91d7240e3ca43758c332ca20b02054c037100e3524ab98d3b0b3a02a46998263023502a601b88070152352208dc037100e35244048d452ae634ec299859d0c0600242f086250f862deca798c7d011a124c995820d233a09c202fc089006e007c041811900be043c8b488070261017e02f8095023200dc40394f70019017e08c83b5006e1784044801f0106455c2ce85330f3a04c42ef8db100be0294430813302f600dc2ce85e10c06046412d811b0c4a0f945274131a896352208dd44b16f9022601b8807023621744a98037003e020c404813122c251543c186d5011232fc6a388f318660f8c1f28dd28113046c42a914d10ae00dc00f808312fe07240448cb68263352408d8857011232f2097c01f010634ec09a85088237046c42e895310aa452401b801f0106201c8c28d451a9204bc08c8e4b27924f2c3d187170c5231f2097d14d2981046e40480368187575caf34089a89604ba01bc189003f00dc0c2808902be007c061811902761b5c3a240c3806e137406185150a2253ccad784bc818700dc044801f100a16341c684dd018612f408d8119077e0d2428885b325120e82061c0c30232046ea258510818700dcad78510806f00dc68d80890012123cab987ac8113030c01b8d1b0112030e0c280370df604c425e83c107ca143c00f80c30bb605541d0821b023614420aac4dd01721f9442c8f73128e45348a481710a21030e01b86fb0186055428a413181861454098850e82ab20142c64131806e1bec26e801f100a16342ed85970a21030e06182170186134c26e80c30a1e00dc37d8739060d030e0c280c2825f15b408c40c3806e030c636812f29e6346a097c03716cd030e01b80c316cd03d629996be8187057c061812f006e03d400485e70c0a188c312813102aa0564655916f023204cc0b48717253a346a0b4c03709f210cc00694f71a35056601b8d111a32176c1c695cb129e236c0ac80370e2e24dc68d41598a1a1ce427d901f09f2122cb5f807506b63e740748f1882ab04c4312812f006e344468c80f50746055465581590bde5b0a0acc6050012179c05286270fe6122c3b6924725c213ea0aac12f0e7203d436e821b0012179c40b885b22b6198a098c12f006e344468c873901ea1b7430283a30012179c06a80e5005a5b0c0528627026232ac8ad946e8263572c3f98947091645343b69055001903d601b8d110a1a346460f80b107224ebc493894f0e2e211c46d860501ea0d6c06a848b0c4a13ea097c037025d030e01b80c3025f201c0448d1a8187061401b8d110dc23462044c03702aa344201bc037025e31fc1d68fef012a15a40618009011235248f983df115a))) (q (ReplayFast.packedGroup 6 0x512c1a085d90f2a0d2484d86e511c1099e0c787df04ce1504ab9944b01421e52133ca6b074e057ca4e87df07ca0f040518779151e093474c802283f756ec1e081cd07de569c1038667008607ec037872f01250986312812e84135a1c13841eda172429c11f90aa83bb4554afb41938c06453433a945a829f021c4bb411182de050a074c35d0c91036626487590345030e7cd8f9904963e7a05bd15723ca1612035c6370f1615c2030c60500c24b849b840618c0a4a5c9b7924680b7036436c403985b238ca01ac1930d120194361887710fe1d4479940318d86019434482671245000681b8111000211e4770845f206611ac81880e9207200c4088800108f23b84074903908d6385c81840318d0202da002c16f01850006311803120620444000903308ce3b8401a80e92072195401c8005122500e601c8001206603a481c8031206219542b3811109e240ac81e867d058100e601890310222000481984671dc200d407490390caa159c7bd857b00b500168d6857e800300c4818856701d2106408d8039000a03a481c868102220224030814f122646b415992b31e6a29346fc800100d601b433c92251fbe406c81d849b2c3a4abc1d1824100c605120a7c0e920721a0432a811105822364159806b00da3f7c80d81ed050240bc0ee8f4280c31a0432a88c5118e46b448a82c10a1a0af201cc59f022100c608884731dc200c48178153061500c608884731dc21164819856701d240e42a985511f5e40fc018814d0ca63f7c770806120721a0410580391e820c447bd8893207904460749039149a37e40888ee104c209e410f90332062159c29f84db09aa47e2088c14f022240bc2ce9352829f47c407490390ace09ac1259031206615447da903f0f924102088c0e9207204442b3826b270104460749039029e40c411f81112065053e4e78fdf065e03a418380730411044619780e900ea0c1c7ef91d50d460822074c0e920660adc770847d0222053c2b38221206201242ce934d0009053e3108111856e3b8410282b71dc211f4074903305e640c41108567205e04447d7814f1fbe01c49729229031200442f6808282230adc770847d0b4a181c2b480e9206629346fc81f1061a00ec80d8fdf09b2135c1778f7b207a099c088430d856e3b8423e96d285e70adc770847d0b4a29346fc8640856f0adc2b3847705e6022c04442f385e60ade31180e92066094c35b830d08e240c401a80610a2a0224076850d1ef60c5c15988c5235a0ada18bca4d1bf21a2c343868f208240f480d82811126204c39b83170da200da186c0e920661afc12942f38c42159a074c62320ca03a418d831d1ef60c343a682f2861b0c3418d90410d2a11943b28205207e1f2c817430d81d2159c8328fdf08ca0c3218ec0e90ace41947ef8465061a11948328fdf040a40bc0a788b91f5d0bce81e90411fbe035418e820503e20bcc194901b0512099c3ca431d8ace3b840768088863711942c085a4861b3b84137814d20620c2e2a98fae81d31d8426f8f7b20ca3f7c232852d0112123c074820500ea40bc183d33515d503a65268df91dc203a479a84c10a964b4a182cc3d1c0218341e380868603400c86c856b21c90bf60c2808885f755cc006423387e25a2411942f98dca062c0fa874685c30e4c1c8860a85bb1c7caf58540838f09740e3887d118e0aca16cc66920a100ae34c802a85ab07d417b42cb8bb61c92164c5e11b7d0b0621c86b0857b10e41fe42b788720ffa159c439083d0a9621c841c803f114c00f428b88aa007a13cc44b003d09d6283801e84e7144c00f426f8892007a135c447003d0986222801e84a7110c00f424b8882007a121c43f003d08fe21e801e844310ec00f421f889a007a0fac6af003d02d605a81f4843b0cfc18641118d1e04420edc5eb03b50196032888083cf1d241fc416782ce0be20efc1672645072e02984170a8e2aaa088c06d0222072a0bec6690ba905d6b11820a822f1fa484d4109822e04cc0dc85a70665028e10d839707820df2045c08b003d02060f391b1021205f401f80550c5a0dac22b81df0d4602040f286770112181405181c509f6171c3658023056e125c00e817503ba0c741bd823f037505d615b867700aa27dc929855b03764da418d823e8147079c0ba95290cee05d4051817d0112181402a85e1007e18b41b58459021207840f284e704860b0c10e41758146015401f862d06d61b2439740a382fa0224302867700aa178401f862d06d611640f391b102120784351808103ca087c36886cf2826480c29b801d0146087401f824b261e05d4067421f804614d499741e7821205f401f80550c5a0dac22b867703ce087c04441e7807e19dc02a862d06d6115c0be810903ce088422c81e501121814129824f103d094e084827902fa0224302867700aa178401f862d03be04240f381e10d46020400e85370ba21b2c011825306be59e450a81bb030e047c3414253a3760a2c754836314290886316808109920884044801d0c0a0d5429e84cb1c65079e0be8089007e19dc02a81e50c5a077c1b5817d0212079c22b821f8bc2181416c41e788ae07163b482f724ce094c4684109807e015431681e7043e00fc02a862d06d611640f086770d4607140a1803f00aa18b40f381090c5a020400e9023013e14cc97b41e782fa178404441438286) (q (ReplayFast.packedGroup 6 0xf8c4038095100a1e9c1f18005014a01843fd8e6b08f2425a025c807012a03f400082e7037e1b5409a9573068204ec167875b06924f1c84b82c70b4a3eec02584b8837f55cc31b41b5813e025c8d7418baaa6516a0c0c18b0641059e0b0801c829f04ac35c86c08257000c8cc40fb8622364a043cb8701f62e14043944b16b5021e0d88b4b010e2da417e81f3162503ee0438b69100e0222043c3c704262e1c07d8b13070a0f1c0448087284903ee0d88b4b0112057c1a18b8728962d6c0a78b850fbe03ec455942507062c9c401916f05ee1bfc59c40fb83622d2c1a18b87029e2e143ef944b16b60abcab980dd0c020e7c0af914d22925624a2d93a3279204b406a87a30e2e0b5c0c0823906e606fc11181b501f60bd409594a302cd06065c380890686053c5c28b390dfe06020a7c3c7029e02220d8c1b116d202240d38b86836302240c28b13282a201c5c240f784aa03ce59880f316460d0c04480f7029e2cba07bc0f316460d0c07b80dd01120914455942508de1f1c15f41a7810e5742079c08901e603dc06e8b31011206140e4860a81ef55cc59840f3900e2cba039c3b51b01006603985210a46022404581b105a603cc0c480d701b60f943ae839906921d8410781d3100a0064a838ece8033148c044851d0a42140400c881881e7148c04a82b30a46022428e8521011606c416980d70e7216a4280838d0fb20d0411b80db02660aa412f80f680e7148c04482d307ca06c429094f9031201cc06b80db01e6069c0ee8257026655fc7ba41a78732148c04483e50a42022c28e85010e7216a41df83490eba20140d3879f0ae20a6c30842578a46022428e81dd046f1d6c11b877a83bb0e343f283990a4602241f2851d0a420efc1a4875d034e2064a3e85b310c2077430641a784ae0954374837103c648a419140f38a46022406d839907ca0254290808b0a3a140431b86c728fa069c05888630de62144114878f22720d243d1875d04ae09540f185b681af035c2a0407385a6148c0d8851d012a1484052960125ca2014038807300ea016c16981b10a460224290808b0a020ee406d80f3034e210c8a682dd02f6181c099875b077e0d2441d89c28363148c0c482d3052e06c214dc0b1034d0a5e14d87310a4207341a48a8b052d06c616983e30a420b4c1cc85ed0e620a6c54581950a46022428e815f012a022c3b08009056606c41a096db12e23bec780823f230e3be2169c523031d08a6099962680832c5c45e8821069a424c0209078844b498c49441eda53609ec29d819d12162c5c40641c7a14e42e40f6826b09be42b2002cf47000a3eea0cad2e5032903c60d180f10a5905c6112931f25e50326001905080db3ac411440619e8e42540758f8a8083025c347806d038e039a01ac27304ea116a00cc60101162872001c3330032000c33286250c46445200cc6bb0032188c333866506590066199862506660c9c01a80030cd619a433286670d761af4327856705a6032440690ef2232010482e8871117e06ac2b18171030a0b7c00c800523ce4ae403040c98cca19a419982d30cd6000c2b380c906ce201c06790ef063e3d82199c6650cce1aec19643278cca199c35d8327065b202c409839b2b090c9e01a80030c4a436a18fc4a504cf08b4094418d8c423bda0b8c041080903a68778f150486440a01ac201040a000c33486bd031a429471b90ad1dea38e418f90651fee05347de803509da099a01ac18d0402000c33482050d7a42b471b90a5063e19ac0008667216a3bd48328ff7029a3ef4327866503de41ec2a78e3901d23e348588171006a42ca133c4e7007506361f186bb031a188410082050cd21aec35e82670c4a063640a80c903190c7e77a82432151000e35e86bb00060c7c190c45b04ea0bda18fc6650cd2140435d800305a61452182c26f0c463c720efc623217504a61828c208007077c3f286bd031609cc28086690cca199c190831f064e003433286bb0c6618c431a8b870f7a1eac0018129072e0a74547873711bd0c9e0d58088863f062c13980890a020c7c0448f5d035602aa190c6bd04e60224280832083bf1af40c582730a0219a433281df0112201c1698b8483bf1af413980890d7a062c13985010cd2199418f86690cca199c1908b8503be2d2c5c3963103560b9a190c6690cca0b4a18fc2d316d10c76278811a80f301e41034317843e0c5a18dc1f51d490c5e7ea814d20290c4674a821f1d4909e613c831104de09ac7804279a1a23bf413c90dc86233be410f90d4861b192c691430b9e3a094c8854307a1f209e489242f384de43e20b8c567293e0104783411d894205c408e42bf870a0e0c30542bda22a441ca119010856f3d9c89284a3222509c678a85f91e39099e85390ad04de3bda114cec5120e17d20fdc51d04121b5a0ecc9f3031e009e138826714d602541f2822903b218dcab982e7293a009a0ecd49d012a03f45358229056e0f041a08349039a524cad383ef040e07ec1329600804f1e643c98027049a07643dd83e30e0d0adead785268453145404a80fd02be02241f182b30fd60adc1c48001068238ac84d94930dca08b411489451f760afc44f8891108625644308ded05ce0af436b857c857b4f24ac4873d029a03e215bc6132896149a159c5d70f1d09c604a826702be27cc28a818f0a821b643e683e52ae6) (ReplayFast.packedGroup 6 0x63c01d801b07ca01860fd881880b7036c12e803b031e0f94022818900a20d2400080630036018438b89e1033e44dc829881880a3000400680b900a2016c1a0863680b7063c0228001017256bc02d80db2a2d014600080b900a2016c95f886310a2063c0c48005054501460c78045000200ec05c87312b5e18a42b886370f46075a022c03b0e7216a43f28045001a181c05c82b300c6006c02886130eb601e44a3914d2292140c450825928b64f243bd84330862035438b80b104ea07dc245965280f3063c01d801b0c261ce42d483e5275e07ec3bd405180761ce42d4818f031202e402882b280c7006401d404b87de564cad34001831e00040c4401b8076063c0258189000202e40d2805b01b600641f283492512001400d86370d8e180489b9517143a1c5c082827500c3181ca4684250d7e2604947401b809600ec0c78189000202e40d2805b07720f941a4806101b60064944881d000a0efca22839700c615f40358341213e08ac7778f8b04ea0244047801b248a0a34294962480c70e3406d818f0096062400283bf072e0f94a3e818b2272218405287a322aa35ac89a95f480c300ec0c7804b0312000405c81a500b6036c00c9289000a0f9439c88b50c761e7ca8b860128fa062c1a08105143a219c0528eef04ea257c19b847305d5012e0c7803b0e7216a405c82b303124a24025805185520e34002807902660144426815a80a304cc3f287d90172063c1f2825f00b60f042c5404b831e00ec39c85a901720acc1f2877b0eb6176c45b8947229a51f41748794808b02e403c818f0ad21fbc0a280450f8213aa01dc189018e063a002c3e5007601840a283e3000a02140a1816f00960142030c005010a0d24031806100970014042808302e6012c0de406386920014042805100c6012c0b9963c80c70d24002808500c1012e002803b0732012c3da817880a30b3c0028185007605443f783490e4d001601d8001001a04d401d80e301ca00140c2808506920f9404a806301e249ec03e805081e30e649ad406381ca061404a8349000a00ec045808500020e640af817702de03c404a834907e2022c04280fd01da018c0a9822f0a421464388811680c70d247de8dc508ee25c410781bb039a186c03140fd9f16054c7b740f187e224cc93481cd091e1464b10820681c70f9404582cf02a63e9c071855508ee3ff43e78ffa81cb061401d80b9028a1fbc03c82ce800b0f8c002818501161484063c001101501e61a0833b0f1d009e108822f058a2604127906924d5001614e8185012a02140138151029a0b1405280c70009009e14e803b004e05140718153059d009e14e80010076021403c815301c6039401393fd022a24ca072c11f02de408c79440e39fee3e9c077816f1e5d01e614e80010076021411782c5018e04544998ff4807700ec2cf808a8077061405c83e5011600ec042834900f2038c02881cd12cd0146103820f00a24f5a071c34907ca020e042963c80f300ec03c808b030a0f9405c800105ca0efc1cc815f02de14cc4f6929b29ce0c643dd890107c20df203cc08507ca0f8c025806182de58f2025c08529b100ee04283e50076012c0b794d88097061404580b900020b9201dc185011602e4000804b0076551429d860f253500ee1f2803a8097022c43489ec80770214b1d40279ede03b47de40018fbe057c403806107ca009c12e83c103b21fc400087050146086c07280e30076189c15c8719049a0744143403b8be6020a000c807100a145404a81c907ca201c04a80fd00020f8c013825d03b21fc436a8061100a14542f98399213e198401d806f032a012c83c86fd08ea11ec2349091045618ac849404b850207c484e847904d100ee403802704ba07643f883e507c6427c04a80fd000201844028207050209dc373897103a20acc45482c71f7605bc1628477212d009e1f28061100e201428a809500761fc4013804b01fa53cc29383e30392524c935806f00f1012e40388050a2a01840b68095009614341cc83e500761fc4a8380770fbe072411582cf09b204d43d6403b8be60e6401d87f6809715f4a7985f68077012c09d8807012a201428a81c907c61bd4030816d07ca17cc1cc803b02f249ac25b8078807717cc3ef815f02de0b1427184d91cd617442ac803b0a6a0994078413b900e025440285150392018400d83e50fbe01bc073809f0de21eb481183e30141012e030801b07ca201c4028515012a1f7c1f1804b00de039c04f86f10f5a408c0e480a1826a3fd2025c3e300c2006cb2d83e5100e201428a80950be61f7c0af804b24d21f740e48b17058a138c26c84df0de21eb42e8803b204614d43de830080970f940af86d700950186403880500c2009c06d8807012a201428a83e507c607247c5406180c21c144038095100a14540e481dd0142036c09d41dd87ca0f8c7c5413b900e1f7c09d40a1900e201428a80610e0a53cc050413b82be150436e84b101462b040df82b9049902864038399014204ec1e086dd09622b0410d824d2ad606fe36d81cf003904eea25879481431f7cab980a080c3201c04a80fd0daa201428a83e5000204ec3a981c9037e0f8c9e382c7000a029403087fb1cd611e423d8268837f201c4028515012a06fa0e4c341037f18dc15994f32b5e1b6209dc807012a03f41f280010daa0b9c02581bf0682)))) (q (q (ReplayFast.packedGroup 6 0x1d8c09441d3810e02c403c808b1e2900ce75d9187019202c403c827103a6440c7b08567222e4454116865d0d0e075412a876303d604ac843911b040200cc17890da83ab022c07941d38616094c2518f5e83a3128c88541298b8a095409441cf813a032427a40e981d2073c78482211e21073e074825304de43aa0e4c99d2d2506fe84182ef05e2405a0b3c0fd02c6059c106416380c6058c8c441bd837600ec2e3898281eb03f407a41bb81fa00ec09582ba831f45249e48717031d06d6299819083674464893826b21f503d605080f48133033c04c9144835742ac8568221214d069e0d390ef21d6092c87b41a7834e440c11f9112834f08841359108800306d4000419f834e00020c6c18d0001066e1828000807300e40004193859200020c8cf3b0001063e0c98000816f02dc000418b848a000207fc0ff000106264448000830b21e40004183910a00020c0d247000105de432800082e706440004171851e00020b6c44f000105a60d9800082a30fec000414b884600020a4c97d0001051e407800082830524000413b8b320002099c65700010466386800080cf019c0004117904e0002088c1ab000104368ab8000820736a400040fd8c060002078c5a3000103962d0800081c7200c00040d790120002063c807000102e629280008167146c00040a18c3a000204ec619000101ae2f3800080d3179400040638bc6000202fc1df000101660008605049a0b0c3954041828e2dc2017c0010a36178c3818578804f000401783a30436057c0e68059008254dc3f0877d06fa09fc13e80271066017a013c001005e073c0e68059004e0104a9b8063237a14e40e895b705221b6c72a8069051a02040d54069805e0734020953703a256dc931406380020e8c10d96c30c4e150cab5858f04fe09f402f4041804e016401781cf039a0104031806903a20e8c1ea406980020e8cb6186270a761f84378929b0b71018e0008603237a4af2020c0010b3a009e0008059005e0a440e6804507464c5403184ab03ca07840f18623028a02ac4108069008220c40134063805e016498a81cd028a073c02283a30c4e01ac04e834d00c502760e6814503a2078ca98819b0a7a0ae4993810c80d701ac0e88291033654c40f28a8f0002052c30f876880d714f415c87810aaa0432031d3270285018600084251ce9017628f800080b300bc0e78291039a1b6c02283a30436057c410834d00c201742e385c906fa09f438e853b00b101760008045052200bc0e681d1039e1b6c02e87c10b3a000401781cd008a1b6c14881cf03a20174a9b87c10c0656dc031859324c60502031c02f039a1f04022858f00c6203202ec001069a208403581450c0602242c8809d0c4a017204ec08108ba4bbc108405d884a0172035c0010bce057c02c86030b2a166c2d08093001200ec2e88211091e15dc2de827880c300bc0e68045069a20840e881cf0746086c1b48375062a018443986dd037d0186000829107465b0c31382b90f7e052402c405d812600ec13c405980b202aa017c06b008a0d3402e802f013a018435f84be80c301ac022834d00ba0274148802f0746086c05089a3050e456c3ac80608163189400040a1800201ac03c805d008a0d340a18291040e4ff48c385e713460a244e49544810700042f3815f123a3952030d3272315017603c802f00d61b6c02e80612a1a01c408182e50125018602e86db0a661fe202ec00104360a4436d85e702be0174231806106de020c3b882888107000430285e70db6118c10d806106de1b740af84f109ce060c2e8405d80d601141a6804500d601064108082805f0004017806b00ba0a44022808900c654340508a6b020609b403880930c4a200c0f6842524de010414440a1aa1a040c3f8887a81131674000406380ba000425796ca80bb01141a6882101560a4402cc145014100be0008623000202240358045069a208417f83a310060974041856900c61b6c1488207012a019c349812b0f7e56dc0ed92630c8e01740a09545096e01641179093054a232443f883908063ba47a2802f0a2d0256b658000810702ac0a287c10601018e0008063025e147c0414089800201ac022834d10060224977809c811301ac022834d01121a5404e4089800202240358045069a0e8c04a86db05221b742148423003a05143e0811123161e1c3f895da80d301a409a9006813b0a4410740958002168c044c00100d601141a6882105fe200c0418089115209e431090e105aa022c77f40898002020c1a688210d2a189413c408380020e8c72f816880fb1884000406b859a0f0c03584be80f3188c0004035806a0604043406b8e621dfa031c485023101866e5828680b7473400040518002188c025c261000101160c280018002022201dc0030d81006e3d187d0800b458c007937a8003063c01d801b01720f9402283bf00020d240288189000a016c06b87312b5e02cc0e693e700d6149c31b857d00960d040588f59255e3c0a02dc03b031e0f940228051069200041df80630036097406d805b00c20dc43039139226e1e8c38b8325013a05c48ef81d503a61254b29405b81b60ee412e803b031e01140c48399288a0144000881d077e006c05c852900b6002401b82a700f251f489b88610e2e01f404186112bf218ea041d155003602e446a95f9118501f62f8830880f3) (q (ReplayFast.packedGroup 6 0x4ea054c049000607c41028ee323320ca2053cee30092000c102814f0092080c0a28ff9026a02aa037c121006501260588079034d010e024800f083201240548043127a00ca021c049021602a40248045264e106400c92e500de498402180790325012605484190032027494b806f269a012405340a988320064069811b00c6027427a848f252e1d2426780a909390196043955f01e61bb4032411b8236106400c81a88237034c334966b02171064007803281a7106400c8079025d01de03b8145078e0d0c09680d5030e24cc07181a509fe042a03bc343078e01dc09680d501c603940c3811b069e0d441c0838709fe337414f80d3036e06b40bd917d051a218c4dc853b113a4a6cabc8d0e823704b41a180d5021750941d794588153057c051c037030d006e1a080e301460ebcb0588ab115e453441480a91aba477410e878b020a04b400d81408153028c1d7960b1156453400c897f031e0412051c1b101ae0d04071873914f63484691878b0146062c082884d1272251c91383bd0c02423c3ea87a30f4a19fc3288141025a4a740ad86c3011614c448982c0814726646908d230f1602a204bc3430eed015e1188cdc806f025c02280a32c3a032c027817101460114b0e80d72a5e033c06380970196013c354811b02160ecc02b821b257219941e283e300f200dc18a8142823702749a481f90235042e0f3831c81470114051810b03a601bc338926b0e6a07420e9c10b09e2028c26481a980f203a624080e88217028c2478045013a04ec486807b0782015c085867103d2074c03c80c703520f741f283e30d9a4bac37391bf0285074e05184c90276011404e848f121a042c338817180f2068a085c3c100f6090412491cf03a1028e2478045013a017c0b8804f01462434022817100be013c051926b00de13c403c812f0e5e0b62051c05720160674051810b02e507461e08397018a034c37b956b0339071e7d2825483670e5c18741ab856224d20d0c0d50265066e34a803a832b00ec064869727a506268c3820a811b14cc0dd808c830b013c90b416b811e04ba0a9c65b281a1ef20a6d18701ef171407b4129813a1c6a090c0e9056a04ba076c0eb01da3b32089ce1b0132032a07ec0c7030d0386247809d0b5604ea053d2e500b5023604480b3034500fe1cb82930436094401f8e930daa0f04168808c80fb128c13340398162445401c830a80cb0194058807d04a601e488a4065807202c4032910680fb00e40588f1900cb01e41854039816200e403c80a680bf018c0598f7e8073001c03e805f007a018c059848f1f020194892906d0c9200e2032c0b301fa3e0201ec07d007a017e7598e7d0cd20f1201ec0b100be00f4879807905e500f604e807d000e00f40bb8007000a02842e8853f224900f68c3807d09d2139c0708eb1000a44942a8855320ea3e8c898908d22663f64032915f0079038624a84e709d201f42188089224a461c334937b0342013c0c481850eea494c8cb876304aa3ca42e280f280bf01f47868f2525de1d8c02f407d80fa01e478e407d843e044c09480891d6204848c385530142154429f807d1fa6053410f8419000e3a7c844856722420af448e803d0d363e74435911f10ea0382090c007024104a610f80b12229048603e8e9f01f9044e10f86a7060e01f487940fd8a7e05ca033c079221d004e0098f23040642fa009d10f048603f412990fd21ca446c9bd934102fa004c03381131ed63f5c896814d202e07bc811908b0aae3e82089c74f008d03f6121815321fa05f47eb40b782c214dc990409f81fa028429985d1013e01dc41a8113002e02da07dc9ad0045030e03d8649086e0c5c318809d0395029e0cd9114808f1a4401d400f8162003c04e80c3019201e402380e91dd61d6401d89730fe24692023c00f018619943ac809d014202c49a4870f0e160e94063816b00de06540c3400f813a028405880790daa0024094800f0fe2048407d8075112e10dc97089730ebe18f40538047038e407a07dc1211d62003c3f88129013a0284058807901f6068c8c385452d7e1d7c1054121801e1fc43368129014202c403c80e701f6068c77592ab01ea030406b871310b6061a073c09d014201e412d40478ba250cc0c884970241003e09480b100f2003c318866f034601d40888436801f011c3af874b01c604a405080b100f2003c03a81ab209e039a0d5c1831d61039e03c80b1014204a402380e30e961d7c0078897030602c403c807501c6028421b888f01ce407c2ae40e7a9f24b940d5400f8346461c95591d91e4e060c008800f203e3ac421b888f01ce06ae255835f0efd011e094809d016201e402381a31dd64aac0c194db0026003c97084fb006a408c7e84047806a02c403a80a100f200240d5832b0b1e38a43fc92e5008e074438881b30b0e0d9440d941e83a3031c156818683671c2c7f3894a835704a4058807908ba06cc88d87c9222504a634a92fc818702c403c81a7112e0142019c0b100f2030c16f803300a20adc02484170ce606ac0e9824b03a1030e09480c303aa080c0588079215907560618129016201e40d38049082e19cc0d5d0ad016201e40ff9270818704a404380b100f206ac0d3804903a603ac9a680c283a73d7c1258f66835700d409480b100f23aec3b181aa825302c403c80e9025e461c0e9803501ae) (ReplayFast.packedGroup 6 0x53c44ac829f035a51dc5e985db073a256c44e9155077609541b086d50fda1f9c1a88783144e0b8c1a38bc6807301e400186bf003200e2030c02b00020a7c03c80d700061afc00c8b7117ae348ca0a892d19661b540d68113295100e670d80ca80570004011825d00220b9c06b83a3009e2dc4691852b257e176c430886322aa227441488b71966049c00081ad00220b9c06b87a1091a339200ec01105ce17f400186bf0726245c49688550daa45249d480388003004417380d700c20044173802300f2038c06b80030d7e0064015801d009e34b49e780db026a348c2038065034611fc03f808f00023dda027c0112ae60b9a00ec02b0046035ca27807901c6000c35f801901c200745ea93cf17a612e40698e1b250d0076015802300f2038c06b80030032013c00e8d2c809f00ac0568023042a004417380e301ae000ca78895910ae220c9038917046a10bc690402b80220b9c06b84cc8047004417380d7099a00ac011801105ce035c0278061aae6309a027c299002201e406b846d0f820a5485f402380061afc01582990e620214011809d00061afc03c82270032207c06b806129be348a011c09d00061afc042873101ae55dc24784f50df21bbc21380230066061c027819c80c3004417387ab00f2038c0a990be8057004417380d72ae631ca00ed3cf02e100460088755053201e409f800280230044001802b003a042c03b800280230044001802b003200740d585cd01ae513c0718869017a1a9449a86bf010a0184074916b075204343c186d5025a0354041807d021634b203ec5db00f9020e00180d7289e1b5c0858d2280fb1f9c4a3914d02f5007604e81430a66004401580790006007409182db01050046015801100fa01e400186bf00c204fc39680ec80fb01f494640118006004429d813d13bd00460e6802b00fa067403c80030d7e00640088091034647a410540ed813a035ca2780a10006103429983f280fb01e400186bf003210b40b5402b805610ac001402b828601e400186bf003210940c7805500c204fc03e87290302228c0158497011e20d411240e9813a19bc06b944f0142038c00184070a661392070c0e301ae1c5417082bf17a9000e06b800281b305540c540d3813a12749f740038006061a061c07900f5001605080048183017411e40bd8142173a05cc08901e902de0318166813f018c249409381660382042c019114901f602e827a80f711fc0d3406181ca0182037c0c7116901ae044826280cf0284060406581e21dba02ac05d0255013e05c840a80870284a0b403d820a2faa01cc0190ed100ce0b080d2806302240da401d8112025200dc06b10b500160788356800701e40af80050252001403280030036104c758845d036e007498681030ebe1c040ba401d813a00640328003000a006c22e8f151d623bb42098009017a036405b801d007201ec76980311e3e1d5477b401b8036123c02d89d90065006e00c81cf034d001600180430032019400285c7003600cc01e81a70ec642aa01ec09d0032003c1eb824700ea229434d812f012500ce04e804300323c440d1874d0b55006e002800300d600640078065008a0fdc8c385470a8a006c019817908ba00f41d18f151d9a01f4772401b808659ac31888dd0cd2006c1eb910900ce1f24886401b9e423c8c3e48f1a800b000c007810500ca006c027918707ee01ac00c800f020a0024071804502be00cc758845d123a001401e820b1e2a3b4c07681be8037006407180450322049c0b782df0036331c7ae8cac8007027403580190012038c0af80e70a6626244eb800f000606d40d180e9022205bc3b1806f00a9000e4eb85330006013e0b7804f0325000e4eb80e70032003c2998065000602141388086810b01ac00c805102be002448e8f1501da3b4a001c09d261a039c035801913ae003c0af85331312002407180030ec605f40c1823b00aa409c037c91d1e510196037815f00120194035884080cb0274042808b00de027c044801902be01ac299898901c6011400780c3034610cc060849709ce00b40e281930b72043414f841506fe0e7c25d8065042e16545b783db1735030e04e808500de0224007808b013e057c03585331312038c0018763030601540b781850abd015604e8533011201ac98684211166125c01681930abe015407b409f8032022402880e90d6a1d343b18759013e04840a6409f811202542999027003200240af8413013e13e2037c08502be01e4061812900a21d6400c806e8187027400c807901c6022c06e8085008a3ac40618087001e00e40df81890e9a00142d582df0b8e05bc0c84189803206240d141bf810e0a7c07986ed16de38ec5cd40c3813a01e40428019036e068c208800902be05cc24e81cb0a6e407c03f80c31fa106de00c874d01c106c638483ea835302c47e841a58162444a0c7c05d2b9900c639e803083170b9c09a83e5028a1f047ff4171861a34b20b6c0791e29053e944814381ae061a09fc09d0032109445d948d251e04fc49a412facb613ea095c0e52acd023e048808f0039046e2998089011607d407381bb1e35042e1de816c81a71f8429e8172815301e47fc40a7ac5a4152009c04903e2029c02380d300260ecc89196010065004e024812b01a6004c02380a903e208141018ee329f20b9c33d907d037e20fa069c049008e))) (q (ReplayFast.packedGroup 6 0xd4c08a816500d60334039803f01aa261c02a4047ad5e492408a806a804745248a68023001a57acb5780608047453402e80e506a6109405680d500c20ee40bd812d0129003e0088aaf053a007c023800f01160632007c39702ca24f414e802300ea003c0d784630091003e0b2893d053a003c12a4075a30e036a023c397003e0594023918700ea24f414e80da80eb022c01a816c808f022c01a801f02da059449e829d0046030c03a800f1355008e14e81fd01b9007e0b280fc80232abc0638011003e019c0a39415109e010c01180df011608a4035401f808e008c0a388cd0166059404580d103ea007c145841907ee04cc051805a808f004405980c7072e059414e804705ce17fc09a801d011603440fa80bd193a086c06c95e51e2e48a4807401d891e02cc25c83eb0146031400e80be808f00540004011829255cc173810b000255cc173810b0012512c24780b3018e018c023829d2b5e0d24008807900fa034c89b91390e2e3e5c04194f92cbe026cb1e40cd80860424035405999922f1404680428007125c24a92a50006103401580050f8e009c02c80cd0e8502be3ef802a800b24d40574001800a000408d40dd800206ca06dc001038d004e000801281b300040ca40d78002066a069c001037902e600080b88077000401d4035800200d2068c2730009022e0458004819724b400240c180020eda05fc00102d102f650e8004816f000409c40af8002030204ec09d269102b600089a0814304c4002409f8d42001204dc09d12d102662008004812316cc002408f8da60012046d59500090226a8f8004810f53cc0024085a8fa0012041c09d12190206902800480ff02b4002407d81b6001203dc0af000901de075800480db1434002406b80023432034c0011a55019e0008d7080c3000464d405f81f2001202cc0010e1d0146000870a809f0004388404d81de0012025c0011021011e0008d0a807b000401e404380020a0a020c001189900e60008c4e806700045dc402f80022fc2012c00117e50066000845a8023000464c400b82be0042002c0190a660004002807905ee002c01a80248017042c0054025800207d40dd81a480330064005c001000a021c17b800b018e2e6c370804507c60f9458d8ba3282a029419a858316a9002e0058b70802345bc013400b80f2002c04b80dc801702740088533004a10c42c887bb16ca002c0174025804a00be1e3802b80022032012c3c7030e02741e380250fbe14cc050815f074e174401588452b0900ae00085330d96010c98880fa804b00445b2800b800200140088343078e021c17b800b033e2c3c3e38b4480230f1c00880ab005600bc176834325c60004299808905ee1f1c1a68027004a277c49a80c0805f000407982f7000a021c1d583431c5e22c441582f9078e0044055802b05da4b8c3e3834d013a00043ef80690a66057c2e883a7000a021c02e8067092e0d644ef84ef254a1c3c06695850e760472015c001000a0bdc043810728962e6a008c02b00020eac17b802f00661ec4002813706620d0c0438a2706060d440cc82ab03820ce445588af043220a41e480110fa500ce000800506860bdc1658086805f000400281370f620eac1a182f7010e0cc41658001026e1ec41d5834305ee00bc1e588ab115e226c4718829144e0c0c06883c90fa60aac20186ab0b6900be1d58351144e00ae44e88af227d0046355841a800f00044c2927500f50016000807900220f1c17b880d000a001c381802a800f02743ef80b3091e018c02f800702ee065c9018a6b01fd001e0008e95000e1cf43a08eab008e3a92015c00100220f1c40687df0056513c0b9402b8002027400883c700f2203438487f10fea00143ef80b3091e172c29a817f005615648ec8f868057016c0f48562800b0004059848f097200bc3978407036200143f881db0ac607a40bf401d813a02cc99587350e66123c27b8063085202fc1bb803300b21bdc204805e803355cc06e40118022007400c84cd01b90066008801d16e2042c008801d0012006200ec02b01ba55cc00e402b80f2000400e80b105ee000408581bd06361b5a012c00103ea06ec870401d803a031c5cd401d800202740228b1b003a00941df941500122d5404480e70a660e54157806b068a02340dd8163204a014441a80810a15007606e80451636031c5cd941500462d540368395055e0d14723886103424152008c011003a2d9419d80d90162000401282f703ea00041f18079037a4382012c0c7008a2e6c58d802381e2009200ec01116e10066a27886e80230044a27801100320024322801100810066008810b00820372008c0d90022006409d80790391006606c80b3084a10cc004853306da0f941bb4011a54a004421284330b12002405b4011a54a04ec09989352a8a027c29d8033001224a44694003800214cc04492290376012a000c00100060e1c00882e71e7a0d0c00040038002004417380e30006013c4cc8cdc800700040018011106d000e000801105ce038c1a182a1075e37b479e810f10c60d4427f87a1113a197a000c01105ce038c06b80012ae634b2000c001029e000414f802300220b9c06b802b00c20eec0268003168e32b400e8bbe800702740158001053e01e400186bf003206b403b862f0072026c04c874b09f501de01580d700020044173802300c2) (q (ReplayFast.packedGroup 5 0x125c01388350009003602280af00ba1bc44f68359092e005c1bc400780ba1cbc03284b901e2057421480070275000600180d10116003c06b80c9027600042b4800d1d7601e4009400d816205b2000c00300120004082400980060024008800d001e032404982e7001e00ec34b80c9011603442ff9573012e02f45eb8015016a033c00c401587662ef2006c05d01fa00dc0068135002a007c0c383e50039007e02e8015030e0f940548233097100560c383e500f22fa403690ac8023000c004801101fa042c0c3805d17ea00545f483e500da1b8404f80b9216100460008002801f03440fa80790349000e0048003030e003c012810b2896012cad780330022031c0174011a896012c1df807d22721e8c008812d02810046042886310a2512c025808b104a055c1978341021e010c3d0860b05c20242007c03d2ae60092001c04502be003c05580110686007c02e842501ca02bc00a835902ee27b424b80170062103c0014017a64e049c092802d002e0c4c03880a0800720d4001401f808a022c0088343004605641c08043024e007a011c08b00220d0c1d7800f0156057c087801f0086582c457885102b604b436b8079006a039c0d4401f8232029404580110686003c055815f07a222c4423805f0dae00d2008c00f0156057c034810b01161b5c0588079006a039c78a400faae6025c0344009801e05940088187003e059401180c7007207d406880090166018c07f808b018200ec7b187911e2d00e60b2801f018e008c0318009001a03fcab986d51746019a004c009091e02cc1f2820902ed008e00f807f0046034401c40238046007c03f80398072052406380408047007c052805b07ee07d4011808b0515008e03f88cb119a045c0a380c718a1007e0b280cf006a2abc0458019016a01ec03f86012896305405e95af17f9006601a807901623d82008c00f003e2abc008848f253200440b28015001a08cc1f2813501510046008807b02ca033c027805d006e02dc7b280cb00da01ba008c019006e35740408c3c801f004400f800f155e008c01bc10b05f5008e01f801f004600dca0a8c89199201f41dc83e307ca04044308ded02f61704006403f806e50540b2959d0c2e016201bc01f0046059401f803705f6357201fc019190e021c6ae402380ba007c0b2807b0046011c024800d01ca109401f80ad00da54bc1f28f48809317fcab9806f011e3272023c0230bba007c0b28037001a04d40dc861700ad00de149809f0782086c1cb805d084a00dc02a8285107a0c541be40378526086c1cb86a9006e02744808050807f042c0334023803e02240468855229a45240118047001a) (ReplayFast.packedGroup 3 0x300120004002878d0e5e12e420380070fe205bc0a84005800a025cab981350ad2017407880450016049c08f9327001a40340078f3100da01346568341014d00369938f83204602640368d228017011405780f1026a15a402e801107464d6c05d800d028a002c0e18d2318e601b403e8f9a801b04d40064011801a01140108b170055003e0228079264e403403b8f30801b011403c8d2300da4032002c105021600a4022802b001e001400683410f8e32ca002c045000a00aa007c04500560d0c0068005800a09b400d805302950016022802b015e039437889ed0f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39634 : (runProg 6 (evenMask 217) (s39634,get4 s39634 0) p39634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,Z7345,(R u1 Z3 1)⟩,⟨(R u84 Z1033 84),Z4378,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6362,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3527,(R Z7576 u24 24),(R u65 Z130 65)⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨Z1866,Z5553,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3763,Z7761,(R u1 Z420 1)⟩,⟨Z1383,(R Z4719 u127 127),Z1383,Z1383⟩,⟨Z2030,Z5696,Z2030,Z2030⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4014 u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1501 29),(R Z4871 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2223,(R Z5982 u24 24),Z2223,Z2223⟩,⟨Z2942,(R Z7088 u44 44),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,Z7492,(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z4414,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨(R u80 Z2479 80),Z6430,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R Z7641 u24 24),(R u65 Z239 65)⟩,⟨Z1242,Z4567,Z1242,Z1242⟩,⟨Z1937,Z5592,Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3823,Z7809,(R u106 Z495 106)⟩,⟨Z1406,(R Z4801 u72 72),Z1406,Z1406⟩,⟨(R u103 Z2062 103),Z5723,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,(R Z6866 u44 44),Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4046 u72 72) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5091,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,⟨(R Z2994 u124 124),(R Z7156 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R Z7510 u24 24),(R u1 Z45 1)⟩,⟨Z1131,Z4455,Z1131,Z1131⟩,⟨Z1824,Z5495,Z1824,Z1824⟩,⟨(R u113 Z2514 113),(R Z6472 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3641,(R Z7673 u24 24),Z290⟩,⟨Z1321,Z4604,Z1321,Z1321⟩,⟨Z1965,Z5619,Z1965,Z1965⟩,⟨(R Z2675 u124 124),Z6684,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3864,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4824 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2165 106),Z5781,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2852,Z6955,Z2852,Z2852⟩⟩,⟨⟨Z954,Z4167,Z954,Z954⟩,⟨(R u93 Z1581 93),Z5117,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2319 109),Z6180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7235 u24 24),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,Z7537,(R u1 Z92 1)⟩,⟨Z1164,Z4495,Z1164,Z1164⟩,⟨Z1850,Z5523,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3703,(R Z7712 u44 44),(R Z323 u39 39)⟩,⟨Z1354,Z4688,Z1354,Z1354⟩,⟨(R u103 Z2011 103),Z5657,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2748,(R Z6794 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3886,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R Z4845 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2185 106),Z5855,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u128 Z2883 128),(R Z7009 u44 44),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u84 Z1017 84),Z4324,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 Z1650 128),Z5155,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6248 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7309,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3310 128),Z7354,(R u1 Z11 1)⟩,⟨(R u84 Z1037 84),Z4385,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1750,Z5433,Z1750,Z1750⟩,⟨Z2435,Z6382,Z2435,Z2435⟩⟩,⟨⟨(R u12 Z152 12),Z3536,Z7607,(R u12 Z152 12)⟩,⟨Z1197,Z4534,Z1197,Z1197⟩,⟨Z1870,(R Z5558 u127 127),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z6576 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3769,(R Z7776 u44 44),(R u65 Z447 65)⟩,⟨Z1389,(R Z4732 u127 127),Z1389,Z1389⟩,⟨Z2044,(R Z5701 u127 127),Z2044,Z2044⟩,⟨Z2780,(R Z6841 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4026 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1505 29),(R Z4889 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨Z2953,(R Z7095 u24 24),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,Z7497,(R u65 Z32 65)⟩,⟨Z1102,(R Z4419 u127 127),Z1102,Z1102⟩,⟨(R u103 Z1798 103),Z5464,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2491 49),(R Z6450 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z251,Z3613,(R Z7652 u24 24),Z251⟩,⟨(R u29 Z1255 29),Z4575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,(R Z5597 u127 127),Z1946,Z1946⟩,⟨(R u60 Z2633 60),(R Z6634 u44 44),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u106 Z505 106),Z3829,(R Z7821 u44 44),(R u106 Z505 106)⟩,⟨Z1410,(R Z4807 u72 72),Z1410,Z1410⟩,⟨Z2070,(R Z5742 u127 127),Z2070,Z2070⟩,⟨(R u103 Z2816 103),(R Z6889 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z906 u20 20),Z4138,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u45 Z2298 45),(R Z6054 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3004 60),Z7179,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,(R Z7515 u44 44),(R u65 Z65 65)⟩,⟨Z1137,(R Z4467 u127 127),Z1137,Z1137⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨(R u113 Z2518 113),(R Z6480 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3651,(R Z7680 u24 24),(R Z294 u72 72)⟩,⟨Z1328,Z4615,Z1328,Z1328⟩,⟨Z1969,(R Z5624 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3874,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u84 Z1444 84),(R Z4828 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2172 106),(R Z5788 u127 127),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2867,(R Z6974 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R Z960 u20 20),Z4176,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5128,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),Z6192,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),Z7246,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,Z7544,(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),Z4499,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6528,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3721,Z7733,Z354⟩,⟨Z1358,(R Z4692 u127 127),Z1358,Z1358⟩,⟨(R u103 Z2016 103),Z5666,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2752,Z6807,Z2752,Z2752⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z3992 u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R Z4850 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨Z2889,(R Z7017 u44 44),Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1021 84),Z4334,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6260,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3180 u64 64),(R Z7313 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R Z3314 u127 127) 128),Z7372,(R u65 Z20 65)⟩,⟨(R u84 Z1041 84),Z4398,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u106 Z1755 106),Z5441,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6396,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3560,(R Z7633 u24 24),(R u84 Z183 84)⟩,⟨(R u84 Z1228 84),Z4546,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z1905 109),(R Z5576 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3793,Z7789,(R u12 Z460 12)⟩,⟨Z1394,(R Z4758 u72 72),Z1394,Z1394⟩,⟨Z2048,Z5708,Z2048,Z2048⟩,⟨Z2784,(R Z6849 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4031 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R Z4894 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2236,Z6000,Z2236,Z2236⟩,⟨(R Z2971 u42 42),(R Z7115 u24 24),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R Z7502 u24 24),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),Z4429,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1808 103),Z5471,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2506 113),(R Z6456 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3617,(R Z7662 u24 24),Z263⟩,⟨(R u93 Z1286 93),(R Z4585 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z5604,Z1950,Z1950⟩,⟨(R Z2651 u20 20),Z6654,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3847,Z7833,(R u15 (R u12 Z517 12) 15)⟩,⟨Z1414,(R (R Z4812 u72 72) u127 127),Z1414,Z1414⟩,⟨(R Z2107 u42 42),Z5757,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2823 103),(R Z6925 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u84 Z922 84),Z4150,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),Z5105,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2303 45),Z6082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3009 60),Z7204,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,Z7522,(R u65 Z69 65)⟩,⟨Z1142,Z4476,Z1142,Z1142⟩,⟨(R Z1840 u44 44),(R Z5508 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2523 49),(R Z6488 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3656,Z7689,Z298⟩,⟨Z1335,(R Z4620 u127 127),Z1335,Z1335⟩,⟨Z1975,(R Z5642 u127 127),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6737,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z573 12),Z3878,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1469 29),(R Z4834 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2176 106),(R Z5806 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2873,(R Z6980 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u84 Z969 84),(R Z4186 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5138,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2328 109),(R Z6208 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7265 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z7549 u44 44),(R u65 Z116 65)⟩,⟨Z1180,(R Z4511 u127 127),Z1180,Z1180⟩,⟨Z1858,Z5537,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6540,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3735,Z7742,(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,Z4703,Z1369,Z1369⟩,⟨(R u103 Z2022 103),(R Z5671 u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,(R Z6819 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z709 80),(R Z4000 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R (R Z4858 u72 72) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2212 u44 44),(R Z5871 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2907 49),Z7042,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u84 Z1025 84),Z4348,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z6274,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3195 128),Z7323,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7390,(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),Z4402,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6412,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3569,(R Z7637 u24 24),(R u65 Z226 65)⟩,⟨(R u84 Z1234 84),Z4554,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z1917 109),Z5582,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6606,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3801,(R Z7800 u44 44),(R u12 Z473 12)⟩,⟨Z1402,(R Z4764 u72 72),Z1402,Z1402⟩,⟨(R u103 Z2057 103),Z5715,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2789,Z6858,Z2789,Z2789⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4036 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z4900 u72 72) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨(R u106 Z2989 106),(R Z7138 u44 44),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R Z7506 u24 24),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),Z4446,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u113 Z2510 113),(R Z6464 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3632,(R (R Z7667 u24 24) u44 44),Z270⟩,⟨(R u93 Z1299 93),Z4598,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨Z2666,Z6668,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z524 15),Z3858,Z7846,(R u15 Z524 15)⟩,⟨(R u60 Z1420 60),(R Z4817 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2121 109),Z5775,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6949,Z2840,Z2840⟩⟩,⟨⟨Z927,Z4155,Z927,Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5111,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2315 109),Z6128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,(R Z7220 u44 44),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R Z7532 u44 44),Z88⟩,⟨Z1146,Z4489,Z1146,Z1146⟩,⟨Z1846,Z5516,Z1846,Z1846⟩,⟨(R u49 Z2527 49),Z6504,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3674,(R Z7698 u44 44),(R u15 Z305 15)⟩,⟨Z1347,Z4679,Z1347,Z1347⟩,⟨(R u103 Z2007 103),Z5648,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2742,Z6766,Z2742,Z2742⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3882,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1476 29),(R Z4839 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2180 106),Z5812,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z2877 128),Z6989,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z980,Z4316,Z980,Z980⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5148,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2333 45),Z6224,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7278,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z7567 u24 24),(R u65 Z126 65)⟩,⟨Z1187,Z4516,Z1187,Z1187⟩,⟨Z1862,Z5546,Z1862,Z1862⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3759,(R Z7749 u44 44),(R (R Z379 u16 16) u24 24)⟩,⟨Z1378,(R Z4708 u127 127),Z1378,Z1378⟩,⟨(R u103 Z2026 103),Z5678,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2772,Z6829,Z2772,Z2772⟩⟩,⟨⟨Z722,(R Z4007 u72 72),Z722,Z722⟩,⟨(R u93 Z1497 93),(R Z4864 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2219,Z5964,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1029 84),Z4362,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1724,Z5419,Z1724,Z1724⟩,⟨(R u45 Z2385 45),(R Z6354 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R (R Z7336 u24 24) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3304 128),(R Z7346 u44 44),(R u1 Z4 1)⟩,⟨(R u84 Z1034 84),Z4380,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1736 u42 42),Z5427,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2409 109),Z6368,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z139,Z3528,(R Z7581 u44 44),Z139⟩,⟨Z1194,Z4529,Z1194,Z1194⟩,⟨Z1867,Z5554,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6572,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7769 u44 44),(R u65 Z434 65)⟩,⟨Z1384,(R Z4720 u127 127),Z1384,Z1384⟩,⟨Z2041,(R Z5697 u127 127),Z2041,Z2041⟩,⟨Z2777,Z6836,Z2777,Z2777⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4015 u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1502 29),(R Z4872 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2224,(R Z5984 u24 24),Z2224,Z2224⟩,⟨Z2946,Z7089,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,Z7493,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4416,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),Z5458,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6436,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z244,Z3594,(R Z7643 u24 24),Z244⟩,⟨(R u84 Z1245 84),Z4568,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z3825,Z7810,Z502⟩,⟨Z1407,(R Z4802 u72 72),Z1407,Z1407⟩,⟨(R u103 Z2064 103),(R Z5724 u127 127),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2802,(R Z6867 u44 44),Z2802,Z2802⟩⟩,⟨⟨Z883,(R (R Z4047 u72 72) u127 127),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5092,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u106 Z2279 106),Z6024,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,Z7158,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,Z7512,(R u65 Z62 65)⟩,⟨Z1133,Z4456,Z1133,Z1133⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R u113 Z2515 113),(R Z6474 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3642,(R Z7674 u24 24),Z291⟩,⟨Z1322,Z4606,Z1322,Z1322⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3866,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z4825 u72 72) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2166 106),(R Z5782 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6957,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4171,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5123,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),(R Z6186 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z7240,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R Z7539 u44 44),(R u1 Z99 1)⟩,⟨Z1165,Z4496,Z1165,Z1165⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R Z7715 u44 44),(R u103 Z342 103)⟩,⟨Z1355,(R Z4689 u127 127),Z1355,Z1355⟩,⟨(R u103 Z2012 103),Z5659,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3978 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z4847 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2186 106),(R Z5856 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u128 Z2884 128),Z7010,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u84 Z1018 84),Z4326,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5156 u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2357 109),Z6252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7310,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7363 u44 44),(R u1 Z12 1)⟩,⟨(R u84 Z1038 84),Z4386,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R (R Z2456 u44 44) u64 64),Z6384,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z159 12),Z3540,(R Z7616 u44 44),(R u12 Z159 12)⟩,⟨Z1198,Z4536,Z1198,Z1198⟩,⟨Z1871,Z5572,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6578,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R Z7777 u44 44),(R u65 Z452 65)⟩,⟨Z1390,(R Z4753 u72 72),Z1390,Z1390⟩,⟨Z2045,Z5703,Z2045,Z2045⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4027 u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1506 29),(R Z4890 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨(R u60 Z2959 60),(R Z7107 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z7498,(R u65 Z34 65)⟩,⟨Z1105,(R Z4420 u127 127),Z1105,Z1105⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R Z6451 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z260,Z3614,(R (R Z7653 u24 24) u44 44),Z260⟩,⟨(R u29 Z1267 29),Z4576,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1947,Z5598,Z1947,Z1947⟩,⟨(R u60 Z2639 60),(R Z6638 u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3830,(R Z7825 u44 44),(R Z506 u76 76)⟩,⟨Z1411,(R Z4808 u72 72),Z1411,Z1411⟩,⟨Z2073,(R Z5749 u127 127),Z2073,Z2073⟩,⟨Z2817,Z6890,Z2817,Z2817⟩⟩,⟨⟨(R Z907 u20 20),Z4142,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5100,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2299 45),(R Z6056 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3005 60),Z7180,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,Z7516,(R u65 Z66 65)⟩,⟨Z1138,(R Z4468 u127 127),Z1138,Z1138⟩,⟨Z1834,(R Z5502 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2519 113),(R Z6482 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3652,(R Z7682 u24 24),(R Z295 u72 72)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6723,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3875,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1450 84),(R Z4829 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u106 Z2173 106),Z5802,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2868 128),(R (R Z6975 u24 24) u44 44),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z962,Z4182,Z962,Z962⟩,⟨(R (R Z1628 u24 24) u64 64),Z5132,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2324 109),Z6194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3056 60),(R Z7250 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z7546 u44 44),(R u1 Z103 1)⟩,⟨(R Z1170 u24 24),Z4506,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,(R Z5531 u127 127),Z1855,Z1855⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z3722,(R Z7734 u44 44),Z357⟩,⟨Z1359,Z4694,Z1359,Z1359⟩,⟨(R u103 Z2019 103),Z5667,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2753,Z6809,Z2753,Z2753⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z3994 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R Z4853 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2209,Z5864,Z2209,Z2209⟩,⟨Z2893,(R Z7020 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1022 84),Z4336,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5179,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6268 u44 44),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3181 u64 64),Z7314,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7375,(R u65 Z21 65)⟩,⟨Z1042,Z4399,Z1042,Z1042⟩,⟨(R u106 Z1756 106),(R Z5442 u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6402 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3561,(R Z7634 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1229,Z4548,Z1229,Z1229⟩,⟨(R u109 Z1906 109),Z5577,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3794,(R Z7797 u44 44),(R u12 Z462 12)⟩,⟨Z1396,(R Z4759 u72 72),Z1396,Z1396⟩,⟨Z2049,Z5711,Z2049,Z2049⟩,⟨Z2785,Z6850,Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4032 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R Z4896 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2237,(R Z6002 u44 44),Z2237,Z2237⟩,⟨(R u106 Z2978 106),(R Z7116 u24 24),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R Z7503 u24 24),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),Z4434,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5472 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2507 113),(R Z6458 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z265,Z3618,(R Z7663 u24 24),Z265⟩,⟨(R u93 Z1287 93),(R Z4586 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,(R Z5607 u127 127),Z1951,Z1951⟩,⟨Z2660,Z6656,Z2660,Z2660⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3854,Z7834,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1416 12),(R Z4813 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5759,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2829 103),Z6946,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u84 Z923 84),Z4151,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5106,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6122 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3012,Z7206,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,Z7523,(R u65 Z70 65)⟩,⟨Z1143,Z4477,Z1143,Z1143⟩,⟨(R Z1843 u44 44),Z5510,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3660,(R Z7690 u44 44),(R Z299 u72 72)⟩,⟨Z1341,Z4675,Z1341,Z1341⟩,⟨Z1976,Z5643,Z1976,Z1976⟩,⟨Z2731,(R Z6741 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z579 12),Z3879,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1470 29),(R Z4836 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2177 106),Z5807,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z2874 128),Z6982,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4187 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5139,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7267,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7550 u44 44),(R u65 Z117 65)⟩,⟨Z1181,(R Z4512 u127 127),Z1181,Z1181⟩,⟨Z1859,(R Z5541 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6542 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3741,Z7743,(R Z375 u16 16)⟩,⟨Z1370,Z4704,Z1370,Z1370⟩,⟨(R u103 Z2023 103),Z5674,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2768,(R Z6820 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z710 80),(R Z4002 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),(R Z4859 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2213 u44 44),Z5935,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u49 Z2908 49),Z7054,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u84 Z1026 84),Z4350,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5189 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2365 109),Z6284,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3198 128),(R Z7325 u44 44),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R Z7489 u24 24),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4403,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5450,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u128 Z2473 128),Z6416,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3572,(R Z7638 u24 24),(R u65 Z227 65)⟩,⟨Z1236,Z4555,Z1236,Z1236⟩,⟨Z1924,(R Z5583 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z3818,(R Z7801 u44 44),Z476⟩,⟨Z1403,(R (R Z4767 u72 72) u127 127),Z1403,Z1403⟩,⟨(R u103 Z2058 103),(R Z5716 u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2791,(R Z6863 u44 44),Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4042 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z4903 u72 72) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨Z2990,(R Z7145 u44 44),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R Z7507 u24 24),(R u1 Z42 1)⟩,⟨Z1124,Z4450,Z1124,Z1124⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R (R Z6466 u24 24) u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3633,(R (R Z7668 u24 24) u44 44),Z281⟩,⟨Z1304,Z4599,Z1304,Z1304⟩,⟨Z1961,Z5613,Z1961,Z1961⟩,⟨(R u84 Z2667 84),Z6674,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u15 Z531 15),Z3859,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4820 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2122 109),Z5777,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6950,Z2841,Z2841⟩⟩,⟨⟨Z934,Z4156,Z934,Z934⟩,⟨(R u29 Z1568 29),Z5113,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2316 109),Z6148,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R Z7227 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z7533,(R u1 Z89 1)⟩,⟨Z1147,Z4490,Z1147,Z1147⟩,⟨Z1847,Z5517,Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R Z6508 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3675,(R Z7705 u44 44),(R u15 Z308 15)⟩,⟨Z1348,Z4680,Z1348,Z1348⟩,⟨(R u103 Z2008 103),(R Z5649 u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2743,Z6770,Z2743,Z2743⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3883,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R Z4840 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2182 106),(R Z5813 u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2878,(R Z6994 u44 44),Z2878,Z2878⟩⟩,⟨⟨Z981,Z4318,Z981,Z981⟩,⟨(R u80 Z1646 80),Z5151,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2337 45),Z6228,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7285,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z7570 u24 24),(R u65 Z127 65)⟩,⟨Z1190,Z4517,Z1190,Z1190⟩,⟨Z1863,Z5547,Z1863,Z1863⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3760,(R Z7751 u44 44),Z406⟩,⟨Z1380,Z4715,Z1380,Z1380⟩,⟨(R u103 Z2027 103),(R Z5679 u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2773,Z6830,Z2773,Z2773⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4009 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1498 93),(R Z4866 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2220,Z5968,Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R Z7083 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1030 84),Z4364,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1725,Z5421,Z1725,Z1725⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6356 u24 24),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3233 u64 64),(R Z7337 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3305 128),Z7347,(R u1 Z5 1)⟩,⟨(R u84 Z1035 84),Z4382,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1737 u42 42),Z5429,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6374 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z141,Z3531,(R Z7598 u44 44),Z141⟩,⟨Z1195,Z4530,Z1195,Z1195⟩,⟨Z1868,Z5555,Z1868,Z1868⟩,⟨(R u49 Z2586 49),(R Z6574 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,Z7770,(R u65 Z440 65)⟩,⟨Z1385,(R Z4730 u127 127),Z1385,Z1385⟩,⟨Z2042,Z5698,Z2042,Z2042⟩,⟨Z2778,Z6839,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z819 80),(R Z4016 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),(R Z4874 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨(R u60 Z2947 60),Z7092,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R Z7494 u44 44),(R u65 Z30 65)⟩,⟨Z1091,(R Z4417 u127 127),Z1091,Z1091⟩,⟨(R u103 Z1796 103),Z5462,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6440,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z247,Z3595,(R Z7644 u24 24),Z247⟩,⟨(R Z1251 u72 72),Z4571,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1943,Z5594,Z1943,Z1943⟩,⟨Z2626,(R Z6630 u44 44),Z2626,Z2626⟩⟩,⟨⟨(R u106 Z503 106),Z3826,(R Z7818 u44 44),(R u106 Z503 106)⟩,⟨Z1408,(R Z4803 u72 72),Z1408,Z1408⟩,⟨Z2067,Z5739,Z2067,Z2067⟩,⟨Z2809,Z6869,Z2809,Z2809⟩⟩,⟨⟨Z902,(R (R Z4048 u72 72) u127 127),Z902,Z902⟩,⟨(R u93 Z1535 93),Z5093,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6046,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3000 60),Z7165,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,Z7513,(R u65 Z63 65)⟩,⟨Z1134,Z4462,Z1134,Z1134⟩,⟨Z1828,(R Z5498 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R Z6476 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3644,(R Z7678 u24 24),Z292⟩,⟨Z1323,Z4607,Z1323,Z1323⟩,⟨Z1967,Z5621,Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6704,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3868,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1440,(R Z4826 u72 72),Z1440,Z1440⟩,⟨(R u106 Z2170 106),Z5784,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6960,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4172,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5126 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2321 109),(R Z6188 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7241 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,Z7540,(R u1 Z100 1)⟩,⟨Z1166,Z4497,Z1166,Z1166⟩,⟨Z1852,Z5527,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6522,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3718,(R Z7716 u44 44),(R u103 Z345 103)⟩,⟨Z1356,(R Z4690 u127 127),Z1356,Z1356⟩,⟨(R u103 Z2013 103),(R Z5662 u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2750,(R Z6799 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z671,(R Z3979 u72 72),Z671,Z671⟩,⟨(R u93 Z1487 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2187 106),Z5858,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2885,Z7011,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1019 84),Z4327,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5159,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2358 109),Z6254,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7311,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7370 u44 44),(R u1 Z18 1)⟩,⟨(R u84 Z1039 84),Z4388,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u106 Z1752 106),Z5438,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6388,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z164 u20 20),Z3542,Z7618,(R Z164 u20 20)⟩,⟨Z1199,Z4538,Z1199,Z1199⟩,⟨(R u45 Z1879 45),Z5573,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3773,(R Z7779 u44 44),Z455⟩,⟨Z1392,(R Z4754 u72 72),Z1392,Z1392⟩,⟨Z2046,(R Z5704 u127 127),Z2046,Z2046⟩,⟨Z2782,Z6843,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4028 u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1507 29),(R Z4892 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2233,Z5996,Z2233,Z2233⟩,⟨(R u60 Z2961 60),(R Z7110 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7499,Z35⟩,⟨Z1114,Z4426,Z1114,Z1114⟩,⟨Z1800,Z5468,Z1800,Z1800⟩,⟨(R u49 Z2497 49),(R Z6452 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z261,Z3615,(R (R Z7660 u24 24) u44 44),Z261⟩,⟨Z1278,Z4583,Z1278,Z1278⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨(R u60 Z2642 60),(R Z6644 u44 44),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z512,Z3832,(R Z7828 u44 44),Z512⟩,⟨Z1412,(R Z4809 u72 72),Z1412,Z1412⟩,⟨(R Z2082 u72 72),(R Z5752 u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2819 103),(R Z6905 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u84 Z920 84),Z4146,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R Z5101 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2300 45),Z6060,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3006 60),(R Z7181 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7517,(R u65 Z67 65)⟩,⟨Z1139,Z4470,Z1139,Z1139⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z6484 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3653,(R Z7683 u24 24),(R Z296 u72 72)⟩,⟨Z1330,(R Z4618 u127 127),Z1330,Z1330⟩,⟨Z1972,Z5639,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z6724 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3876,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4832 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u106 Z2174 106),Z5803,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2871 128),(R Z6977 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u84 Z967 84),Z4183,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5134,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3061 60),Z7254,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z7547 u44 44),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),Z4508,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z5532,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6536,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z3724,Z7735,Z360⟩,⟨Z1360,Z4696,Z1360,Z1360⟩,⟨(R u103 Z2020 103),Z5668,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2754,(R Z6811 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z3996 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),(R Z4855 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2210 u44 44),(R Z5865 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2895 49),Z7029,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1023 84),Z4346,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6270,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3182 u64 64),Z7316,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R Z3316 u124 124) 128),(R Z7377 u44 44),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4400,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z1758 106),Z5445,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6404 u24 24),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,(R Z7635 u24 24),(R u1 Z195 1)⟩,⟨Z1231,(R Z4550 u127 127),Z1231,Z1231⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5579,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6602 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z465,Z3799,(R Z7798 u44 44),Z465⟩,⟨Z1400,(R Z4762 u72 72),Z1400,Z1400⟩,⟨Z2050,Z5712,Z2050,Z2050⟩,⟨Z2786,(R Z6856 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4034 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z4897 u72 72) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2238,(R Z6004 u44 44),Z2238,Z2238⟩,⟨Z2979,Z7120,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7504 u24 24),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z4436,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1810 103),Z5475,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2508 113),(R Z6460 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3619,(R Z7664 u24 24),Z267⟩,⟨(R u93 Z1292 93),(R Z4587 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨(R u84 Z2661 84),Z6660,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3855,Z7835,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u60 Z1417 60),(R Z4814 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5760 u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2832 103),(R Z6947 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u84 Z924 84),Z4152,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5109,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2313 109),(R Z6123 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,Z7207,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R Z7524 u44 44),(R u65 Z71 65)⟩,⟨Z1144,Z4478,Z1144,Z1144⟩,⟨(R Z1844 u44 44),Z5511,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3671,Z7691,Z300⟩,⟨Z1342,Z4676,Z1342,Z1342⟩,⟨(R u103 Z2004 103),Z5645,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,Z6756,Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3880,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4837 u72 72) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2178 106),Z5809,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2875 128),Z6984,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4188 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1638 80),Z5146,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2331 45),Z6212,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7272 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,Z7552,(R u65 Z118 65)⟩,⟨Z1184,Z4514,Z1184,Z1184⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R Z6544 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3756,Z7746,(R (R Z377 u16 16) u24 24)⟩,⟨Z1375,(R Z4706 u127 127),Z1375,Z1375⟩,⟨(R u103 Z2024 103),Z5675,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2769,(R Z6821 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z711 80),(R Z4004 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R Z4862 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2214 u44 44),Z5956,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7056 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1027 84),Z4352,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5192 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6286,Z2382,Z2382⟩,⟨(R u128 Z3199 128),(R Z7332 u24 24),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z7490,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4404,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),(R Z5453 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6424 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,(R Z7639 u24 24),(R u65 Z232 65)⟩,⟨(R u84 Z1238 84),Z4556,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1927,(R Z5586 u127 127),Z1927,Z1927⟩,⟨(R u113 Z2614 113),Z6610,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z3820,Z7803,Z491⟩,⟨Z1404,(R Z4799 u72 72),Z1404,Z1404⟩,⟨(R u103 Z2059 103),Z5719,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2792,(R Z6864 u44 44),Z2792,Z2792⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4043 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u106 Z2269 106),Z6012,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2991 106),Z7147,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R Z7508 u24 24),(R u1 Z43 1)⟩,⟨Z1127,Z4451,Z1127,Z1127⟩,⟨Z1821,(R Z5480 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2512 113),(R (R Z6468 u24 24) u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3635,(R (R Z7669 u24 24) u44 44),Z282⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,⟨(R u84 Z2670 84),Z6678,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z554,Z3860,Z554,Z554⟩,⟨(R u12 Z1425 12),(R Z4821 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2128 109),(R Z5778 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R Z6952 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z936,Z4165,Z936,Z936⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5114 u127 127),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2317 109),Z6150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7230 u24 24),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,Z7535,(R u1 Z90 1)⟩,⟨Z1148,Z4491,Z1148,Z1148⟩,⟨Z1848,Z5519,Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3677,Z7706,(R u15 Z314 15)⟩,⟨Z1350,Z4686,Z1350,Z1350⟩,⟨(R u103 Z2009 103),(R Z5652 u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2744,Z6771,Z2744,Z2744⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3884,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4843 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2183 106),(R Z5816 u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u128 Z2880 128),Z7001,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z988,Z4320,Z988,Z988⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5152,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2338 45),Z6244,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7307,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R (R Z7571 u24 24) u44 44),(R u65 Z128 65)⟩,⟨Z1191,Z4518,Z1191,Z1191⟩,⟨Z1864,Z5549,Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R Z7752 u44 44),(R u1 Z408 1)⟩,⟨Z1381,Z4716,Z1381,Z1381⟩,⟨(R u103 Z2028 103),Z5693,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2774,Z6831,Z2774,Z2774⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4011 u72 72),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z4867 u72 72) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2221,Z5976,Z2221,Z2221⟩,⟨(R u113 Z2934 113),Z7084,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4366 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1733 u42 42),Z5422,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u45 Z2394 45),Z6358,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R Z7340 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3306 128),Z7351,(R u1 Z8 1)⟩,⟨(R u84 Z1036 84),Z4384,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u106 Z1749 106),(R Z5430 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6380,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3533,(R Z7605 u44 44),(R u12 Z146 12)⟩,⟨Z1196,Z4531,Z1196,Z1196⟩,⟨Z1869,Z5557,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R Z6575 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7771,(R u65 Z446 65)⟩,⟨Z1388,(R Z4731 u127 127),Z1388,Z1388⟩,⟨Z2043,Z5700,Z2043,Z2043⟩,⟨Z2779,Z6840,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4025 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4875 u72 72) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u60 Z2950 60),Z7093,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,Z7495,(R u65 Z31 65)⟩,⟨Z1095,(R Z4418 u127 127),Z1095,Z1095⟩,⟨(R u103 Z1797 103),(R Z5463 u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z249,Z3596,(R (R Z7645 u24 24) u44 44),Z249⟩,⟨Z1254,Z4572,Z1254,Z1254⟩,⟨Z1945,Z5596,Z1945,Z1945⟩,⟨Z2628,(R Z6632 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u106 Z504 106),Z3827,(R Z7820 u44 44),(R u106 Z504 106)⟩,⟨Z1409,(R Z4804 u72 72),Z1409,Z1409⟩,⟨Z2068,Z5741,Z2068,Z2068⟩,⟨(R Z2810 u39 39),Z6876,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z905 u20 20),Z4130,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1536 93),Z5097,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2297 45),Z6048,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3003 60),(R Z7176 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,Z7514,(R u65 Z64 65)⟩,⟨Z1135,(R Z4466 u127 127),Z1135,Z1135⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨(R u113 Z2517 113),(R Z6478 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3649,(R Z7679 u24 24),Z293⟩,⟨Z1327,Z4608,Z1327,Z1327⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨Z2705,(R Z6719 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1441 84),(R Z4827 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2171 106),(R Z5785 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6971 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4175,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3051 u127 127),Z7244,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7543,(R u1 Z101 1)⟩,⟨Z1167,Z4498,Z1167,Z1167⟩,⟨Z1853,Z5528,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6524,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3719,Z7725,(R (R Z347 u72 72) u79 79)⟩,⟨Z1357,(R Z4691 u127 127),Z1357,Z1357⟩,⟨(R u103 Z2015 103),Z5663,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6806 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z3990 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),(R Z4849 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2188 106),(R Z5859 u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u128 Z2886 128),(R Z7016 u44 44),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u84 Z1020 84),Z4332,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5161,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),Z6256,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3179 u64 64),Z7312,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7371,(R u65 Z19 65)⟩,⟨(R u84 Z1040 84),Z4397,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u106 Z1753 106),Z5439,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6392,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3559,Z7625,(R u84 Z177 84)⟩,⟨Z1200,Z4540,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5575,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),Z6582,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3774,(R Z7780 u44 44),Z459⟩,⟨Z1393,(R Z4756 u72 72),Z1393,Z1393⟩,⟨Z2047,(R Z5707 u127 127),Z2047,Z2047⟩,⟨Z2783,Z6848,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4030 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1508 29),(R (R Z4893 u72 72) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z2964,(R (R Z7111 u24 24) u44 44),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,(R Z7501 u24 24),(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),Z4427,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1801,Z5469,Z1801,Z1801⟩,⟨(R u49 Z2505 49),(R Z6454 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3616,(R Z7661 u24 24),Z262⟩,⟨(R u93 Z1281 93),Z4584,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨(R u60 Z2645 60),(R Z6648 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3842,(R Z7830 u44 44),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1413,(R Z4811 u72 72),Z1413,Z1413⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2820,(R Z6920 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u84 Z921 84),Z4147,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5102,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2302 45),Z6080,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3007 60),(R Z7203 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,Z7520,(R u65 Z68 65)⟩,⟨Z1140,Z4474,Z1140,Z1140⟩,⟨(R Z1839 u44 44),(R Z5505 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2522,(R Z6486 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R Z297 u72 72),Z3654,Z7688,(R Z297 u72 72)⟩,⟨Z1331,(R Z4619 u127 127),Z1331,Z1331⟩,⟨Z1974,Z5641,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z6736 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3877,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1468 29),(R Z4833 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2175 106),Z5805,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2872,(R Z6979 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u84 Z968 84),Z4184,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5137 u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),Z6200,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3067 60),(R Z7258 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7548 u44 44),(R u65 Z115 65)⟩,⟨Z1178,(R Z4510 u127 127),Z1178,Z1178⟩,⟨Z1857,Z5536,Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z6538,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3733,(R Z7741 u44 44),Z366⟩,⟨Z1368,Z4702,Z1368,Z1368⟩,⟨(R u103 Z2021 103),Z5670,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2763,(R Z6818 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R u80 Z708 80),(R Z3998 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R Z4857 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2211 u44 44),(R Z5868 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2902 49),(R Z7041 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z1024 84),Z4347,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5182 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z7318,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z7381 u44 44),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),Z4401,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨(R u128 Z2467 128),Z6408,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,(R (R Z7636 u24 24) u44 44),(R u65 Z221 65)⟩,⟨(R u84 Z1232 84),(R Z4551 u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5580 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),(R Z6604 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3800,(R Z7799 u44 44),(R u12 Z471 12)⟩,⟨Z1401,(R Z4763 u72 72),Z1401,Z1401⟩,⟨(R Z2052 u39 39),Z5713,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4035 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R Z4899 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R u106 Z2982 106),(R Z7121 u44 44),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R (R Z7505 u24 24) u44 44),(R u1 Z40 1)⟩,⟨Z1120,Z4445,Z1120,Z1120⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R Z6462 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3620,(R Z7665 u24 24),Z269⟩,⟨(R u93 Z1293 93),(R Z4588 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u84 Z2664 84),Z6664,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u12 Z522 12),Z3856,Z7844,(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),(R Z4816 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5774,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2835 u127 127),Z6948,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z926,Z4154,Z926,Z926⟩,⟨(R u29 Z1566 29),Z5110,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),(R Z6124 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3025,(R Z7208 u44 44),Z3025,Z3025⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z7531,Z87⟩,⟨Z1145,Z4480,Z1145,Z1145⟩,⟨Z1845,Z5515,Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6502,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3672,Z7692,(R u15 Z302 15)⟩,⟨Z1343,Z4678,Z1343,Z1343⟩,⟨(R u103 Z2006 103),(R Z5646 u127 127),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2737,(R Z6757 u44 44),Z2737,Z2737⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3881,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1474 29),(R Z4838 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2179 106),(R Z5810 u127 127),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2876,Z6987,Z2876,Z2876⟩⟩,⟨⟨Z979,Z4314,Z979,Z979⟩,⟨(R u80 Z1640 80),(R Z5147 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2332 45),Z6214,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7276 u44 44),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,Z7559,(R u65 Z125 65)⟩,⟨Z1186,Z4515,Z1186,Z1186⟩,⟨Z1861,Z5545,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3758,(R Z7748 u44 44),(R (R Z378 u16 16) u24 24)⟩,⟨Z1376,(R Z4707 u127 127),Z1376,Z1376⟩,⟨(R u103 Z2025 103),Z5676,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2770,(R (R Z6822 u24 24) u44 44),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z712 80),(R Z4006 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),(R Z4863 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2217,Z5960,Z2217,Z2217⟩,⟨(R u113 Z2927 113),(R Z7061 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1028 84),Z4356,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z6288,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z7335 u24 24),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z7491,(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4405,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z5454,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2478 128),Z6428,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R Z7640 u24 24),(R u65 Z233 65)⟩,⟨(R u84 Z1240 84),Z4565,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6612,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3821,Z7808,(R u106 Z492 106)⟩,⟨Z1405,(R Z4800 u72 72),Z1405,Z1405⟩,⟨(R u103 Z2061 103),Z5721,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2794,(R Z6865 u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4044 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5090,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u106 Z2270 106),Z6016,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2992 106),(R Z7152 u44 44),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z7509 u24 24),(R u1 Z44 1)⟩,⟨Z1128,Z4452,Z1128,Z1128⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R u113 Z2513 113),(R Z6470 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3639,(R (R Z7671 u24 24) u44 44),Z283⟩,⟨Z1315,Z4603,Z1315,Z1315⟩,⟨Z1963,(R Z5616 u127 127),Z1963,Z1963⟩,⟨(R u84 Z2673 84),Z6682,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,⟨(R u60 Z1426 60),(R Z4822 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2164 106),Z5779,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2846,Z6953,Z2846,Z2846⟩⟩,⟨⟨Z953,Z4166,Z953,Z953⟩,⟨(R u93 Z1580 93),Z5116,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7231 u24 24) u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7536,(R u1 Z91 1)⟩,⟨Z1160,Z4492,Z1160,Z1160⟩,⟨Z1849,(R Z5520 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3691,Z7707,(R u15 Z317 15)⟩,⟨Z1353,Z4687,Z1353,Z1353⟩,⟨(R u103 Z2010 103),Z5653,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2746,(R Z6772 u44 44),Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3885,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z4844 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2184 106),Z5853,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u128 Z2881 128),(R Z7002 u44 44),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u84 Z1016 84),Z4322,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),Z5153,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2339 45),(R Z6246 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7308 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R Z7575 u24 24),(R u65 Z129 65)⟩,⟨Z1192,Z4519,Z1192,Z1192⟩,⟨Z1865,(R Z5550 u127 127),Z1865,Z1865⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,Z7760,(R u1 Z415 1)⟩,⟨Z1382,(R Z4718 u127 127),Z1382,Z1382⟩,⟨(R u103 Z2029 103),Z5694,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2775,(R Z6832 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4012 u72 72),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1500,(R Z4870 u72 72),Z1500,Z1500⟩,⟨Z2222,Z5980,Z2222,Z2222⟩,⟨(R u113 Z2939 113),Z7086,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4368 u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1734 u42 42),Z5425,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6360,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3235 u64 64),(R Z7341 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39634 ok39634)
