import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 140754334023716) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 8781541974282720559126) (lf 16309215443) (lf 16309215443)) (lf 17249001705)) (node (node (lf 109961364447366) (lf 117661971955796) (lf 109961364447366) (lf 109961364447366)) (node (lf 16577454263) (lf 140754334302278) (lf 16577454263) (lf 16577454263)) (node (lf 2056395) (lf 9076590807967389319204) (lf 2056395) (lf 2056395)) (lf 3260685)) (node (node (lf 117110136283269) (lf 1098963530357309448) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325175) (lf 6493992579054663139336) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1153030369411907652) (lf 15638241445) (lf 15638241445)) (lf 3162467)) (node (node (lf 125356406571173) (lf 1107970730417373204) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107132035271) (lf 1107963581577822222) (lf 128107132035271) (lf 128107132035271)) (lf 8523735087) (lf 1835104))) (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 1130537658029604902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098995421161226388) (lf 936838887815544864) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14020088513050675216444)) (node (node (lf 112710479093899) (lf 9298167914032467279916) (lf 112710479093899) (lf 112710479093899)) (node (lf 516157) (lf 1130538761970434152) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 8781587017975575740452) (lf 15101304989) (lf 15101304989)) (lf 3227941)) (node (node (lf 118209782145159) (lf 1130517865075179532) (lf 118209782145159) (lf 118209782145159)) (node (lf 11953940561512800755716) (lf 7231916385199915925512) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6912794663) (lf 9076861042636729712710) (lf 6912794663) (lf 6912794663)) (lf 3449251)) (node (node (lf 3288653833) (lf 1130531059885998102) (lf 3288653833) (lf 3288653833)) (node (lf 128656552321162) (lf 9002686729286012026900) (lf 128656552321162) (lf 128656552321162)) (lf 7315726417) (lf 123156980039726))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (node (lf 12886352046) (lf 1098975076504469552) (lf 12886352046) (lf 12886352046)) (node (lf 1108003719927611542) (lf 936857579513495584) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099733975230)) (node (node (lf 11678113930) (lf 9298113886230101524552) (lf 11678113930) (lf 11678113930)) (node (lf 1400987) (lf 140754334695542) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1153018272770555942) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 1677893641) (lf 891797947900542990) (lf 1677893641) (lf 1677893641)) (node (lf 5839069255) (lf 8560181037701221892104) (lf 5839069255) (lf 5839069255)) (node (lf 128108541542600) (lf 1153055660595642472) (lf 128108541542600) (lf 128108541542600)) (lf 85772107743256)) (node (node (lf 59926672416805) (lf 107762541953056) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 1153049057888632852) (lf 114912724033677) (lf 114912724033677)) (lf 13724904574675183108148) (lf 117660629778496))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (node (lf 12148170901) (lf 1098986071620747332) (lf 12148170901) (lf 12148170901)) (node (lf 1549291054145536024) (lf 140753998102560) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3219847)) (node (node (lf 46732801187861) (lf 747682759421771784) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 7674521149379438624776) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 1153030368069730352) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 990878240020267148) (lf 738675560972320788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 1153055654153191432) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639757) (lf 100066027552796)) (node (node (lf 130304007577741) (lf 1130494776941264932) (lf 130304007577741) (lf 130304007577741)) (node (lf 663629) (lf 9076536757075279380502) (lf 663629) (lf 663629)) (lf 13798700558169410289718) (lf 139653010145376)))) (node (node (node (node (lf 1106053) (lf 7822338305145354944536) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1130511269750145062) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 1153035863883120662) (lf 7852433477) (lf 7852433477)) (lf 2105589)) (node (node (lf 9597722763) (lf 138553498501216) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1130533262801600592) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 8560172045895129923620) (lf 6510321741) (lf 6510321741)) (lf 3326229)) (node (node (lf 7822230218758660702340) (lf 140747891343368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1441187619047702560) (lf 8707601867903835865096) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443547845) (lf 8707908145663846449220) (lf 16443547845) (lf 16443547845)) (lf 3375473)) (node (node (lf 10847144912193109417990) (lf 137998775877654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 7305649321597894688782) (lf 114912455598217) (lf 114912455598217)) (lf 140203773452463) (lf 98967589650476))) (node (node (node (lf 4630683653) (lf 7822194192156302082076) (lf 4630683653) (lf 4630683653)) (node (lf 3288719405) (lf 882802294390292528) (lf 3288719405) (lf 3288719405)) (node (lf 5839151175) (lf 140748494503968) (lf 5839151175) (lf 5839151175)) (lf 9445872513900345131228)) (node (node (lf 112711552835717) (lf 7896161322331974303790) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564861) (lf 1099008061853302892) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8707908128071660404772) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 1071941932861472780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125907840344261) (lf 8707655911099364409352) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1153056757825585222) (lf 15638257831) (lf 15638257831)) (lf 3391869)) (node (node (lf 7046832165) (lf 1130534358420930582) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162573) (lf 140747420729364) (lf 59928820162573) (lf 59928820162573)) (lf 1657385143260282928) (lf 123157382692916))) (node (node (node (lf 4764803079) (lf 123156845821996) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 140749300785200) (lf 12282405043) (lf 12282405043)) (node (lf 5839167561) (lf 1044949469739221024) (lf 5839167561) (lf 5839167561)) (lf 141304359002337)) (node (node (lf 1543675923) (lf 9298113888429124780108) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 1152998479547695112) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 8707755006783841157158) (lf 141302345474257) (lf 141302345474257)) (lf 3227973)) (node (node (lf 10268893321) (lf 1044920335231418382) (lf 10268893321) (lf 10268893321)) (node (lf 127007083520135) (lf 8560226073697495678984) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726091) (lf 9076897092324469669996) (lf 15906726091) (lf 15906726091)) (lf 98966247473176)) (node (node (lf 90673421184014633310388236) (lf 138002668584992) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 882787994900365334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980549861) (lf 138551887888456))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (node (lf 16443154597) (lf 140754334285892) (lf 16443154597) (lf 16443154597)) (node (lf 1827037) (lf 8560036937906308562980) (lf 1827037) (lf 1827037)) (lf 3318163)) (node (node (lf 86321931657363) (lf 882790748243132424) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091061) (lf 9076473698983914684424) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1153035865627951152) (lf 7315726437) (lf 7315726437)) (lf 3227993)) (node (node (lf 35736342732825) (lf 882790749048438804) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416069) (lf 6493992581253686394892) (lf 5436416069) (lf 5436416069)) (lf 139104127590573) (lf 117658213859356)) (node (node (lf 6936768500368374268044) (lf 1130511269615927332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 9002758787979561713686) (lf 6510223437) (lf 6510223437)) (lf 16577880247) (lf 6641530511643681980440)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 1130517866820010022) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 9076861016248450646038) (lf 134704470319301) (lf 134704470319301)) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 7896017206044386557996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953510041) (lf 1130538760359821392) (lf 12953510041) (lf 12953510041)) (node (lf 8389369941) (lf 8560181053094384680996) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 47832447000599) (lf 738675560435449868) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575601) (lf 6494001586253917896712) (lf 12953575601) (lf 12953575601)) (node (lf 7449944167) (lf 8560226107782356140102) (lf 7449944167) (lf 7449944167)) (lf 3277173)) (node (node (lf 100067236438150) (lf 1130494776001740822) (lf 100067236438150) (lf 100067236438150)) (node (lf 936859236700815496) (lf 9002749776382260445198) (lf 936859236700815496) (lf 936859236700815496)) (lf 139654017663150) (lf 116559775957036))) (node (node (node (lf 11074084997) (lf 7527082315773431414812) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 936845489918836784) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 1107976775717404704) (lf 65426780905495) (lf 65426780905495)) (lf 9335178535360133824700)) (node (node (lf 918828891447050372) (lf 9298113875234985246772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056381) (lf 140754334613612) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1153049058962374692) (lf 794719) (lf 794719)) (lf 3457325)) (node (node (lf 18143619768341) (lf 140747891376140) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377247941) (lf 7305793433487435923464) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 8781713142954398154832) (lf 16577781959) (lf 16577781959)) (lf 3506557)) (node (node (lf 11745468587) (lf 1130538756467507222) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 8707601874500905631764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662547) (lf 116560447045686))) (node (node (node (lf 2617434119) (lf 109962840309806) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 936856485035114564) (lf 16308953267) (lf 16308953267)) (node (lf 5839069209) (lf 140751447654432) (lf 5839069209) (lf 5839069209)) (lf 17249050849)) (node (node (lf 12013723795) (lf 698139315229851656) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 7674512142180183867400) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668560) (lf 9076843010646034153510) (lf 140752589668560) (lf 140752589668560)) (lf 3162439)) (node (node (lf 1286299) (lf 1071941932995690510) (lf 1286299) (lf 1286299)) (node (lf 126457260597382) (lf 8781695088973470040072) (lf 126457260597382) (lf 126457260597382)) (lf 9224444023324234301610) (lf 116558433779736)) (node (node (lf 97318390292621) (lf 138004547862560) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1107967979624333334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829) (lf 123158993305676))) (node (node (node (lf 4899151881) (lf 123158187999296) (lf 4899151881) (lf 4899151881)) (node (lf 1499191) (lf 1130531063107223622) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1153012775078117412) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 86321931657349) (lf 936833943771676680) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592311) (lf 792708304429383688) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 8781713125362212110384) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 1297071879269613592) (lf 1130517865612050452) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 57729259970569) (lf 6494001588452941152268) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572) (lf 1425454)) (node (node (lf 8707709974640019669132) (lf 1130517866685792292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423944) (lf 9076590800270807924758) (lf 14027423944) (lf 14027423944)) (lf 16577781975) (lf 94568200896536)))) (node (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 7010555477762724118670) (lf 1130533259983028262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470204565) (lf 1153056754604359702) (lf 134704470204565) (lf 134704470204565)) (lf 2056435)) (node (node (lf 9887652997285959254020) (lf 7822320301741961707564) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581237) (lf 1130534363923857512) (lf 1581237) (lf 1581237)) (node (lf 8389369885) (lf 9076689887159191650340) (lf 8389369885) (lf 8389369885)) (lf 3211553)) (node (node (lf 118207768879251) (lf 1130500272888872972) (lf 118207768879251) (lf 118207768879251)) (node (lf 1153027620231151792) (lf 8707610875103090622472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986864231) (lf 9076843028238220197958) (lf 7986864231) (lf 7986864231)) (lf 3252619)) (node (node (lf 1035927981531652230) (lf 1130511268676403222) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249731208) (lf 9076861011850404134926) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7449976881) (lf 105564793733166))) (node (node (node (lf 13221601413) (lf 7527172387765978988572) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 1062946279485440048) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116066455) (lf 140749299908640) (lf 135804116066455) (lf 135804116066455)) (lf 115457101795695841518534718)) (node (node (lf 1215997189164187654) (lf 9371864829330008408128) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056383) (lf 1130538762373087342) (lf 2056383) (lf 2056383)) (node (lf 1040479) (lf 7231916401692590342182) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 2214797335) (lf 747682759824424974) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878649892996) (lf 8781532959386884407304) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 8781713156148537688168) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 15772016811) (lf 137999715434528) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 8560081965106489327636) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056519836713138) (lf 139650191573046))) (node (node (node (lf 10134560903) (lf 139649654702126) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1062957274601717828) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510157849) (lf 140753326932000) (lf 6510157849) (lf 6510157849)) (lf 1157564759124213952)) (node (node (lf 46731190509587) (lf 85221278220296) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 6051207670890045292552) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 8560172052492199690288) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3342663)) (node (node (lf 18143888187405) (lf 140747891392526) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 9076861008551869251592) (lf 4899528773) (lf 4899528773)) (lf 8389501005) (lf 1277980)) (node (node (lf 97318390243469) (lf 135250333057056) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449665551) (lf 7305649325995941199894) (lf 7449665551) (lf 7449665551)) (lf 2023543) (lf 138552693194836))) (node (node (node (lf 83572078723204) (lf 138551887888456) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388631) (lf 1130534361642156102) (lf 12282388631) (lf 12282388631)) (node (lf 1826971) (lf 8560081973902582349860) (lf 1826971) (lf 1826971)) (lf 3326217)) (node (node (lf 117110136316053) (lf 1062934733338279944) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341871) (lf 1044909887320227848) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 8560181070686570725444) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 10773348927599370608644) (lf 1071941933398343700) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7047028745) (lf 9076861010750892507148) (lf 7047028745) (lf 7047028745)) (lf 1135037413527748780) (lf 1638472)) (node (node (lf 61026184060967) (lf 1071946881670430756) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 1153029266813255702) (lf 5839167571) (lf 5839167571)) (lf 9372058511608756486326) (lf 116558433779736))))) (node (node (node (node (node (lf 155653) (lf 7895981166252251250712) (lf 155653) (lf 155653)) (node (lf 131403519221931) (lf 792724804284579878) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430134419) (lf 9002902903167637831702) (lf 14430134419) (lf 14430134419)) (lf 2105591)) (node (node (lf 109961364447364) (lf 138552693194836) (lf 109961364447364) (lf 109961364447364)) (node (lf 12282290327) (lf 1044949473161969744) (lf 12282290327) (lf 12282290327)) (node (lf 1663131) (lf 1153018272636338212) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 6641530511650192507012) (lf 1130537656016338952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325167) (lf 7305649318299359805448) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413)) (lf 3195235)) (node (node (lf 125355869642884) (lf 1130538756333289492) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614601) (lf 6125057700878335901710) (lf 114912455614601) (lf 114912455614601)) (lf 909359) (lf 2064508))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1107976778201088038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1044925280483049504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050138345532)) (node (node (lf 112711552835723) (lf 7896026214343152943150) (lf 112711552835723) (lf 112711552835723)) (node (lf 499755) (lf 140753058881640) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 9002947946860493013028) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 819738705199775878) (lf 1044920335097200652) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11953940565910847266820) (lf 7305703361494888349704) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040927463) (lf 1153051260267364422) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 7046832167) (lf 1062934734277804054) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 1153003977911222292) (lf 1679437) (lf 1679437)) (lf 7315726385) (lf 105565196386356))) (node (node (node (lf 1006706695) (lf 112161729380396) (lf 1006706695) (lf 1006706695)) (node (lf 12886352044) (lf 1130537658700693552) (lf 12886352044) (lf 12886352044)) (node (lf 1108007568553853078) (lf 1044943972181000224) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445881521099197104318)) (node (node (lf 11678113926) (lf 9371900862525073948744) (lf 11678113926) (lf 11678113926)) (node (lf 2056363) (lf 6124949611188743929864) (lf 2056363) (lf 2056363)) (node (lf 6510223393) (lf 8560172046994641551398) (lf 6510223393) (lf 6510223393)) (lf 3522881)) (node (node (lf 2214797321) (lf 1130512367651176462) (lf 2214797321) (lf 2214797321)) (node (lf 12027736550504451858438) (lf 8707754990291166740488) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925227) (lf 1153056760107286632) (lf 1925227) (lf 1925227)) (lf 1245208)) (node (node (lf 59926672416781) (lf 108862053597216) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 9076861015148939018260) (lf 130306155323533) (lf 130306155323533)) (lf 16980549875) (lf 138551351017536))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 1130537660042870852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054011318296) (lf 6494001601647080685604) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 1130494775062216712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16980123837) (lf 8559964864919107715080) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 8560226095687728234544) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 990895282651873428) (lf 747682760227078164) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047028807) (lf 1153056753664835592) (lf 7047028807) (lf 7047028807)) (lf 139104127639725) (lf 105563585773596)) (node (node (lf 103915460010125) (lf 792723704772952100) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1153011674626949142) (lf 6510223433) (lf 6510223433)) (lf 13798732086115580952630) (lf 139654889193596)))) (node (node (node (node (lf 1138821) (lf 7896161310237346398232) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 891803996086911014) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704818709) (lf 8707908120375079010326) (lf 5704818709) (lf 5704818709)) (lf 2007273)) (node (node (lf 13624254603) (lf 139654889193596) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1071971070926241872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 8707745998485074772004) (lf 8389402717) (lf 8389402717)) (lf 3162391)) (node (node (lf 7822230220957683957892) (lf 140754333794312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11806208975238779502624) (lf 9002749773083725561864) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443547813) (lf 8781695121958818873412) (lf 16443547813) (lf 16443547813)) (lf 3408241)) (node (node (lf 100617059360903) (lf 738675561106538518) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 7674584203072756809742) (lf 128106595131529) (lf 128106595131529)) (lf 139654017663206) (lf 105564659515436))) (node (node (node (lf 4630814725) (lf 7895981168451274506268) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 1130511270421233712) (lf 4362477615) (lf 4362477615)) (node (lf 7986667591) (lf 792724797103849504) (lf 7986667591) (lf 7986667591)) (lf 9445872513900345131196)) (node (node (lf 112711552966797) (lf 7527136372163099492404) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548467) (lf 1130537662727225452) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 8781695104366632828964) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 963870386017198214) (lf 1130534357749841932) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 112713432342661) (lf 9002803816279254106120) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 8707908152260916215888) (lf 16577847527) (lf 16577847527)) (lf 3416479)) (node (node (lf 7046733833) (lf 1098963531296833558) (lf 7046733833) (lf 7046733833)) (node (lf 59928551661581) (lf 6493992585651732906004) (lf 59928551661581) (lf 59928551661581)) (lf 1657385142991847472) (lf 138550545711156))) (node (node (node (lf 1543626759) (lf 138550008840236) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 140754334122032) (lf 12148170899) (lf 12148170899)) (node (lf 5839167513) (lf 1062963868517138464) (lf 5839167513) (lf 5839167513)) (lf 17249067233)) (node (node (lf 10134659219) (lf 9298167931624653324364) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 5534689829625983565832) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 8560226090190170095654) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260741)) (node (node (lf 10268876937) (lf 1130531059349127182) (lf 10268876937) (lf 10268876937)) (node (lf 127008023044231) (lf 8707800026287440527368) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 1153056760375722092) (lf 15906726059) (lf 15906726059)) (lf 100065759117336)) (node (node (lf 90673421238059478307651596) (lf 127553751547936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 891795194289324054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549845) (lf 139651399532616))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443154581) (lf 936857584546742342) (lf 16443154581) (lf 16443154581)) (node (lf 1810643) (lf 8707610890496253411364) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 117108257235091) (lf 1130511267736879112) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992669) (lf 1153003977105915912) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 8707908134668730171440) (lf 7852597349) (lf 7852597349)) (lf 3277145)) (node (node (lf 53328528777241) (lf 1130511268542185492) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874309) (lf 7305649320498383061004) (lf 57729796874309) (lf 57729796874309)) (lf 130307497500845) (lf 138548935098396)) (node (node (lf 8707709976289488486564) (lf 891802896575283236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 9076545764274534137878) (lf 6510223433) (lf 6510223433)) (lf 17114783975) (lf 7379400274593406222360)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1044926383417786406) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 9076870023447705403414) (lf 117112149942421) (lf 117112149942421)) (lf 1040507)) (node (node (lf 1155085) (lf 7822239236948668891180) (lf 1155085) (lf 1155085)) (node (lf 1581239) (lf 1062977065811017832) (lf 1581239) (lf 1581239)) (node (lf 6241820701) (lf 8707755005684329529380) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 10256777027746147745798) (lf 747682759690207244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559217) (lf 7305658325498614562824) (lf 12953559217) (lf 12953559217)) (node (lf 7986815079) (lf 9076734941847163109446) (lf 7986815079) (lf 7986815079)) (lf 3309941)) (node (node (lf 126456052433063) (lf 792718756635082774) (lf 126456052433063) (lf 126456052433063)) (node (lf 8560226109437932765320) (lf 9076536752677232869390) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017630382) (lf 123156845821996))) (node (node (node (lf 13221568645) (lf 7896017197248293535772) (lf 13221568645) (lf 13221568645)) (node (lf 401453) (lf 1130517867491098672) (lf 401453) (lf 401453)) (node (lf 135804116164807) (lf 936845484885409824) (lf 135804116164807) (lf 135804116164807)) (lf 2089087)) (node (node (lf 918828892453707914) (lf 9371909859828724056118) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564851) (lf 1099009161364930670) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 9003074047650059616292) (lf 8523620447) (lf 8523620447)) (lf 3391797)) (node (node (lf 13745439023113) (lf 698139315632504846) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289221) (lf 7674728314962298044424) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 9076861048134287851600) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 11611234443) (lf 140747891458070) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 8781388850795878055956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662515) (lf 117659958689846))) (node (node (node (lf 4764917767) (lf 116559910174766) (lf 4764917767) (lf 4764917767)) (node (lf 1089971177462849682) (lf 1130517868833275972) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510256201) (lf 1108013059601661984) (lf 6510256201) (lf 6510256201)) (lf 17249050817)) (node (node (lf 7748434236364146507923) (lf 1130484879457419272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 8559955857719852957704) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 1153049059096592422) (lf 140752589652176) (lf 140752589652176)) (lf 3211591)) (node (node (lf 1269907) (lf 1130534357884059662) (lf 1269907) (lf 1269907)) (node (lf 1035945575462789254) (lf 9003056017858387312648) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1941613) (lf 117657945423896)) (node (node (lf 130304007577771) (lf 130852286480416) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747527) (lf 140747554947094) (lf 7449747527) (lf 7449747527)) (lf 16443416757) (lf 138552156323916))) (node (node (node (lf 9740205143286557491204) (lf 138551351017536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633159703) (lf 1062958374113345606) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 7231916400593078714404) (lf 1827027) (lf 1827027)) (lf 3178761)) (node (node (lf 99516339658901) (lf 1130517864806744072) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592303) (lf 882780298318970888) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 9076861030542101807152) (lf 7315693605) (lf 7315693605)) (lf 3490139)) (node (node (lf 1297089471455658008) (lf 1044920335634071572) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7047094345) (lf 8560036924712169029644) (lf 7047094345) (lf 7047094345)) (lf 1067481769849749676) (lf 1474612)) (node (node (lf 8707709976289488437388) (lf 1044925283906158628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097868) (lf 1153018271696814102) (lf 15034097868) (lf 15034097868)) (lf 16577781943) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 1071947981182058534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364932) (lf 747687700647411744) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056427)) (node (node (lf 9887797112474035109892) (lf 7822338316140471222316) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482905) (lf 1099005862830047336) (lf 1482905) (lf 1482905)) (node (lf 15101305045) (lf 1153030367264423972) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 118207768879239) (lf 882790748511567884) (lf 118207768879239) (lf 118207768879239)) (node (lf 1613893) (lf 9002758780282980319240) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1153049061244076102) (lf 7449927751) (lf 7449927751)) (lf 3277175)) (node (node (lf 3288653861) (lf 891797948437413910) (lf 3288653861) (lf 3288653861)) (node (lf 630859) (lf 675621310113693716) (lf 630859) (lf 630859)) (lf 7449944145) (lf 109962840309806))) (node (node (node (lf 11074183301) (lf 7896161312436369653788) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 1130533260654116912) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951430) (lf 936856480001851424) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358953199)) (node (node (lf 95667109314694) (lf 9372081002112122585152) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466539) (lf 140754334629998) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 7674638259462424887334) (lf 15101321431) (lf 15101321431)) (lf 3375425)) (node (node (lf 1677910025) (lf 792718756098211854) (lf 1677910025) (lf 1677910025)) (node (lf 1026937276696404100) (lf 9076680864566774104072) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 860233) (lf 9076861061328427384936) (lf 860233) (lf 860233)) (lf 3441023)) (node (node (lf 1053937981860438154) (lf 91269867290656) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 8560181044298291658772) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 109964048269376))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 1130533261996294212) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1549291054145634376) (lf 1108016358136594464) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3162371)) (node (node (lf 29139004497941) (lf 137997836353544) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 6124994647185017716744) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 7674737344151785357360) (lf 1892581) (lf 1892581)) (lf 3391821)) (node (node (lf 85837127663781805736280084) (lf 698140415546802196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 1153051256106614792) (lf 57729259987013) (lf 57729259987013)) (lf 8389500973) (lf 94568469331996)) (node (node (lf 130304007577765) (lf 138005219033120) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879407054918) (lf 7674584207470803320854) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 65428660084791) (lf 139652204838996))) (node (node (node (lf 900803497552822404) (lf 139651399532616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16577388723) (lf 1098987171132375110) (lf 16577388723) (lf 16577388723)) (node (lf 1728715) (lf 8707655926492527198244) (lf 1728715) (lf 1728715)) (lf 3178765)) (node (node (lf 99516339626117) (lf 1130533257969762312) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575599) (lf 1071931485487104008) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 8707755023276515573828) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 99517413499013) (lf 1130534358286712852) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 6051198666989325418510) (lf 114912455614661) (lf 114912455614661)) (lf 1957999) (lf 1671244)) (node (node (lf 61026184060943) (lf 1107975678689460260) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 7674737329858134196246) (lf 14430150867) (lf 14430150867)) (lf 17249001717) (lf 117657945423896))))) (node (node (node (node (node (lf 155659) (lf 8264916047727113371672) (lf 155659) (lf 155659)) (node (lf 105015240155303) (lf 1130500274633703462) (lf 105015240155303) (lf 105015240155303)) (node (lf 1089988771796639890) (lf 1153030366324899862) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2023657)) (node (node (lf 1138699) (lf 139652204838996) (lf 1138699) (lf 1138699)) (node (lf 16577388711) (lf 1130531063778312272) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956932425629850) (lf 7305793448880598712356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303)) (node (node (lf 7822122132367603810436) (lf 1107970729612066824) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581121) (lf 7674584199774221926408) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 125356406513796) (lf 140754333892628) (lf 125356406513796) (lf 125356406513796)) (node (lf 128106595147913) (lf 6493992582353198022670) (lf 128106595147913) (lf 128106595147913)) (lf 8523735087) (lf 2080894))) (node (node (node (lf 4630618117) (lf 6420241642551826022428) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 140748629696550) (lf 1450033) (lf 1450033)) (node (lf 1098999269653250196) (lf 1071946878649925664) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224719085)) (node (node (lf 95118293049477) (lf 9371846805035894243374) (lf 95118293049477) (lf 95118293049477)) (node (lf 516139) (lf 140754334580840) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 9076734923155465437220) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 963853893275631750) (lf 1130531059214909452) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953940565911115702276) (lf 7674638242969750470664) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577798375) (lf 1153052359779008582) (lf 16577798375) (lf 16577798375)) (lf 3219847)) (node (node (lf 7046750217) (lf 1130533258909286422) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162629) (lf 738671705165398036) (lf 59928820162629) (lf 59928820162629)) (lf 7315529777) (lf 112162266251316))) (node (node (node (lf 1543577607) (lf 116559775957036) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 1107982275759226928) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1107994367903711264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 95667109314694) (lf 9371909869724328706120) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056347) (lf 6493884492663606050824) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600452128) (lf 8707745999584586399782) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178821)) (node (node (lf 84122774184073) (lf 936833944174329870) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023060679) (lf 8781541966586139164680) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 9076870070726705397868) (lf 7449976939) (lf 7449976939)) (lf 94568200896536)) (node (node (lf 59926403915789) (lf 138001997414432) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 738672804677025814) (lf 130305886822541) (lf 130305886822541)) (lf 16443662549) (lf 139650862661696))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (node (lf 12685058213) (lf 1107993270875504708) (lf 12685058213) (lf 12685058213)) (node (lf 761931) (lf 7305658340891777351716) (lf 761931) (lf 761931)) (lf 3260675)) (node (node (lf 83418980840614172431630340) (lf 792718755695558664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058221) (lf 8707538817509052563464) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 8707800048277673082928) (lf 1990891) (lf 1990891)) (lf 3178841)) (node (node (lf 990895282651873420) (lf 792718756500865044) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4899528713) (lf 6051171644292049518604) (lf 4899528713) (lf 4899528713)) (lf 130307900154029) (lf 112160655638556)) (node (node (lf 130304812884133) (lf 1130500274499485732) (lf 130304812884133) (lf 130304812884133)) (node (lf 663625) (lf 7305658333195195957270) (lf 663625) (lf 663625)) (lf 17114783987) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 1130512369261789222) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433429) (lf 9076843001849941131286) (lf 7852433429) (lf 7852433429)) (lf 2105577)) (node (node (lf 11476787339) (lf 9371729710346070769708) (lf 11476787339) (lf 11476787339)) (node (lf 12282405017) (lf 1130534362313244752) (lf 12282405017) (lf 12282405017)) (node (lf 6510321693) (lf 8781532974780047196196) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 7822230220957885309060) (lf 698136016963354636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1441187619047604256) (lf 9076536749378697986056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 1153049061109858372) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 127005875364007) (lf 1130493676490096662) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 8560027918612425900046) (lf 128107132035209) (lf 128107132035209)) (lf 1144045712696983726) (lf 109962706092076))) (node (node (node (lf 9463472261) (lf 7084360458003596869660) (lf 9463472261) (lf 9463472261)) (node (lf 401455) (lf 891809493645049904) (lf 401455) (lf 401455)) (node (lf 5839052823) (lf 936839987327189024) (lf 5839052823) (lf 5839052823)) (lf 9445872513900345000124)) (node (node (lf 774704907278172292) (lf 7527172400960118521908) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1548459) (lf 1108015261108060268) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 9003056033251550101540) (lf 16980353181) (lf 16980353181)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 1098963530625744908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377215173) (lf 9076590792574226530312) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 8781695128555888640080) (lf 16040911047) (lf 16040911047)) (lf 3441021)) (node (node (lf 7046832137) (lf 1130537656955863062) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939109294114947140) (lf 7305649324896429572116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1990771) (lf 139650057355316))) (node (node (node (lf 2617368583) (lf 139649520484396) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 891820488761327684) (lf 16308936883) (lf 16308936883)) (node (lf 6510272585) (lf 1071971067906097184) (lf 6510272585) (lf 6510272585)) (lf 17249067201)) (node (node (lf 12013707411) (lf 698134917183275016) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 666607513789169672) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 8707908129171172032550) (lf 123709958095056) (lf 123709958095056)) (lf 3293509)) (node (node (lf 84122707067016) (lf 1062934733740933134) (lf 84122707067016) (lf 84122707067016)) (node (lf 126458200129735) (lf 1153035862943596552) (lf 126458200129735) (lf 126458200129735)) (lf 16040943819) (lf 105563317338136)) (node (node (lf 90673421238059478307602444) (lf 138004279394336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 1044917583901622294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549813) (lf 116561923440716))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1130517868967493702) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 8781397866791225835556) (lf 1810635) (lf 1810635)) (lf 3482023)) (node (node (lf 99516339626131) (lf 891797947497889800) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091053) (lf 738665108095631368) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 8781695110963702595632) (lf 7047258181) (lf 7047258181)) (lf 3293529)) (node (node (lf 53330676293661) (lf 1130512368053829652) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028805) (lf 7674584201973245181964) (lf 7047028805) (lf 7047028805)) (lf 139104127393965) (lf 139648446742556)) (node (node (lf 8707655931444491223180) (lf 1130512369127571492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 1153012774138593302) (lf 123709085556937) (lf 123709085556937)) (lf 17114783959) (lf 7822122132363240767512)))) (node (node (node (node (lf 80273610948740) (lf 105563585773596) (lf 80273610948740) (lf 80273610948740)) (node (lf 131404458746023) (lf 1130531060959739942) (lf 131404458746023) (lf 131404458746023)) (node (lf 134705007206597) (lf 9076897045045469675542) (lf 134705007206597) (lf 134705007206597)) (lf 2072827)) (node (node (lf 24740957888523) (lf 9371810775139363586092) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499289) (lf 1130533264412213352) (lf 1499289) (lf 1499289)) (node (lf 8389369933) (lf 8781541981979301953572) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 84023517546404981246148614) (lf 1130494775330652172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 141300197728433) (lf 7674593206973476683784) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274567) (lf 1153035867104346182) (lf 7047274567) (lf 7047274567)) (lf 3342709)) (node (node (lf 126455515504774) (lf 1130500273559961622) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044945627757707400) (lf 1153011674090078222) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449976937) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 9297969746852769595420) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 1044931880975925296) (lf 4362477613) (lf 4362477613)) (node (lf 118211661586583) (lf 1044931877552914464) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902398014)) (node (node (lf 918828892453707908) (lf 7822338327135587500096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564843) (lf 1130537662861443182) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 9076861023945032040484) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 1677910037) (lf 698140415144149006) (lf 1677910037) (lf 1677910037)) (node (lf 1026937276964864197) (lf 8560172030501967134728) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15503777959) (lf 1153051260938453072) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 15772000427) (lf 140754333909014) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1153011674492731412) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275) (lf 123157516910646))) (node (node (node (lf 4765048839) (lf 123156980039726) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1044942876092203076) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 140753058463776) (lf 6510256153) (lf 6510256153)) (lf 141304224555201)) (node (node (lf 1220629) (lf 698140414741495816) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1153002877594271752) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 9076861025044543668262) (lf 942181) (lf 942181)) (lf 3227975)) (node (node (lf 1269899) (lf 1098963530759962638) (lf 1269899) (lf 1269899)) (node (lf 126458200121478) (lf 9076842994153359736840) (lf 126458200121478) (lf 126458200121478)) (lf 8389501035) (lf 138548666662936)) (node (node (lf 130303739125925) (lf 138004682096672) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436399631) (lf 6125057705276382412822) (lf 5436399631) (lf 5436399631)) (lf 139104664330421) (lf 139651667968076))) (node (node (node (lf 110511187370119) (lf 139650862661696) (lf 110511187370119) (lf 110511187370119)) (node (lf 11437512784544503578646) (lf 1130533262130511942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 7305703376888051138596) (lf 1827019) (lf 1827019)) (lf 3211529)) (node (node (lf 117108525703317) (lf 1044920334828765192) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523358271) (lf 891787497707929608) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 1153052358302613552) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 1351717) (lf 1130531059751780372) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 8707908114877520871436) (lf 5436416009) (lf 5436416009)) (lf 1135037413930401964) (lf 1490998)) (node (node (lf 1433647) (lf 1130531060825522212) (lf 1433647) (lf 1433647)) (node (lf 15034097864) (lf 7305793441184017317910) (lf 15034097864) (lf 15034097864)) (lf 16577650871) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 1130534359494672422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990909030104334484) (lf 792723697592205344) (lf 990909030104334484) (lf 990909030104334484)) (lf 2072701)) (node (node (lf 9887797121270128132100) (lf 8265060173910305767468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1581209) (lf 1130537662458789992) (lf 1581209) (lf 1581209)) (node (lf 15101305037) (lf 8560226089090658467876) (lf 15101305037) (lf 15101305037)) (lf 3277089)) (node (node (lf 118209782161559) (lf 1130512367516958732) (lf 118209782161559) (lf 118209782161559)) (node (lf 11953940565911115726917) (lf 9076545756577952743432) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7986798663) (lf 8781713137456840015942) (lf 7986798663) (lf 7986798663)) (lf 3309943)) (node (node (lf 2617548809) (lf 1130512368188047382) (lf 2617548809) (lf 2617548809)) (node (lf 15772262603) (lf 7674521155976508391444) (lf 15772262603) (lf 15772262603)) (lf 7449944113) (lf 112161863598126))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (node (lf 11879694508) (lf 1071953478740197424) (lf 11879694508) (lf 11879694508)) (node (lf 999917328870719638) (lf 1044942872669356064) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106334)) (node (node (lf 9597698182) (lf 7822338331533634011208) (lf 9597698182) (lf 9597698182)) (node (lf 1466523) (lf 1108019659154571380) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 8560081975002093977638) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 18143619751945) (lf 882790748645785614) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276964839556) (lf 1153029265873731592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257865) (lf 1153051262549065832) (lf 15638257865) (lf 15638257865)) (lf 3473791)) (node (node (lf 1417261) (lf 137999849668640) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 8707754996888236507156) (lf 121510062301381) (lf 121510062301381)) (lf 68727329169461) (lf 112163071557696))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 1071964473856475204) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1549291054145634328) (lf 140753461166112) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3187075)) (node (node (lf 46731190542357) (lf 738675560167014408) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 6493929528659879837704) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 8560181059691454447664) (lf 1925349) (lf 1925349)) (lf 3457357)) (node (node (lf 85837127663781805736280076) (lf 85222083526676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 9076870015751124008968) (lf 40136939708425) (lf 40136939708425)) (lf 7315497005) (lf 95667980976156)) (node (node (lf 103915728511117) (lf 17181925408) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8560027923010472411158) (lf 1712209) (lf 1712209)) (lf 69826975031351) (lf 123159664394326))) (node (node (node (lf 109960357789828) (lf 123158993305676) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819292327) (lf 1107994370387132486) (lf 12819292327) (lf 12819292327)) (node (lf 2056403) (lf 8781442902787499622436) (lf 2056403) (lf 2056403)) (lf 3195149)) (node (node (lf 117108525670533) (lf 1071941932593037320) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114341567) (lf 1107960283042938888) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 8781541999571487998020) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 125906229502117) (lf 1098963531162615828) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 6051207674188580175886) (lf 128106595147973) (lf 128106595147973)) (lf 909419) (lf 1736788)) (node (node (lf 61026049777679) (lf 1130538757407031332) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 8560181045397803286550) (lf 16309199059) (lf 16309199059)) (lf 16577896681) (lf 123155503644696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7822320290746845429784) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318524477583) (lf 882796796832153638) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 9076734915458884042774) (lf 1744981) (lf 1744981)) (lf 17248985321)) (node (node (lf 1006739467) (lf 138552827412566) (lf 1006739467) (lf 1006739467)) (node (lf 16577388695) (lf 1062963871671484496) (lf 16577388695) (lf 16577388695)) (node (lf 6510321749) (lf 7674728330355460833316) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 7822230220957885309074) (lf 1130538755527983112) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1441187619047702576) (lf 8560027915313891016712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1153035866970128452) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 1026919682631049348) (lf 85222217744406) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035269) (lf 7231862345302922264590) (lf 128107132035269) (lf 128107132035269)) (lf 140203773485231) (lf 95669054717996))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 140754334040102) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1107975676205760544) (lf 1761367) (lf 1761367)) (lf 139104664527069)) (node (node (lf 112710479093893) (lf 7822338317239982850094) (lf 112710479093893) (lf 112710479093893)) (node (lf 417835) (lf 1130534364192292972) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 1153035864822644772) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 963870386017198226) (lf 1062934733606715404) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 117111747322053) (lf 8560081958509419560968) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 9076897071433748742214) (lf 15638257863) (lf 15638257863)) (lf 3375485)) (node (node (lf 3288637449) (lf 1071941933532561430) (lf 3288637449) (lf 3288637449)) (node (lf 44535388872717) (lf 1107966880112705556) (lf 44535388872717) (lf 44535388872717)) (lf 7047094321) (lf 116560312827956))) (node (node (node (lf 2617319431) (lf 117659287601196) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 1130538758212337712) (lf 3691421747) (lf 3691421747)) (node (lf 6510272597) (lf 140750776483872) (lf 6510272597) (lf 6510272597)) (lf 17249067261)) (node (node (lf 1204243) (lf 8265096220299510841420) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 8559919828922833928200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 8560181054193896308774) (lf 141302345490641) (lf 141302345490641)) (lf 3195205)) (node (node (lf 10268893333) (lf 1130517865209397262) (lf 10268893333) (lf 10268893333)) (node (lf 118210990497927) (lf 1153030365385375752) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1153052362329145452) (lf 16040960235) (lf 16040960235)) (lf 95667712540696)) (node (node (lf 90671650296583557193433100) (lf 114359611818016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 747680004065984534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662517) (lf 117661166649416))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (node (lf 12148056213) (lf 1130538759554515012) (lf 12148056213) (lf 12148056213)) (node (lf 104576584825608356753915930) (lf 7674593222366639472676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3285391)) (node (node (lf 83418980840616371656237060) (lf 1130500272620437512) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685058205) (lf 8781325793804024987656) (lf 12685058205) (lf 12685058205)) (node (lf 133056612319460) (lf 8781587024572645507120) (lf 133056612319460) (lf 133056612319460)) (lf 3211609)) (node (node (lf 8117414155484147122316) (lf 1130500273425743892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 1107962482066194444) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590605) (lf 116558702215196)) (node (node (lf 130303739076749) (lf 882795697320525860) (lf 130303739076749) (lf 130303739076749)) (node (lf 794705) (lf 8560036930209727168534) (lf 794705) (lf 794705)) (lf 16577880279) (lf 6346382606463792283672)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 936839992360697894) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 1153049058022850582) (lf 64327135043605) (lf 64327135043605)) (lf 140753999134952)) (node (node (lf 13624270987) (lf 7822230229749414133804) (lf 13624270987) (lf 13624270987)) (node (lf 1499317) (lf 1130537660848177232) (lf 1499317) (lf 1499317)) (node (lf 6241820749) (lf 7674737337554715590692) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 1237015) (lf 698139315498287116) (lf 1237015) (lf 1237015)) (node (lf 1441187618913386528) (lf 1153011673687425032) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1892455) (lf 9076861041537218084932) (lf 1892455) (lf 1892455)) (lf 3195253)) (node (node (lf 127005338427527) (lf 747682760361295894) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044949476249747652) (lf 8781388847497343172622) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 131407344877742) (lf 112161729380396))) (node (node (node (lf 10000343173) (lf 7379508363183486566428) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 1130512369932877872) (lf 4362477615) (lf 4362477615)) (node (lf 7986667543) (lf 1044926379994693664) (lf 7986667543) (lf 7986667543)) (lf 9445872513899808129212)) (node (node (lf 918820095354028164) (lf 7896161325630509187124) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548443) (lf 1130538762238869612) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 9076843009546522525732) (lf 6510338135) (lf 6510338135)) (lf 3391789)) (node (node (lf 1253401) (lf 1107970729880502284) (lf 1253401) (lf 1253401)) (node (lf 117111478853765) (lf 1153018270757289992) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1153049061915164752) (lf 16040911015) (lf 16040911015)) (lf 3473789)) (node (node (lf 3154485291) (lf 1107970730551590934) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 7674584206371291693076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986913395) (lf 105565330604086))) (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 1130512371275055172) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 1107999865461932064) (lf 6510272537) (lf 6510272537)) (lf 141304358772929)) (node (node (lf 14161191059) (lf 698136016694919176) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 7305577260705321746440) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 9003056034351061729318) (lf 140752589668572) (lf 140752589668572)) (lf 3342661)) (node (node (lf 237595) (lf 1130533258372415502) (lf 237595) (lf 237595)) (node (lf 117661167575174) (lf 8707908112678497615880) (lf 117661167575174) (lf 117661167575174)) (lf 16040943787) (lf 109961363914776)) (node (node (lf 97318390292645) (lf 129752774836256) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1071939182068498454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861) (lf 117661435084876))) (node (node (node (lf 4899020805) (lf 116561118134336) (lf 4899020805) (lf 4899020805)) (node (lf 9002857884217955877012) (lf 1044943975603830854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 9002758795676143108132) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 117108525670547) (lf 1130512367248523272) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091037) (lf 747672307484590088) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 1153049059767681072) (lf 7047258149) (lf 7047258149)) (lf 3342681)) (node (node (lf 53330676293657) (lf 936833944576983060) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512329) (lf 8781388846397831544844) (lf 4899512329) (lf 4899512329)) (lf 1135037413930598604) (lf 1409068)) (node (node (lf 8707709976289488486540) (lf 936838892849070116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 7305703369191469744150) (lf 123159329734856) (lf 123159329734856)) (lf 17114783927) (lf 7895909108658213191704)))) (node (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 1062940781927301158) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1153055655092715542) (lf 121510330671253) (lf 121510330671253)) (lf 2089211)) (node (node (lf 42334217805837) (lf 7527172396562072010796) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953493657) (lf 1071984265065775208) (lf 12953493657) (lf 12953493657)) (node (lf 6241755165) (lf 9002902910864219226148) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 10256777044238889312262) (lf 792718755963994124) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17248559281) (lf 8560036922513145774088) (lf 17248559281) (lf 17248559281)) (node (lf 7047274535) (lf 8707908146763358076998) (lf 7047274535) (lf 7047274535)) (lf 3211639)) (node (node (lf 126456052375686) (lf 882790749182656534) (lf 126456052375686) (lf 126456052375686)) (node (lf 1044949476249747592) (lf 8707908115977032499214) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449976913) (lf 139649520484396))) (node (node (node (lf 11074117765) (lf 9371756723147742019612) (lf 11074117765) (lf 11074117765)) (node (lf 532529) (lf 1130531061630828592) (lf 532529) (lf 532529)) (node (lf 135804653068487) (lf 1107982273275625504) (lf 135804653068487) (lf 135804653068487)) (lf 14093884496544365527102)) (node (node (lf 1171471) (lf 9298077853035035983936) (lf 1171471) (lf 1171471)) (node (lf 1564827) (lf 1108016360619688046) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 9076870031144286797860) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 18143619768329) (lf 738675560569667598) (lf 18143619768329) (lf 18143619768329)) (node (lf 954875284611965060) (lf 8707745983091911983112) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266164902) (lf 1153052360450097232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)) (node (node (lf 11745452171) (lf 90170355646496) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 6494001592850987663380) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243) (lf 138550679928886))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299813) (lf 1130531062973005892) (lf 64325524299813) (lf 64325524299813)) (node (lf 5704851481) (lf 1108015258624950304) (lf 5704851481) (lf 5704851481)) (lf 17248821441)) (node (node (lf 15944596496403) (lf 1130485978969063432) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107765) (lf 675614713043927048) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 7305793455477668479024) (lf 942183) (lf 942183)) (lf 3260743)) (node (node (lf 1286173) (lf 1107970730014720014) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1153049057083326472) (lf 1646665) (lf 1646665)) (lf 68726792478797) (lf 139648178307096)) (node (node (lf 103915728511141) (lf 134150821412896) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747471) (lf 6493992586751244533782) (lf 7449747471) (lf 7449747471)) (lf 9298262528114529304756) (lf 123159530176596))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388647) (lf 1071965573368102982) (lf 12282388647) (lf 12282388647)) (node (lf 2056415) (lf 7674638258362913259556) (lf 2056415) (lf 2056415)) (lf 3260681)) (node (node (lf 117108257235077) (lf 1130531058946473992) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523341879) (lf 936823494652723208) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 7674737355146901635140) (lf 7852564517) (lf 7852564517)) (lf 3375457)) (node (node (lf 3557138469) (lf 1062934734143586324) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 1153049057351761932) (lf 57729796874249) (lf 57729796874249)) (lf 9298226494919463764140) (lf 1572928)) (node (node (lf 26941189316623) (lf 1062939682415673380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 9076680872263355498518) (lf 1728595) (lf 1728595)) (lf 140204310192311) (lf 112160387203096)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 1098969578946330662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364884) (lf 891802890870751264) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050675347516)) (node (node (lf 95118293049483) (lf 7896161321232462676012) (lf 95118293049483) (lf 95118293049483)) (node (lf 105565331554456) (lf 1108013062084804712) (lf 105565331554456) (lf 105565331554456)) (node (lf 16980386013) (lf 8707800041680603316260) (lf 16980386013) (lf 16980386013)) (lf 3195173)) (node (node (lf 118209782145171) (lf 936833944040112140) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953868503918762827780) (lf 1153012773199069192) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986798631) (lf 9003074066341757288518) (lf 7986798631) (lf 7986798631)) (lf 3342711)) (node (node (lf 7046750245) (lf 1044920335768289302) (lf 7046750245) (lf 7046750245)) (node (lf 13758980235) (lf 8781325800401094754324) (lf 13758980235) (lf 13758980235)) (lf 7449747505) (lf 116559910174766))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961004) (lf 1130534360165761072) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 1107993268392067104) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099734106302)) (node (node (lf 95667109314694) (lf 7896161336625625464904) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 140754334679156) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 8707655927592038826022) (lf 17114587351) (lf 17114587351)) (lf 3473729)) (node (node (lf 2214797333) (lf 1130511268139532302) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 7674737322161552801800) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 1153052362060709992) (lf 15638241481) (lf 15638241481)) (lf 3539327)) (node (node (lf 26941055082509) (lf 96767425511456) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 8707908119275567382548) (lf 130306155323589) (lf 130306155323589)) (lf 13724936101522781798484) (lf 116561118134336))) (node (node (node (lf 10134610055) (lf 112162266251316) (lf 10134610055) (lf 10134610055)) (node (lf 12148170917) (lf 1130534361507938372) (lf 12148170917) (lf 12148170917)) (node (lf 1549285556453179416) (lf 1108019656671526944) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3195139)) (node (node (lf 46732801155093) (lf 1130493675550572552) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 7231799291609604079624) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 9076689893756261417008) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 846763051944411276) (lf 137998641659924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436416071) (lf 1153052355618258952) (lf 5436416071) (lf 5436416071)) (lf 68726792233005) (lf 98966515908636)) (node (node (lf 130304812916909) (lf 747687708499165220) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223437) (lf 8781388851895389683734) (lf 6510223437) (lf 6510223437)) (lf 13798732086116386258998) (lf 138553498501216))) (node (node (node (lf 900803497552822404) (lf 138552156323916) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819292311) (lf 140750777180230) (lf 12819292311) (lf 12819292311)) (node (lf 1728667) (lf 9002803831672416895012) (lf 1728667) (lf 1728667)) (lf 3244301)) (node (node (lf 117110136348821) (lf 1130534357481406472) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292335) (lf 140746615422984) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 9076689904751377694788) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 98967590576260) (lf 1130537656821645332) (lf 98967590576260) (lf 98967590576260)) (node (lf 110514274869385) (lf 738668406630514702) (lf 110514274869385) (lf 110514274869385)) (lf 1040495) (lf 1753174)) (node (node (lf 97318524510375) (lf 140748495478820) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 8707754997987748134934) (lf 14295916691) (lf 14295916691)) (lf 2023669) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p24468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a06017807889ab102c014845f0dce1bb439286f50d8e1c7419184d50bc139fe064840b022a117c34786b90ddd39f62fa84409cf700bc73ccbaf027e3082726c13918411b56213842b1c9a04a2342c0250192102c0ac80e2800b013c216834302261b5400287190d0a02e273bc4a702c139d626e858e9ce70ab410c4e718052102c0648323022a39be362868b8e461a2a100c0390401355e363840b0e4a1b9c23145458a8a355a736c0c90229399e3668e670bbd10ce1038dd284030f1419c41d388661212046c20103a602340dd4e6b8bca139a72ec0491ca9327672e8c9c9cd30df42a04703884e0d5226cc7250e061362733c6f50e39399600f84091c1a16fc334c6690d99398e2a385729cc30a140cb4e5f8a8e163a6e3c1471b8d39763068ca69c2706e416345e39c261b1a2efc5e309ae177a72dc01f1c19396665083d91715395e2948dd69cab147421583429ca7083c0604e5184e6180c6524e4f88ea0f1a726c2871949392e28b84d89c1b13d4204832288870dfc7064441888211cc2214e4980d236b2723c3fb087d3916205832282270d0c0898e390dad390e28e843106853906298805d06a538fe02581129c7b003400481229c7700240924e398e0e1a3271bc06306a138d624d8e33897613326c7c0691b1d15e607a84a7083d04ae1f68578824f04ac00881269bab17bc6ea4e31806e05fa2bcc49b099915d62bc84dd0ae938be39786b18e1a1ac2716c50d030d38ae209848485031824268427b850209ec163470b8c2615fc3854e2781960492357ce270d5d38a6065810899cf02240584ce599ca339c2ca8ce29c4f1cac39c473b81de389a35bc65709a10ece17d83b289a7126c24e833c89a3134c23484d084eb09d439d87210d6d389e253830c82cb05440b24e25811202ba711c15502a202ba710c6d30e1f1c943874e1f811202f270ec63b0b15386e0d980149c3301541a147118e0e1c4270bc52f09cd3856297805b0329384e39286749c2306c410c4e0f8c221c2a706c033067516d627386190b6a1212351c6a302f1382e17983069c131c8c3684e079c0e3824617819b184538260d481a31835381e60e8c35033e30aa702c47109060f2230fc6110c3d380e4e58973027a04c447a8059133d380630882d70c3d16c630c85b09bff13b41b583209bfb163c0d882c68b6316c424240b58baa18b2059c0b3001602d26fdc4a3064e0f222fbc617097e17dc32046eb85e61baa6fcc2db0abe188a360c4c5061618be37d86fd0d81119625e862e876706c411c821e875f0ebc23283b29bef185425285cb0c6137d624a85590e1518be30b864f05fa190a086c4a90c5d041e083800d021937ce0028003074e026a6f8c0311bdf142c041c269030902060418009010137b602c80809bd700f419b46618026004405e465f800e198432f4de98a9a0e821dbc08b076e02c221cc0670871379e30b85e50c8211cc2dc46f7898a18dc6ad86f69b6700046d944398872367a6f2c3030c89378e27f83349bc314042a04ddf9b6219da6eec2170185376e1038dd98a6a06526ebc283032d3756180863e882b104420a84849ba714a40ca4dd184a20b1a6e7c4a3079937361c08dcb8a4e0d4a6e4c03d02111bae168830a8ccf199c375845e9b8f032c09446458c2e19126e2c4611b8713041f94dc1807e00526dfc3fb0909254e203845e8e270df46db46698cd21c4a4a8c95312a212126dec50d007e0ce234fc6e70e4a1a7a6ddc42708bd36e61c08db78a4e0d426dac40b100d1a9606682c68cd719ac35246898dde038c33586888123055404841ff840a07fc1634db388be360c1914db18e0e1baa047c08f017936be0cb85290a6a0e526d6c53506a136ae299819681a303440914da98196048a6d3c3ed09991a5e25086969b4b0bac0b14da381fa03bc00a40eb81d603dc00a4163894e058a6d0c4a30839367e29883549b17362c2624d9d8a6a0d526c4c1511b11066629a81989b3712741f683c89b331b2433fc7190cfd361e0a88d869b2f1b2c343c7070d0d365624e83c89b2718543174d918e4a1b1a6c7c535032d1b8634886f88cdb19b43704d8d8e561aba6c5c7290df11c260a887089b1312ac6c3c2e102c91a8e36686f50d45361616f8d729b071b1c39286e69aa312ac6a84d5789b2355c3624709895a1c2231fc6170c7d36060aa80bc8e130bbc0b245a98e1216a26bfc6b50e421cb26bec52b0b1535ee0d8821a9af3138c272858a9aef136c26e858a8e6f19bc39847358126154c6b945ab8b561c2639a87370e1135d66ad872685770a2c15d82229ae706c40f74d558c2615fc6aa4d718c2a0bb42b686308e031844380426184c205326b7c6bd0d231cac3484d6d9aca0c1a6b5c6bd0d671cac3594d6981aa16ec20f4249849206c417282c69acf053c24c815a9acb1ca435e4d6385ce03cc1864d6182ca058417381088e03126431046a78a120cea2c9c7230d4d16462c884e10b250306060800f01851b0e39f83070ce319c4361465d8cba1c0426c4d5f87f6107a385c5a90c461c2c394c72b0e51357602b80bc9ab71cdc39a4d5985ca07aa6abc7230e01355617a84b90c6e0c2c6a9c7350e6e1aea6a8c15101561a5e17581648cdf19bc34b430f87ce12c4262416382a203d40b1430d82a2058a150c30f05420c326a7c39d078d35362a882c10909) (q (ReplayFast.packedGroup 6 0x11823f5c7eb0ef137a6305841e9b5712ac0b04d71883a11ec1e44d6188ea13326aac05b0e3d35360258c8516d6307c5d68025010e032438c8684994f10b42178c98994b08d46aa4ca396d6307c0ac8bac9943016c03e4c9f8986307a64ac3d707aa325264ec4190d4d323e02e834e990f01746e54c77873e0242633c9eb13da1212610ce39000d0aee17f82ba97b713ec2a04baf80b20492045c08b077637a25c5c5a70b3e32aa5b6c3a71bfd2c16282833893e3148c2a0864b1aed27be02c807c900f35dc74747eb87ca0142395c64b09a11c9625081608e470f541e98b8e8e4311cc20f471f841214bc0ca471b98ea169c64847198d0e001a386c53506a51c1e09a8e708e0b04d473f411380a6044a381c36f1cc91c063088df48dfb05446b04685827e1a1237dc61b1a991bd601680788de7015c03c46f18c2237e205ac6150169056e0a7815a82bb053c0ae46398c2618e231ac6130c69188630886208c47184431146378c2618da376c36d1d45119e37e84668dc71bf437d46b98dfa1b8a33cc6b90cf11b7637a86ec8db71c3436e46b58e421ad2332c72b0cc91b5639586da8d9b1c1c38d469d8e0e1a7234dc7190d3519f6392867c8cb71c8c32d44678de6119a332c6f108cd001e33280068cc7198c003465b8cb6001a363c1511ced1ab6296834c8d570d9472e410d8c2a043234bc0651bad1a3e2948de08d1b054434b40d382a6034a2dcc6190b7118f630b863c8c83185c32046438c2e190a0afc15102bd05860a8816082cf05440b345518c361542316c6150c5918ae30a862a8c53185431446318c2a18c22fbc2dd0e01176e0328daa8afb019472b443380c210ca26ac3010bed06660348198849312a46b84217809e01545c140c387820ce2046c3fb087501460468c8f049201546338051160a32740278b8b00b2085c061408d811a04bc582805100b239ec03c408d811a2c14028814900b227bc64e807f0b7e00cc0168baf190e2db42058c2106da05644038e770fd510e62e5865883bf05246f6408d960a077c046431580b200bc13fc14500f10236582808d18ce14d464e837f190e0d5c0288059175e102c75186c70e4a1b9c381408d811a2c140efc02f00a20c5402c8078811b014421c8ca5193a145c2be8b0506fe321c1ab805913de27c45d78ea309aa1b340d184270dea31dc1aa86ad0a5a32842ca8c9f0bb606240268b8b0d1a023413f827903be0b1a2edc1f506ae3274582837f190e2ebc0d18c770d1a0a4c120457d84e215f46c78c668afb0c542be8baf04e22c1402880591b5115f60288439194a0d5c582837f190e3274276805908163a8c36686c70dea1c9438286e708be109c2ed83551c9614b42be8ca08d1b0c5464e8b0500a201642058ea30d8e1c94373807908be003475b431580a2052458241f380b6081c0ca41ed83da0ab40f94051993a2f6c18a804b17160144582805b00a6323c29a821703290c565ed8e4d17b62c140288e51194a10bc1248d8f04e2016c346831506ae0dfc6438e7f1d05085e10382171d3a31da346c051160a09246c7827100b614d47288ca517b610bc64e814b175e329c64385df86fe0d42028cbdb1c9a1b545ed8c6700a2327428b8eaf194a10bc08b868d0d1e1c1c35c86ab0e3e062465185de8dab2f6c36a8c669d7b38346c184629c8314c41a8431584920c54582805d193a16fc03f8baf0066321c653c4ed06da39c218acb05084e10bc7208ca483bf32742ca8c9f194e077c18a82428e071c0c22f4ea380523a8a759c05d1cf314b41a84dad80ba36b2368c5470add09263688e7904922f6c582802f00b21b4470ac12f00f1092672686d084031414100421585fe0922108c05b1c2a14bc10882151d653ad6297858a9ca3016c7304ca383ea18cc2c2859119411b466518b0502963ad464e8c8f06c614543688bdb085a0d0c36b87070d1a045c36ace51194d1b4664e8c8f06c62c14651802f0a2a016406586d506861b4439186e508be101c0848ebb851e36a275cc46b08753ade21381289d6b319c582805b1d02328a759c1971d6309dc1634ca3991e2ebc6518ca51d5f180c6534ca3993a0d8c2158e550da21c8c372845f081a328a756c4bf1bc93a8602d80788def12cc37b4e9980f2002c05f4dab851236aa72cc65f0da52c165828e5900923a646474e59993a2c140d28c671d4231dc72c8e9700d214d46c78bdb1cc206541388ca504123284217813b022e1a3c35c857f0e3e177a755c6d10e4619cc0394e59993a2c1464781a518ce3a8463b8e59193a2c1464783670a2a2f6c09d842d06861b4439186730226000c0394ea9850a3a9e29981929d4b065c0ca827703fd3a8e2768e449c5701a46ce40cf819e121220bc4171c55152e2078322811b152c0464e59850601940c8820704123962750cc9d035a2c12651cca30c12329a74fc42d06853a762ce8ca09d370a146c74e99808e01146338bdb1d2f0a0c6c74e618a66398270ec5471c3915262a484849d13032409a81148b7f052c74441d3886e074a2abc5570b7d3a56251841e9d27149c748c05d06a13a3e29185409d1b00cc03e4e8b89ea103c2e046838e461a0a744c02f00fd001609c800481cb032409a840b00520392101c203058d3a1e0a0840d08bd3a1627d8e6289cb13942c744258a4e0e141a84421884211ac2124e83975e) (ReplayFast.packedGroup 6 0x1a145cc84ff170e3a3c02e8d4517230f64690476987aa2e6213fc02f0ed2304402c827e96f70f54699476998ae1da46998b7b1a760e345bec14b01012dee5bd8d21085a043c22087691a6604e41b185150522044c36986d7000636446d888770712343c2768321074637125bdc7691a6600bc02e8b7a8ed31da45be8d3a971f0e1403e4b7d8d0a2e641ea87dd9a42109602e84248ed31a145cc83730ed20f54690476987ba1a145cc87690f8333546aa83d71a891da602e85bf06fe1c8a34dcd9d19a91a1602b86851a1e00cc5c3807d00f234ec1ab838906fe2df46998d210ed22f0c0a28c57182210b434d82908ed3015c3428d0f0f822de4019807d06fe34841c48d33171e3044220842d18ae035426181590fba1c943b44b8f80ae1a1468780330fd7052403c468580ae2e3c03c814b0292315c5e18c110fd61b2c3438685171b1f045bc47eb80ae2e3c03c814b1786102c0148b8d06ae1bb41918d3b09f21fac65a4b8f971e33545c68057001600c465a819f1a760e141c68d211a660f4c05f820f1a892e3e5c6835700ae10cc0f982071a7614d40c884ed1a4209c41418c111d32014c0a58bc3085a1c1a3f5c057006201e45c6835706360e141c685011a4234cc0c1818503b209545bc83cb074e1fac5e181451822110421687ce8fd70094097840b0c4e1fac3654b8d80ae01f400b8031005e00b465a8bc316f213e45c681df1822315c20586851b2e0c8a5c6c05717130db469d836906b234cc6dc8d208fd71a1c3f580e6970f00cc1c5807c96fb143c28b81f319a92dee1c1807c8fd7056462b40f381e60b9c255830c8f83015c70f47239a66343c0cf8cb50062315c73f83d19786052c03c43cb879611b41e846278052189a344c42d17c10a460298e9e8137170c2734085813602143f5835700a21a245c482910f822df4029842d1ca22e4c72186d71c721c8c02d852f032e09c47448e8116f52e162d78e0d0bc21b3436547c181361a245c4808500a2016c391852f1bad0a4604d814916fa1a245c4808500b6014421687230a5e35540cb8b85046e0a443e04b83874615ba5bfc5a70b3631f25b7c1b909cd2dae21785e08137399404d441988320cf238dc4e10add026e04d86891922183464d409b80a2169c04d4705994e2f6204dc08500b6026c028808500b61c7c64a8689810a016c6ce409b9b3a31d2042c051010a026c5c285a7171a18345ca42178ba6106a042ce650109045e2788087004a070c04e8d9906410216028808518ca017463640858fd6021408b8385183e014464f821717b204e43fe860d09a1085e3f58085022e0e1460f8059042e04fc344421780b21fac1c2838b190a014464f8357042e1a267138bac842f102c01483e11721045e04d80510e3601741eb8cab06aa068c2968c7c810b01441ea87eb00a2021403a8c6d18c902163f58077025e0d5c028804d0292052c08b83850716327c5ec8bad190a3534064840b00521a245c8846302ae0e8c37380af010a197a08bc09b00a21c6c3828c8c818f032471f409b8fd6031c1c2809b17062e2410b8521022d2d96205813508bd045e3f5838517120d5c0288b7f16ca2df4216811717620d0a5b2c0510fd62dfc261838b170e0e145c4835700b22dac37a8b65004a0e9c5c780591722102c5b74b9188c6360c18f4b6b825e05145bd80290816118c37386e51b2238247068e55172217f45c9469b9762045a04dce650135189e205831e822f130c09c846081371fac0638385071632141ab80510136307c64f81170d361bd208bc12f02962eb4014840b08c61b9c6c88e0d06460c7c64b84f10746324c0f08243016615d417086270619026e3f580c7070a0e2c642835700a22dac1d38087183e026c08b802f00f21a6e02c869a822f2dac04383a70296026e5b58025175a328c205809b1b320c7a06bc3170485031e06b811717062e246ff82170fd60d5c0288b7f0986031c5be8139085a37d25d8cdb10dad031e02c805116fe130c3f5835702921bd45b280c7171f04fc5b7ce2716f5031e0638b930f6739542158dec818f0a1c6e381290bfe2dec0638b910042056420686888dd335e42fc411781ae014472587eb01ae045c1c74173893e18a208bc1170fd60d5c02883d5183e05cc34dcbd90d3304e43a141738066016437a8e2707aa2dac0438c9f183e328c5d6813f004205cc34c869b0cfa1ba404d846307460ea4203833d0a0a14245d8840d1965045e028814907aa2f6408b8c99194e09cc14a87b2822f180c64d40d780a2017406b8c6d1705035e02e805101ae2e342cd8e7b171d035e3f5805d06ae014464687050dea035c655804d07ae0d54298852d17be309465b8b6f027209cc2178b6d1cde045a06bc05d1c4e035a32dc26b0835035e02e86f5009a0f5c65583550a5a2ecc5b780290dda021c36286c90cb619fc6f980d707ce355a73fc4c3027e355a382c7eb00ba0d5c0288149029601341eb83550a6214b45d98bdf196e09cc21787048d131a242314c8d8fd60dfc02e8c8d00a1355e6ab86ec9cf714b41aa4e778c06320a738c49d078d31b61eb83550a5a31b2655c3d706aa14b46554c8d87ae0d542968c8c96db00945b64e6587aa014272ec4f50645395e2178c809c9b13fc19c4e4b87aa31926ffc5170a4232426fcc2e106192f862158be09beb0d0c6f6c6d71b62))) (q (ReplayFast.packedGroup 6 0x150209bc39d0aa100866a2800716b22abc55681370012075c69d87cf00422de401b8cb5033a069c66a8cf30a523a9418981dd048500860eb8d3b002e00240038b59004233cc0d081a719aa32d4294857d007e00ec0cb8c111a1e2f0c13880450266032403986750ce636443458115084e0c446998dcd085a3482188c3d306223482010c1d71a76005c004800716b2008466a819d196a00fc01d8d0f1786008466a800716b2011c0a080730cea3644706860b1a91152e1c08e36862336e469983a70c4d00862198b9907b2008469041d7802e0024005800716b206940d681ab19aa33cc65a803f0076343c5e181d71a420f645cc80bf840e02fa0ebc4ed000e2d641b881ab196a06b467981a519aa2abc55687071d2e14d45cc8c111d4a010c09981d704ca01cc0c086750a1636442a58d48826f35140038b59155e2ab409b8b7906221a0465a87cf1a7606940d6836719aa33cc5c48d208f9f1a0465a850106ae001c5ac83651a421a6e29385408d03001c5ac83570356067469d8cd50d0234840348db68d03001c1b28b588623001c5ac83110d0234ec3e78cb5033a33542be869b18211f3e2808185000e2d64133814117851a060038b59155e2ab40d281ad035633546798cb50d0219ee5bd8ea509b606140c1825f039e07fc163827d03210c460038b5900322abc556867b1a420c445cc804300e619d433e87cf1a7606940d681ab19aa33cc65a8b8980d214d47528b7b83ae09940bf47cf800e2d6404387cf196a067466a806900430f5c01047cf8a4e001c5ac80190a02060c0de809d07461da468783a71a661e361c085408ed30df419c4311800e2d6438383111a751c8e3068d4a8e0f018c0038b59034a06b466a8ddb19e519ee0038b59155e2ab41ec8b990cf634ec0d281ad035633546798cb500c2081c0c8819504ee09f426d869d830a060c1328683839e0b1a33dc00716b20c465578aad0cf633cc2198cd5033a32d428081850306075c0e7825f058e082e1058311048119ee0038b59155e2ab40d081a719aa32d40308c20826f35140038b59155e2ab433d8cb5035606740d38d3b19aa33cc2198529173204dc0ee86831d4904de0038b590cf632d40ce8cd5035634ec2be8c1118ae04dc0038b59034e33cc3a1876f02ee1dcc14b82428d3704dc62b468380d22e4233dc00716b219ec66a81a5034233cc69d81d9017119ee6a2800716b22abc556867b19e606b469d8c210d0301a40308d2107b22e6233dc0e303b2060c71884db09ba097c75281ff001e064c0dd827d058d038e13280e28cc7142c0c243d188d210fa0b8c4db06a102e628081828133021c0df80230096056404c867b0d021a0c34e80b9045605c20f1c473099900866dc8d32800f0084003404d82b21d6a010c04d19e6008465a80c780621faa010c1a9033634ec2be8cd4800f001c5bc802d0042348402e80c7171e34ea071c1e302fd031e0108d2100ba031c213869b084e038c64740c7809a33cc063876881c701741ab8722818f0084690805d1822038c5cc804b000e2de401680c706ae0dfc68784ed00f2363c13887070cc5031e0108dad1a41008660880e31732001c5bc802d07a200846508cd4804310b4025802d009a33cc29081a31a76008436b8e39010204bc0a580c717850086216834300420d646998d0f09fe030a1e8c04d19e61e3469d83d10ed3068c66a43d186ae30442168b9900961e3469d851506861b4c6c8805b0ed234cc1c48d0f0dda0f423c6cb99071a2dea071c00717190086216835f0685001e0038b990042015c049804d19e601f401980311a1e32d40f681bf17121e32010c04d19e6038c69083850706008469d40e39822001c5cc833f085a11043e780e31a751f3e049838b071a343c69983cb074e1f3a071c057009a33cc0d18cd51bba16746a240218b4e34ca003cc1101c6052c5e180c9004204bc043804b0126052c5e18c5702b21d6400387250d8e38e43c0877d088e38fa610c5290a022ece0cb8195030a08540c140e381c630445d98d21088210b43a9813918ad307e28681849767024c1bf83831a1e34cc1e583a70ef5038e0268cf30126304407186850882017403d8031005e32d40f68bc3037e04d43a246858ef21d0c228877e81c7038c331c14b1785038e097804d19e6021c608804b0192008462b815901c632d40df809904ff19fc33140e3982203246f88d49081a1c64071404d809a33546aa8d450d0a2e6413f8b90975b00cc1c4807c8f8314340c1427f809a33546aa8d4500b609fc5bc802d00fa0e141c18d3b0b3634ca13fc04d19aa363c138805b04fe2f0c3428b99010e00843e083830e1a0204213812f023a304402580c9184204523e0c685173234cc3e0804d8d0a2e645d98d3b009a0e341c28bac8fbb07640c1404d83be2ecc69d8c110fba09fc5e18135019201342908be1885a044a5d9c04d04fe2f0c28b819f196a37c40188d49081a2ecc69087eb18222f7e09a8bd9852210b4333c6670dad2ec6064808700422ec23f5c0590fd52ece02e807d0e470dfc1c18722976339641484bad96f634825c9c03102fd01361ab804d1a760d8c1b68d211a1e13f602e8e8c809b0d5c3428b99009a09fc5e18b931a1e0d64690805d0a4e01f42a08031005a13f465a8b791a9209640438b9503be30425cac02901921c640724b9386ae) (q (ReplayFast.packedGroup 6 0xc6c1ac83cf112d0ea677b8f09055e0b040f7888f0752120c2388f1506360eac1e788429e2b23a41c389318b4623d2421cef71e120abc16081ef111e070c42143a983860abc16081ef090611c41e688f107521e3a279c4f3038605e40d4825911ea243e3058900911f23340198031005e07042d18923111e181c498488f921e244448d82af08e20af423f892d04de108c4474f099e121bec2d189230a46248c15782c103de06840d389131222328665081969e131bec77b8f091e2a3c6478d85a31e3a295401f8f1f834e27ca78ec35d022d3c6678c85a314dd3c66296835106ae0dec78c8f1b9b02168c4a44f19822e3be278acf091e2a0ea42d18a829e2b120c23883cd03860abc16081ef0f1d3c260d38f08904f0544413847108fe038420e889a9e1718344ff4f099e1201b477f81c31dee0abc16081ef0906054c238847f02aa370401d8501079e3bd421181a1140e258c50f83ab081e226a784c6fb0a46070c15782c103de065c7848ca1851e328208bc3ab022d3c262918197055e0b040f7847908fe15f4730898b13f610fc217813b052a200a494c2bd08fe398478546fb855e0b040f7848308f20adc23882bd08fe1bec784821b1252069c0d6859913f22a5c28085291cc23c5278bc15913953c562738f0b9dea16e2494c2af058207bc77b85991251223e2078259111d24a6241815108e224a447e81c3006600bc1e78a5d12f20eac7854f139e2600fc01988dc9e2723a401889e69e1b0a0c71e4f099e1a16647844e6d808a04cc7364f0993f206a40cd8f089e2303144a84f0f8756210a786cef7055e0b040f7848302a6054423881551b8200ec1e7859914ba24a44bc83ab03863c2e413815913a53c2650d8dd3152d070678481c1124d3c260df81c313ed07ee78481fb03ee286a784c48308f211c423f893903f22542783c15501893c16062893a9e0706744724f019e020ea41d2891a9e03247c1d58a509dff3bfc0cd81a711c13bfe4ef81a111b93bf677e81a90346277a77ec9f30336284a77dc6070c813be62d18a549def054c0aa80148383070448840b5894a0ba405a46678856199c72a4c218a6a01a46104ef584d20602779c09702b93bc6282850308353bbe30d854d090935262468d489ddb1c2401a8c6a9dd705b40b787409dd30e641c8852706a90a8e37084c4839b11ec23a843e8393073415181c89db3129c32885cb1d8539a63088e689d870bbc3164ca9895a3b0a635c4ad1db12c265848ca9034a31aa773c303044317b425f8640843b088415a821c9dcb03d43634e699cd2188a771c0f508393b862ad823509713b7e11a855d07c212e276ec4bd0c960c0c3214edb8942358a76cc2ef06193b5e17787090786043231acd530c69195624f86549dab100c0694dd78c9e0b8c24f8dd70c593b4e1718d929da3195c2674ecf8a0e060a32ac6551b253b3624a86229b5308a46d445b78b6e315a765c50703013b262f786409d8f126c6594ec58a16141c31841af835e08a40e54ec385de364a760c4bd0c96133a378c4950de13afe17781629d6f180c22043b187360ec2757c4bd099d3a8e3288d0e9d3f140c73144b985ea15fc25c85a89d3b12f43224ddd8972377274cc2d70b7a1882741c5810e013a062e58dfe9cff11d41e64e6f8a0a0cea734c4670e61399611b83069cbb091c6a24e598cea01ca725c3071c8735943114e3f8afe16a230fc5590c3d37fe1768651093e18b26a2c5bd1a8937e607c841e9beb12846fa4649897a19242674df58d1a0c3401a809f01d200526a2c2d71a8a18826f9c52f032537b6250830c9bc312f42664cbd833a32f26eec57f0c6d376e28381849baf0bf425e85ff0c81335616f823919a937361fd843c9b8b127c6594dad9ac20f326d4c5810b5136661f884d09b0f0bf432683189aff019c6d445a98b5218da374c52b0dd13536298834c9a97161431b4d4981b6056a6a2cd7f04b934ee1fd841a9a670ad40f54d2181fe0c32687c5cd0c5933ce2e5862c99ab0bec18c4cb7894237e265ac5dd0c6932ce25d84ce9957126c2674ca7883600f45824ca3807605fa650c5010301327e2508d86993b12840b24c9b80ce0d3a64cc2ff1d62088a64bc40b08c636c401486cb1c8932560a28e26991b1404643c031030532161c28c8698af03341294c25806a02c2608c4bd0c812d660318e788d03148c6f04021881e3972003c68100421c8c0038cd48e4701846ee4007800e1c8c5ac44e589c613925e1c01b06de39125ccc50b03012e3627f8e688d03001c5ac868119aa1c8e39181a51a751a762868b8c8d03001c5ac8b9900861a746798c251a761a042be860b182235246428bc30266069c65a868f06ae01cc33a8677081a36446d8845f1c1a10b462b4c85984a34ec34e8cf3000e2d6463681a7196931b601d86268b6716cc1294c579a1e0df46904c25800e2d6434e81ad19e53086286803f176509b601d850b04da06125c8c039066d2abe286803f06791a7601082090a5e39d401082090a5e06540048193000e2d645578aad0e4634ec0d58cb504fa09dc34e4b8f8196099c0844b8d807e0cea5c4c37b01852de627f838701851f3e01f8c208ed300f464e40c38072030a383c4ff0ed11a060038b59002e007400d8cb51786189e280855184ce06122a5c0690e250c4e0338db68623149c2a541d7870e) (ReplayFast.packedGroup 6 0x238410d803b03f2234448288ed11d211e4238847f08761074205842b11510c461d483111056275c294852713a5275e1d48311058220ac15b821f009a13ec3c6819513a706844e1ca1b14160f6449c462f8c5e0c3a188c2af058232840f4882b056e0c441ab868f104f086c7834311862205540a982af058232840f48dc113a620ac15b88271e0e086c294860b1386012402286971335270e4e186731c12275c52e8a4d0a3639541488a650bb6265a4ebc9c30ce6382433a8d911cb629ec72d8e5515662af428d85db052226aa4e9c019003e246a4e1c14300e5209e0aa8153055e0b0465081e91b8220ac4e08dd3104e1b4c6c8860b1cb6275a413c9d30622270c28d8153104e109c092842d130d374e0aa81531b820b0415b80c504361a3c14a8dae994320ac6c08ca08f331e6411782290f151e663cc878699430ea416082b7043e32846e981fa994308cc3c34799846a1e62498cd81043e0652494c529194120ae0268547105624c44944ec9803a00644884a318b16191c764493189f615c429182af08f20adc238858b0c8e18b42fe8640925301344158371075223d42a381a1034e284c4f9852f0a0e24a4273482b86e20ea41608153055e05540f48dc1105624c4518892314aa00640d08a4114262a7c2978723032e1a5c4a48271133e010c09d842f00e619d43398d910d1638347448a9b04da25ca522c3950ef129060d08e61142528e6291858a9463148c026854708f20adc302884308fe148c15782c103d201342838547057a181c514c5b909cd24c61b8804d0a8e0abc16081e90a0e20ac0aa81531b8211c423f88e911ea148c6dc88ed002a139c01d817b11a210742058a2911c2015444888ed02a211e423f8905087624c2514c8ed02a211e423f81970e4617a446789050876013c498c42b0cce22bc06d883a913f0a3c0c248918c022422415c15502a637041ab8e790b5a23b41ac88e88b5b0dbc1b28a4c86e301341608153055e05542d6889106e2227c6e081e91055227e1ab8e7906f20dde476835b11d10dc62d6837106e623c21b8c2af058205540a985ad06e237040f483a906ee247c02881bf0edd0dc644f837106ee294244fc8f106d623a2448c5ad06f22242415c5051055224647e859d0751210e320858a8b5b0ea40a981550b5a210c4748dc1111f06a446e4843835a0ea2415c3bf1cc516b62d683a8904f01241a145ad835a16b2381c15302a200ec08245ad919a00940d481a311ba23842d686ed1c1a234413689008b5b3984482851308f211fc3628e090b3a23f4297869711aa10fc148835511d913be2a38e1687533bdc2d683a9146a11e423f8703140639845228827132610fc277835706c61c3451644ef885e13bc47280770ef113be277815302aa06ac4f18dc1007628a44b28bc31b062d92413c15308f211fc404c283025a3a5c21d45ad875228d40a985ad02460a0c50187031ded16b62d68ef68cb7054c0a8847108fe041432d81028b5b0ea451a85ad14061c0e0cf81a513c600c447245ad8b5a28b429a847908fe1bee73086d9887e0d522d6c017132628d428a83630522014c36986d91b2219e42d688e5027601ca2d6c033005e28a437689648a3313842b944ef89da13bc514803f13c513ce1df8338875305540a98015009a0ea427d8479056e0af423f84f30a820e045168d810a32151c2c584e70bca3bec2dc451992760f6451e43a9875228a437d88e506de005c02684fb1c0a202428c854709ce15bc2d6861d0b86290427a87028a3328a427d82bd08fe28f452486070c0229042dc8a4509ea38342d784e70a321b142a1865c9013149c40186a38d4628b2401c2c1056e055429185290436031237dc3a9009a28a40178965122e11c423f840b083a1bec5188e05074e1f3237dc4fb08f211fc1c685410a4e14945168a4508760d6421588be8753013416082af007e07a41d446a394620f5449d44f385820adc0aa85230a52149c51e821b145a0f6478243a9875213ec195838706fa28c451683d31cc628f21d4c03311ca00f4238847f07520efc6f185750b96107a1d4ca31051b0dd43bc404d85820abc0f78ef7009a28e448b83a9145200cc472803d12ca050401f89e3038a054423c847f035606742798a35140639842be8529148a10fc4c98197085e20ac401889f01c20a3444844f38066239401f89e3007a11c423f841f0356182c51a43a9809a245c51c8ef7002e120c238847f063613c41d583cf075207144f18031007623944b2841d06de05045e1840b10121b3c45e867900e601240238045145a280c4c98d9d068a04740cb43a988e2120c18d83cf009a245c51c82af058207bc78741c186360d5c41386a30641013677b82af058207bc1d4892709e623e401881c100991a861d3878e809b00bc4bb8151009a273a04cc131013113ce1d482af058207bc27981ad152513ce0d389f70a0206840c08a170a520a3c0cb43a99dee0abc16081ef090611c4784888f03860ea401983cf0d421bec279838d1df11bee0e18f0e8d4311c40198483079e223c01981c307e213ce780878e87530abc16081ef1dee3c2444783a909e60eac474803d12620e8c238847f1bd2378a279cf090df63bdc15782c103de223c1d48e7911da070c00b815510863c4c474803d11a213cc350867f1e2a02f44674f15810e0272421c48308e2)))) (q (q (ReplayFast.packedGroup 6 0x2447281f7119e018427982af05820c7c0f780b91dfd0c7e279801903ee233c031806111c2017c47282c1056e189c47e821b03f2224418f462789e6146e29189d289e700640fb88cf00c20ea647088e5034623d21c9c36311d90c7e46a88e111da11e415b82bd08fe24141458445086209cc45141f780320c7c47688e500d223840fb82b7016e0b0410c8770863f02dc46688e5003200241608151056e236418f806511c208640fb875d1dfe068c0ac88f50c4e234218fc33f08f211fc46a843d085a1dfa13fc52f13a506fe13f836d037d09fe526836314a906fe1ac8a6e81331414019838909e5006600c8ef7005e00c404c83a9035224444b089b702b20c7a04cc1bf124600641d4815302aa09fc6c0894913961d9404c8973005e005204ccefd13e614bc04c8697133d0c7e00c83a90582054c157815102aa08cc00a875b006207a213fc1bf00320ea413f8d8105820adc10f81bf152e3c1c6ec894907b229ba13fc15302aa09fc77e41bf837e00641d4804d05820abc23c82b709f60e342a085230a52149477b821b0c8a00c478381e903f60b0415b821b046622342bf89f90336286a188c653063106fe00c804d090611c4188858f07920c7c29781bf07262a0c28d819687270064188831f0a5e01340cb83930a0e00c444f4625880e0374381896e872706fc1d481c1835201420dfc3a90b4e0134188848308e200642c783c9063e14bc0cb851b07520e4c1608153055e055452a83a7004a0054018802f03d227cc4b981bf09f207041b488968a3714bc2a38479056e146a1c9c311063e14bc0268547090611c400c858f079211e415b81970726248c28dc4fb146215ba1c9c5a707510c7e18f83a907262a2c2ce8a82872700640a9815504fe0ea400c831f0a36120c238858f07920b0415781e907261a844548a5c8a371d94312851a8ecb00c477b4625872606fc5c5451b923e06fc02843718a522f6a18fc2c1056e0c44294893086230ea4188831f0032163c1b883571dfa120c23c847108fe36dc28d437187520dc41608311055e0c7c0f48019090611e4238847f07923bf431283850a37146c50546259dfa120c23c847108fe36dc3c6851b8336319a1b8c31f0752244c0cd891086c3191c31643118622146c1b082c10a36120c157831f03d20c4400c83a908e2163c1e483710bc606fc350458f82a605542c745e387aa24da2c7c0330029146e18f83a90a363bf402682af05820c7c0f4801909f6200c7428e050716150228dc2c1056e209a1c9c5a712450dc61ea893c86c30f54486431f82aa054c13f80188623283c00c83a902a605540cd805104ff00c400a417b8b161834320401985820adc0aa831104fe0c7c535817b1516006410d80c507b2251200cc3a906220dc413f80190a5205ec16082b7126105ee026854707520dc4188827f0032148c2c782c1056e05ec6c0821882f701341d48371062209fc00c82c1055e05ec1c981e882f7151c27d817b0ae10c7e02683a906e20c4413f80190906054c2388155063e0d8446e8dc10792146c29184fb0a8e15bc15e847f1212189470e8a2886c30ea418f827f11da0dc41888019009a05d477f852913a60d8228dc8ed06c30f4c47e431f8752069c13f848308f211c423f831f07520c441b8827f0032146c0aa81531b8206841b08a0a8a370c441d4837104fe0064026839308f20adc1e983d50a36151c291860d0c0a210a28dc483058211e415b847108fe055410d8f10872705540a98dc106c30e44347435d94ba03640108ef515650c7e63383d51b0224da0bdc2af08e20af423f882b1c2d03664fc8c6d12f102562be89a68033120c0a9815108e2055449188f5150629bc00c836100920f840bd81bf13e637041e4839314aa20e404a8015007625cc06c867500e6068409781330a36284a06ccd910cbe036418f417b924623d45418a6f07c201241b080190906054c0a8847102aa069c4f98dc107920e4c52a8839112e005401d817b12e622b406d80e100e6178c18f427f86220dc41d4835d150609fc2cf8a9684ff0ea4188837106ba23d4541892302aa054c00a848302a211c413f83c914aa0e9c0d389f3007625cc78b8764921f170c316427f809a151c1b8835d124605540a9801507520b0415785051b8207a44f981bf0ae600f44b988f51246005c0a883a306560ccc5ac89490f221d6c02180871e2a036413f435d86ba0c4423c847f0e263a5c730843f1dd2372a453c605087d0d7648788e1062223c4466835d0a4e01341d484830582054c15b847108fe055477f8dc118da0f2447488d1083a0e9c20589d3043623f40fc88a693a713ec15e847f0a8e139c30586050b71243e1ae83110752120c0a9847108fe05540d08eff1226283c6e08c6d0792281c20e8963074e102c3e648a98b3e2942415c5c30b721804316478d941e281c4ef83a7037e225a36cc52717190d761b883a911ea0684509431186e20c4447a835d075211e423f81a11482284c29a8e970db10d761b8831111ea0ea40a9815506ba370478f435d94de23d452a835d1489146e786899e862320ac1d4804d05820abc27d8ca103d20c4446688a90f1a23b447e851b02aa054c6e088e9004a0b0415b83d9119e3c1c10d819704e2243c4488904921f15041ab842b170a243a454c8fd02aa054c6e082c1056e14a429385251dee) (q (ReplayFast.packedGroup 6 0x1d402b805b00ba01ac004814b08e211fc44681bf0bc639bc6f8841e8263284c50580bb86c61de2035c47908fe10f416082b7057a146c3028223051601ac4e180bb128229f453b81fd04e610bc45140bb856e11e432280bb156e09cc218886a81770f644ab842d04e6228c2c288b280d724d405d899a804701ac011813100ae016c02e8059131e264c49a899b03461352098c0230dea0062011c06b02a61894011898b00b2049409182870dea109c13889fb122204c44f9865b00a213cc2a386990a5a0dcc3bc837f0b16279c3198e6716d91a6623c847f0875196e23c847f01020e0c21d44f393f227cc2cd80508047008c035805700b6017402c8935131e266c0cf84d5933e146c05dc3d9134d008e035847908fe04c405d865b0d320a1c21d806b09e604c405d865b0d320a0c14386f50c4a008c040819f1246120c23c847107060dfc1e484cd03f6227c1d384c310f9008e13884271226284c51180230a2602041ab834506fe1a6c5038a1b170a151c2c58a1f0c12135234dc3830b36283a34cc47908fe267c0cf8803131d196e0a9847908fe048c4cf819f131e39846c784448177054c092899f033e263c6aa89a71b3a266c05d8191040e196a05dcd55134e266c05d81f30cb502ee4cd89a702aa063405d865b87b224d2098c1530c0a04c4092860d136513ce312806b02a6261c02c812502460a1c14189b7026213ca312c0310e0504c623c847f026202dc21d413188f211fc1c2843a816f13ec34d406b80d600bc019869912ba2704238847f083a102c09a875080d701e404086f300d6017402d813105820adc2f1851b0716088c32d80b70d4225143128a8a8d430b0415b805b0446017435183d50d411a8e4a08a770c4b07f43b845e38bc607ec31283d51152282a312c949033e24e22f1c479090611c423f80510bc6319a279c9bb033e272a0fdca0f033e2a0a098c06b0a0e37c40c287030306099c0f3801900b607ec312874309e622b409889648c4b11c423f838b083e39ba0fdc1e70032015c02e82b70582016c10c82671be20544238847f08461a8c47c851b03f61d743cf87471072189247cc6a30032016c3a188ad89e6380c09881a312c51a8e00c805700ba1a8a035c099021e11e4238847f010201e41ab838d0706010402b805b087a196c20e80b7115a141c381818303ce23e452a897300d629ba47cc517034624ec48b8a2d17622592456c47f08e2107423c810f087a202c44f806b115329bc0cf89ea913f279c0cf8a54901725cc0cf89608e07076c76740b788fe11c420e8479021e10f45058a0712c601ae216840b026a202a026c8a9150e01ac1ab80b714b201344fb802b09f21c0c47c838d07062a4c5398515033e285c44f89a305221b4c6c88e4512ee00bc0a5865a913f052478687ea8e071c0c5398049016e296402689f7005601ac1ab889f134604ec039806b00da1c0c05b839514e629641ab86750ce636447048e5b0d5625e244fc06b00da1c0c05b8395009a27dc0ce857d142d1c0e498804d816e2964035835711522a1c3818009002e00dc018803b009a23e44bb889f14e60e0454981410dda1b3c33c81a500e6285c0218dd9040e253244fc703006223e4024803b12ee005c0358357028201cc381806b00620cfc05b839514b200ec4bb840b11f20504024801706ae19d46c88021115a2aa2381c89f04da01ac1ab8703152622a4543838114e60e3447c8049113e25dc0a080b714b2102c456c5fd0cce001a44fc8a9150e01ac3818a93071a23e41c08a73016e29641ab8aa91cb61b1470486ab12191c0e05b806b02a611c423f8155113e23e4456841b137e1c0c03a8014937f22a4543806b113e23e405b8a59070629cc28a84ed06ae054c0aa8977005239143628e090522268c02c8014915b227c6f888f8913f14e44568a7312de227a456c0b700da14e4035833f072902de4548a87016e22a4543806b06f629cc1c488f900920e1c549851506ae054c0aa88ad13ee37044df8977113e0184032894d1762268a4dfc8ad13ee249e286803f0aa122b64548a8700d60e2447c8387115901ae4df877900d625340318057146101ae3bc89bf00d6268c02c8067146101ae03588f913ae29644548a8702a2274c0408927139e1d640ac814b12ed02de4e9892680d7290408789bf016e01b403589d714b21b6444f4a418ef226fc034805b146329cc1b288f893af1de44eb836f11f1275e4df805d06b229ca4dfc9bf1526275c52c8a2986da1de24ebc15302aa00540aa81531b8227dc4df8a93006606ac47c49d380720f0471149bf91522a1c6dc8a730ef20d9447c8b8706b2296211ec223047925e655485fd155925be0a9815500d20052498c9f7033a06ac50b86fb1525247e01b8ef6921b181455648ad83562a4a062c20701891bee2be852908f211fc03486fa8107020c0c28267083d22a61ee847908e2273c26684c30f01227e50b81a5152503160aa80610189189e3138776912f126416e8622912329240d08a2486cf28d41b38a2c911b026402e81be907320e4350484380d2376235fc6b10d7d20e61eb83d514ed20ae23c847f104f01a429a8e970df5200e730843e8f1b27e40d58a968d43120c23c847108fe25144a883d31281189e3ac816d0f0113ce4df89cb034626ea18fc31f140606b4509431f8342069451a41f78032) (ReplayFast.packedGroup 6 0x5ac6a441d789fe075a014c0291c890dde16c837686bb0bdc1ae415d85ba05722d9c4911d3116b61b78e5a804300a401045a980b232522c7c4a71a41146e24f864881c700dc07142639ada38020bac50702e9033613180cc8267142409944f3807e1f0226ac2e30ca911fe2568ec2886301a43864419807e38b21c9c48907d213121bbc4971de50dc625983e71c7d0d9e0b28eed016103f607e816686bb12dc65a4301897a0c0432042bd8ba6107a13fc2eb1be908f617a8581045e16a20fdc5d31bf1057624c815c83cb15b4086417b8bd639aa0bac03703ce061a066c0cd0b65051628381e5030504ce01e841882630e2c749412380b2032c0a2812881cf14b42c540e580120d4206fc4c10cb103661938398818b0efc2b740bf80c2387a059c1411b69027604e874901ba1d7a04ec0e101be1d02021c4ed0641006e1bd801a8047362c311401b877e36f2002c04d000a010c011831f0166012c00c80690086008c0598507009600640048183037a06141348267063e01840328041017e06b44b98923133e252400d8133010e29bc28382af08e20af423f83d907aa2a5c54185470a5e385c2dc8e1d0c5a15bc1d183bf013a16b433e8e58817f010c011831f0166012c00c80610a0e00240c181bd030a09a4133806500820abc23882bd08fe0d9c516893b12ca245c4c9808707b2006c0998a3d00e6151c2978e170cea16e470e867d0c5a2e0c04e40b3816628d40d589e2816706b478f40238086008c0fb88e511ea012c4474077851e0a6c093404380ee010c025802303ee14a4306889080ef010c0258019001213ec0c2802303ee183428d828f11220b0415b8061043e064a025c03700ed010e0258f0b034e183452440179dfe280c78189e2800b0134002804b0086005c30681fa812b26dc0ce89ba802f181400b857b0086076c381800905820adc6c0823c802f11e415b80170a8e148c0bd40178086012c27d8a1b0b1e2adc0ce870303b6007406c80170302297477a825506de2acc05f835c8087181437d80e504fe29dc01183710166120c062847108f211fc4a883570096039c764804302760252021c043156e3aac72a40e78e0600242f140e58c0a11e4294847f01ca01a46c7835512de10fc08e8f0c81cb183453f80c501c902ce0a881e1026202cc01c83c3072103961ec860d12b1012e011860d1211007601f8702800b01340118153000a05d4283870303b600ec01b8ef50012005c01f818104aa00740258f1311ea234448084ed06da391420586cb0d0e36c438880e51d1623542d78905050e048c096812f1b75012e025897312462a6c52a8141081613d45e186cb0d0e3c5c073404b834a0de44898963143e281c72d814108161b2c34380e702b226ea00ec04d000a141c0ed818104aa3bd4381803f0076005c004803702ea008c23c847f0c660314730843f003a0ddc02589491266255449e83790726396a1bbc99f132e256c4d783771355012e025842f153e29944c084ed17860e4e6cb80e480970e4c4c0804b125d0e4e210839312fa25a420488808727012c491892d12360dde1bc8e5b017f16bc2c2404b8276010c0438b9514aa29841bc8e871bbe01ca00ec0171e26234446688d5119e0394064808700961c62002c023037e007447a80050c6623547308905085e11e423f843f02a6055446c81390ff6053400a8295007a36bc6c783770ef1001601181bf003a23d406288cf0c66235403488ed0726145446c800503ea10c200ec023037e18cc26a80bf003a01a4537806109e5007601181bf0c66135405f89f3003a04ec022847908fe398454f843f0cb619cc039835706ca1c34537465b9c121aac6ce8a6e8c67054c23c847f00ca176c40440bf8356008c0df863300121c7c3c680bf105627aa05fc3d9017e24da319c0450356008c0df86330cb625840a0801b06f2120c23c847108fe25bc63385151d560a4232dc50506f2120c0a9847908e211fc0aa803d12de005463380650a2a262c09d842d05221b5c6d889531cde0cf41df83968c670de40df847908fe209c52245e383b624a2098c15102aa04c22c7ca1b033a27e20fdc9ff033a28920dfc1fb037e23d22c2c6691d1513ce279878d07b225240d5893689e714bc1048e5e89ab267c0d5898a8863008c47683d911fa14bc72f41fb83f6284c0ce89f283f706940d589de837f23840cf88dc817f055405f413183c202b203bc50703ce060a035c38f00f9008e23c847f0046052403580771cc2163c21f813103f61c340df8778826314a4089c295032d01de011814908f211fc0898077114e321203bc06b02261d94011814b05820adc238847f086210740988077070636043bc8e7906da088c54b8a1312e625240fe840b0f3d01de0a9815509aa1de403b801489ab0da41b68a82886301ac2c74131913e281a089c06b1b0201ac0118113026207ee03b8ef6826313ec16082b700fa00b400c8e8f04460a74120411380d6008c0a4814b025e04c41ab81fb01321d94241847908e211fc218898b13e6319c4b089df019210b428b8112886311fc238841d08f210f42188a13131e282c4b1851501922f82218c8a91016067c44f899f081610b444041fb82a605541c78dc10bc504c6011814908f211fc21e806b02a605540988779037e02646e0808511520d7c0fd406b804601d43bc80230292))) (q (ReplayFast.packedGroup 6 0x298a60fc69d07da2aba60dc05b141d2f862848a9697870fa42ac80228fa715742ad87d29763102427a85c0973310ac28e85e084770c5c11d4b95922e06ac0d28c1a8cb7160432d4b8d85b6156c011417985d2127c7514027804e13dc0bc44d797b210b426b845f0b821c3c3734437886e35325c1c39d07992db60ec84f2963f07643e04af18a423862576c02b02f1241634886f9061d18d617a84b70c6a241255ec49d19652ade17089d6956711ec236841a955b12ec6e64aa988e6132a54fc4091d79041600881049537126c20d8473099d098e16582350ab6098a54bc49b1abd1526778856f0c36152213ac24704e92a4e11a830a95170b4411a855b1c860c2a543c6531da529fe11a830694fb12343ac49ab8ca626aa31fc3030c7d1586293834c826f158409b4a7b85aa056a47ec15111ba11bc47e462b85da18aa2f1c2d50bc529de16080050aa60abc0f74a7385a239a2027c04f1761008e245802294df06a40cd8cca8e6f12cc3c246f18e6e1bc2535c6f9098902b600780090159299629a84e693f3111c437475f878a1d7a3e3c9f90e9e113c3e34a618bb610ea52ec1ab033a332a47ec2e504ce23f252cc47b08da107a528c4b305ea1b02526c013001a02c2524c4ad0c61291647c870d146e239c0d28a0494830bd432d49f988b227e237dc2e70df528f65788c35034a30aa482c2d1120928d622a87be93f311343a947cd8912121c3e6436793f21dba044c4ad0e1202241b34a3189fe0cea0b5c74302d61d62516c743144b11543be4a238c1209ba50fc76f0eb20ddc3bd4a1b8a0e321a118c76f04621dda50bc50506691d7e282875e94270174507c03100f91c36132870c94173bac3b1816b0e99281e3bb816d0eb121fe245848910fd280e6b282a093ff1dc4115877693f71dbc113877093f31bc43c149f78e8605bc3bb494d8022002408545c58b8a25324f9c3771ade0c2a357c1af0d5e19224f5c47f1d3e32a2281c5030ae5279e6ba867c93bf03d40b34633894e18ca4ebc4a702c9274e02f812482bf0294078815e939f002c00480bc8253254c09449cb806201e24d1c50b09cd18ae2b485c90c5512ae25580f113451b0e361835c93870b442d98d651c15202617588089383069466040fd894e0bac05280fc937f387c4914639833e2d2217bc2f70c7126ee0bb8c28936f2e64765862a935f05dc60e49ab85c6159a4d3c2cb04b9268e0538160933f078411f499b8d76356c4a2499785a2188a2dac5310b69264e00580130211232e6358eed021122866bb86d0904f209c465855d1141209e2ac882683cb0bb40f2490f85da243a4c7c2ed058d256e4ad8d669317141c2b749878bda391a4c0c035020525f617f8d7a8d430bd435045cf883a107c2e7833892f30fd46284977802600340574639896e18e24b9c5cb0491258e6b385f701aa258a4b4c2d70cf918a624987370b65159e2528cf284eb044413a410d8952159c2e48628813712a4086862d0ac2159c04d49658a4e139a4b1c5bb1abd09d617b85dd04ea0d724b0c03712bb14040c2495b84b217da249c2d5092603840ad4499893203846a2473585ba126434887290e69256601781028e6b057439a862292af17ac2a04955807e307a4a9c00d002201e24a6c5cf09cd25261748d0e928b0bd46ee46f38b0e1bca082c009020902fe10f80bf043525060078009016124f617485d5094a18c249dc05d00f924e61a28396926f0fec49ac3271b411a8635086369267141c2b846398bba18e2498c61b1c2524be1fd84a3064e106a496c4e10ae124a62518d5e9247087c10c852f032d0d8625482e90b9a0d8248dc4a31b7d245e57c8aef033e2bb2489c5cd0c8e11fa488c40309090c2e166830a921b174c25380ff1abd1a56017810483971a540e5490585ea0c2a480c47d08de107206ec49301b923e647c8c79197a2c9a47cc8f9034a06ac63140dd81ba056a47ec1e702cd2376172825f11b923e6580819f16211636297858c8b8f0b746b3424d8802179c2e3824c91db2d5c0d48b0e91cb2c7c59781a316ad233e04988ce91c304d456a48dd83aa0b1a46ac0790dea00bc0af48d18e4e356c1ae48b391662c7a343c4a70d0d10162028484919f19bc0ae412980b204a2466c05b032d1bee25386fa83333a9c0cc819100ca1102459cb0f033e2d5a456c2f1061122a625b8648914f0ad40f846a18d421cfa451c11b068e110244fc46b08f60f3a44ec73702b922462348e7e911f015c03e480981562022446c3fb0af121f624c82dd02b61cdc2fb46958d621a522c2c5af0b0921ae2a381ea9073136c73a419580ca0652415c0bd0445093612685b88b0b161401048278ab62272405c5ed1d59092e12580148d33128c193869908352026255816690073124028819f18591fee1868c2502c91f765b782c68f8300dc05c479f80c60e523c6c165061a00d4673476585ca097c341475f80720cf23aec4ab18a20f0c0b2474787860fca38cc05b03211c4611f8c388e1b097c16346fb81fe059a37bc2d10cf91bce2c484e68d4706d409b46a18ce20c2234dc0370fb9163e173858e8d3311ec1e3468785ca03fc05581668cfb156476640f981f2108233ac1ed03e206c412045f38bd217cc273467385ce0c32334c2f91b51196e30986f681670dbc059465586da355a324c2f91a9518ce1fd8ee28bc7) (q (ReplayFast.packedGroup 6 0x186c2918d5680d7186c30b813d147204f400083c7057a01ac54a80b30b4a28da059c61719821952035c13d00d6283c00083c7057a0cfc2d08a19034a23ec2aa80b280d700041e382bd027a0b0c15886170cce01ac04981ef0d1e00c46bb81828d1f168418e46678c360b0c15c86170b161644297821880d7000419f87230cce00dc3478a05035a01ac471468f806e000419f81a5034601ac47346679232068c48a465587aa252a2c2c057006211bc7128d63139504f61e9800109de0f1c15e8aa70b0a2a6409e85a5147d04f628082bd154e0e94278801b0d3624ac01283210d8a1b243678e090cfe19e432a88ff009201cc636897b027a275232ac5010d3624ac240847708de11f464681bd0caa3c544a84655803610cc50e80551caa181455c458587a600041e382bd0b422a9a27ac2550b0913be00083c70c36185427a8a570a0213bc27a8a570002294c30d86170b2e28e452f45778c36185428381db0aed1556018806b80ae01aa27ac00114a60f4c1ea8a5f127e1c8c50481a31ca628aa277c56f14b5117e2d18a328793262c5444321804a0c8215ec61b0c2a262a06fc3d3154d02ce1ea894e8003186430a80c7057a02cc52b800111ee2a742d686c51c121aac6438aa08167000405988eb034a06b45048a2b141e21c452f859514b502ce30c86150166031e285826d04d224042eb40b3857a000419f83950c3211bc23e841b018e154c28388710aa202cc40f81a311c613bc2ce88fe8167185430b81ad12ce02cc0a0829d0caa037c52540c788fa11bc20d82bd00020cfc1ca85150036031c1e48903035a290a1e4c31d0c2a102446083c90b46239a1e4c4ed035a16b452585550d8a180c32e85af148d0c7647d81ad1475031e23e846f08360af419f8001072a006c30b80c7155623ec20481a511862864507857f154d031e23e846f08360af4000833f072a031c18e868f12050c7600d848108de185420488c10ab6156444c8a211179031e5078cbd0b2a283c55d8603079100066f882bd08de11f420d800114ae2a7427a801b1a8a25d401486cb1b62031c4d0842d16c9000623e846f083600c400d8515184a0004531831d05221fac4d6431d80361b4c6c880291a8a25fa000c001063a180c00d851505221b4c6c8847d08de106c6a2879a863b0004333861b0c2e031c4c881a31b2e16546be89a88003199c23e846f08360c740008409081a26644b58149171d0006333831d00620af446680010fd62662000c42b0036117c37386e51b22382470680011ca9117e00d86cd08bd23363f589b088bf00c400d8e1508bd1b3630a861700b226c44c881a30856265422d860f09820c5c32c431d984a145400d842d05221b4c36b8d911b621b344668409063a116c1d18dc2919b299c50485af04e62e62333c5150036016c728866705221b5c3668d9d08121034533896b0b5e2e6413888cd09b615426cec031003638545ec4667984a394402d803100361fac4d88999081238542158db30ccd365e4ca88711349351601882670296343e4a98108944307641e74a0f8c36185c2c6c2090b19207e47d887111cd1e6e55f8a691a8a26122a8c03b0aa11a3e0d28a208793006c52f8aa71572007c27886ab0da636447068029156a09b44bd42bd8792140430d861905790f2640f83c90a023a3c00d82c305721a3c10d879b0c2e16043e5481f903e14047478a0f147e0f261e483f0941f186c30c81a109ce14a450e481f903e00c41c68d9712b9207e3058d0f120623ac280833f0036186c30c847708de11f42ec841b0876102421588bf057b14f427340c38c3618542b7401b941e006c4aa83570d3a31b415e401b8186006c40f43c9890211bc4388b1f079d0f1e240846f0792012c1e342bd88de11f415e4a0f941e030c00d88f706ca29c2507c01b01860de41b188ee86b705ac3c040c3803600c46ce895d12aa030c64a8a70818736744aa803112ba030c02d835b06b2283c52b435b803636744aa803112ba0614283817f090211bc0ec83cf1b520d6c54a892507561dea6d4cc9514ad36864998dbc9b3b0d5c6cbc29b0101283e50481a31455030e1ab8a0e80370d5c0618a130035362e16182b102fe061428381ee82b305644e641e79ade079c2794933890211bc00e8b6d0799030e1bc8d6f1b16295c1ab869d1b7a25541348a9d08fa16ec1338e948037362c4758c2d0a5a23fc1ab8d6f11ee166c4798c2d0a5a23fc279850d1ade23dc16182b10036030c49981ee9b170db46b7836f11ee0d5c5094d6f8a0225926b3c5a3151135962d38a2e94cb186c30c8a649aaf185c2c54d4b8b4e166c51f42898c32185c29982890bf12e3e01d8b8e9a93050c4de4d4586b60082062c61b0c2a169c2d188f3018a23ea690c5a71485321e3018aa483cf30b451b852d1532348449281e7190d3486616852d153228dc16182b1012607bc00d859f1509343e48386011215259630d861912c933ce01b81d919cd33061078590997b24cc47f48a58afe2292190c3ab064121c630d861510e132d630d8a0b8c2e039a499c61b0c2a165447d887183b624ca40fc81f11d60d94527481f86b20dbc47747fd94161ff44388169103d32862ce8a8c992b0d8c1b68a4e990f166454a4c85942201545364c6787061de261aca3f0b3628ca616c61b0c3214342734c298b3a29e2612c4ed09d6) (ReplayFast.packedGroup 6 0xe961b68b4086430f0c0f080b0863b0f4c62d42bd8de20dda142c22f0dd507e617a830883cf16ec06a887c82b3024c44e8896827b09f475840df89b61462063c05b0b7d020e16d855b0916188a035c4f1064100860108bcb085e3112010c42d08562f4200dc03f000225bc6104001804201ac000895504aa30b4286801b08de11f41348551151e107c4b88aaf081a24cc51980c7150a13ac650852d0a5e14ac5368c8501062a42063c00112aa09a4286855108de11f420f869d0a7a30b2035c00112aa09a4000895509e614342a8846f08fa107c60f8aaf10120a6430a86170cb20a6c3fe89dc8087241c21588ee8043010c01080010a1a11bc23e8df100d5030e1bf8c8e8087010c1ee80010a1a186c30c8aaf1266030c70b8d4a818b133432c40c387ba000455789330086352c000850d07ba2abc49980430186031c2a880c4818700042868021088630b429583dd155e24cc021895504aa006c6f880c2818f000401083dd155e24cc021840d1be23482062c5a712cd030e69084eb0b4e28bc5028a4700aa020e2d78e551c421702021c021018e000461689550a1a13cc23b82b908de11f40fc804307162a54538804b003a24946f8855111fa2a7420f8975081a020c2958aa1087610ac0ac883a810728dc2cf8a988087000434e8dbd0042143423e80259be2030a010c0c7000200840218025010635bc0f3801d1529020e0008c2d14ea29c400e8529063a28ba012c0010042031c0128a75003a3592012c3dd0002020c0124043800200840638c2d11f623bc00e8d6f0a5a352c47b4025800230b42968d4a8043031c1ee8001185a0cfc0108da1003a037c29183968043186c00086190a1a008470b8c2d0a52352c0124021800230b4286802111ce03142cf88f70a4623fa010c0210b4e167c09e8001185a148c0d08a148043000461689550042010c51b40218a4600820fcc00106fe284a09eca3f03422872063c001185a168406385a50b2e28dc2918a3e818f0f7400080839266020c55740c38aa23a52041c0010a1a00fc237847d010501ae2a8841e808701b416182c5057206b4522402587a62a62010c3d3147d000600080251ade010c517802107ba0f1c2d282bd14e9010e01280011ade00841ee83c70c36185c2bb8a750b2e0a12012c0210002009453880c30b4229d2012c025008601ac061861b14162a9a061c02107ba0f1c15e406b8b360082021c02500420f741e3861b0586186415c8a9514ae012c2838577124a29942738a37074e28542968a99043607e43ce402580420f741e3861b0c3211bc23e80250086295c54c83a50a5a139c2858a9d083610241ee847708de273426684c3118d010e2d08020804b165c010c0010042031c0128043018629c2021c5011ade23bc1c68e8f008629e2012c0c70002009409e8a70804b00946b780c714ae006c0358a9d0b5a10243658db1154a185430b83170cb22734260814308c500966b780c7196a2a6401080250b3228da063c001018e0eac5278cb514bd0eae063802107560f2401285a309d2000400d846f0c2a185c23e88ef150228bc018806b062e1fac20d89c50cb226746a284c10272325c4b643c9879232d447f43c98036319a1d5c0c7004200041d58a79004a00042d18a2f141e069450643ab803e031c01080250036185430b806b196a2ad42d18abb147e0c5c4ea86590286130454f40c780421654012406b8c3218540634043806215ec00d82c30572306c4478a0d1286088c0fe8850804b00040358a4f14ea21c4517813d14e230a41d588ef143606f4025891d004a04f45388871145e006c15e83a300861b2433f8f1512861c8c0d18a0c875704f45388871145e186c30b859d14f23ad418ec1a114190a1651c8a78827b1834540406b9ade01ac54a850710e2299451b8a150342030e05988f680d7186c30b80e700d621c452d8aa70a2221c405988fb003e006c30d8619034a286429a8d8f0d2e268c1388285134a2aac003842f170902ce1c18a1280d701ac53285071c920e0c18e406b803601ac50281a518ce207a035c01b034606b463388e28043186c30a83c7079200045368d6f150a008450880690b2a2a3438f845e80430004536806b151e294c0108d6f150a185c2ca8584804335bc542851709da006c30d84810c320b1423b846f0b6a15442738a9112e214b42d780210a8a2a32035c00114da35bc542861b0c32142c273852d0aa9000600083c709de01ac0598a8501862a3c27a8a89027a0eac49080370306117c30b8cf3128e0f642c2cd7715190eae00083c709de01ac0598a8501862a3c27a813d15120eac1338ca287570eac547846f0c2a11f44b88423081e226c2ad88c889eb006c02585070aee28cc0d681a311e628440188e510aa2362c54884f512e104f6000806b01662a14544813d0aab1654546413d80d6000454480b3150a04f449081d908bd04f60358001151206f427780b3150a13b419f801b0c360b0c1588617012600941d5832103de1b242c6867f1422069447985551e2a251a061c61b0c2e04f4519857715121654546858d14220694061413d835a030e6f888f2816700041e385010186140403584ef00020f1c19f801b0c36186454480b3151a139c292852915222844642813d12421f044b081d914660684479858507b2251a09ec4f106421b147048e548167))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c0178ba70dda1b14704829107b22f445c082070d990f5e75087eb025e052c5e88bd908162e9a035c515033e309c01886251be21fac0038c5f17a210241488bd90da604d46c88ba700d6099c5b381d9172507ce1c18c4f03e630c40cf8c270c4a168400341f39aaa14d462d81f307ae2e02481c2ef149123fe16d82351406188a47ecd771c2d23ce48284928c8312fc2f6864706061902475c00118410e9e1b283a68f9f00043e7489b8936226a3cdc4a50f35096624d8d3a804f096401343018c960c02351c5650d45239e1c18eb291bf00044f048dd800227b2466c00111bd232600089f4918f00044f248c585aa256a3b2c00111b91c3600087648cf7000433d45b980021c32128c2510b71193617782490ada02ac404826d0ce9159e323856685fb03d4404422185fa193411048c387fe1072460c615131d22fe12389a6917b17341244643897a190a458cb13033e2d02457c64b0441117e238845e914b18bc150489d833e238a44dc4bb099513c625684f091330b6c5e1487196e22b140ce8b6890a304fc0a18139159520ee17a899b1cc9207e24e8dac8fa72e5448b8c2f033a308a3e0c42b188d1ece24d8ec08e0b0fb426546898d121c123cec6511b891e6e2e58d5e8f1f12fc4c3475f87da13423aec7d30f1e15643ca472187be1dea0dcc3a7166102be0078009015d04de0dc81368e2b089c70546cf8c961b3a378c4bb0ca2133a327c4bd0c9e0bf432046eb8d221ca44b14503895a32a423f86c90a051b9e34887290b8e35a431046cf89423aba366c2830e311b2e25e85908d930bb4487862b1b2617be2b184e6860317bc18046ab836235ec15481ea8d2f018c1a7468f8a8e14b427345b18b6210542eb408d8976023233fc2e3062119f63908caa8cd314bc104813d0325177e01c875f067a1424318452b86a213841d0451d897e17b431e44f78a1a154434e8dbd08f625542e98e9486d701742ef428980660cda100c001137103160008427085610b44fe8289131900a6014800108ee11bc23e84f7018a27d410088f706d629c404081df0296268421e8609053625d42168a9d083e096420688ae86d7031427b8029040223dc1b58cb50a560c5c0ef851d0cd114ae06284f7000227d451b8e490a550dae23b847d1c6e14c464781df087d080600089f50c2a185c1b58a37062e196430184c1139a2a840a184fd14e20804335c19d1429080623b847d040119a616182b90446090227ec04906ca1eca1b5c001034e27d2062c36b033e00a406286030ef211dc23e836306da0de427e8669040223ba334c05b010205245d6851d192913f65068a0909fa238a1b5c77900020d8c1b6837913da27a427e88de838300040d281ab13c1031601484f703820dac0628a37000227940cf8a0486d7070427b8669141e28dc51986190c36385c2d08a3b0a0a28ac1b587788cd3070427b8669186a28da334c029018b11dc23786150c2e0312100ce970401031618b80c48a5706a40cd8a148a3b11dc23e8e51040310fc21841c189ee0704100851d150a169454a451d8402169c6b34201844a080430d86150a0a15c2100c00105860ac40f482010a55070627b81c114ae2a1427dc3690ef1070600085a7038113de30680288847066c0d388e2881f000450289e5033a239a029c583114900a60008a01081e2a042118aa50cd226140298a6909f20d6401486c51c1219fc51384f715e1014e2078a8108462a9427f86051582147433489850002280430d8619085613ec02986d709ce38e42948a27033a0154485803313de26d41398e8889f7108c55284ff0cd2103c540846f08fa0d9448580331bd20cea27bc60508562b02029caf10686289c029857d1369108e2078a8108ee185c23e836308462aec27b8ac1087610ac2bf88c489ef0004500819f0356289c728890a884700045008423144e13dc72881ab121513de30c861b081e2a042118a271c2e14bc1b1853908ee11f4560843b0856183c2e28509117e29a420586691309108e000819f1401103e0008a01081e2a940cf868e881f19a44c286971582000450082b108de185415f847d0a4e182c55f826f04b219f45348423081e22c44b284fb156216bc27b8bb10e2a19ac2ad8aec8cfb186c30c867c8d2f1de434b8aa50a62390430d861900ba139c48584ff06de29a234bc5310d2e3a444854697800206ac500468f9c92289a33fce4915021de430d861906c60d645528a690a5219f627f84e68cd30004500861b0c3211dc237847d16fa242c0d5819d154a289c2be8529136a139c30584ff157e29a420d860508120dbc560843f085e22fa32ac655109107260bb81c88033247c00c4667801a38ea32dca3d0cb62be40d08c2e8cb706b40d18aee8cab20340b688408b830b2c732430985960c222dfc4bd0c7916d625986488b1b0be432d458585f608e46bd415b81aa056a06ec2d901b915de459819d0356334a2aac55d0cd114ae161852a8a8b069c0cd81a9162d14ae00081ea8a33000416182b1047207aa1e4c2390791145e32381e48a1732a4177875c89eb00045d940f98ba603e21d8c09307c20ec2116c22d11f113c6177816689df19f42ac872f0db60eba274c2d71ada16ca261c2370541117e23c84ce888708e46c243d3897610f21e4c2fb1c210f1e25084ce87570d941bc836f19f10e9e1ac83631669) (q (ReplayFast.packedGroup 6 0x22fa2a3c3e714d5140e323851d195214b417786470a3a026c2a385028c87046c38480a78142029c00a463d8ab623fa07fc4ad07f6175407f841e8bbf0bbc25685df09e200f4099833d0a0a240a312c39d09cd188e25d8e4681d703ac00a8333083917de2ea82488aef00a424245678ca20792288c34d069e136c004833889ef0ce412c44f580ce0d420b8c00902e101ee019805d00f513ae1f083da852308bc16883e10521135e2bf86a08523160c3804159864e0a442dd86991566154c0ac8dfa886716ec31185530d31104625084cc87b3127438243d78ab229ca1eac49d1b4d0e2e2bd880a86d70ed40678dc8863b0b740114291894621f42fb80d50e62233c6b8427d877e285a13bc2cd14fd0226177808884cb0b34528423b802a040c084809f13ad084e01d895c84230bac0b2420b8362088a0f9c64b0b7d077e36e871c83b716bc5b541d7807e37ba0eacbab176e067c5dc41cf8c1631fa0ddc4a11c6506a658481a9199a06745a741a98356067c58c41738ab605ca0c9c2ef0acd05ce1f3848b1c1d051656481c516b5045e2bb88b318e20694658410f8ab6383a071c3030c85031e6c78a60817312a4318407f9be63a9c31e405b8ca205ca027c37d0ed1009605c8c53004a30fc1b6804e80b32934465404f809e001c02d805915f9016e0718c310172314c4ec89db035a06ac61b80c7184d016602c80b918a6009402d8c27035207cc61b405b809e001c0718c3100b601fc62d89d913b6141c0188a1b030a13d40a281d50a6a31143b2813d07b21c641098b8081c702e462981a5033e068c57e8c270c4a30da03fc0b918a601fc61b80e3186206940cf8afd0c4a309a071c07f186e02e462989d913b6031c6aa810f184d01fe05c8c5313b2276c0d681a303522bf46188c2700620514108404f8172314c0128c3f009e30dc0d681a303522bf46188c2700fe2d9c08b85990e462e0203fcdf118be016c02c80b918a627644ed80e30422316c0c98c45070601fa0c9c0b918a614440128c3f0dea04bc0a4840917b22f42027c059004a02e4629804f186206940f98afc809f02e4629804f184e06ac3668afc809f02e4629804f0e3e0f5a027c9d913b6003c004806100d22e046228b7b0326073c027419396f605fc0c1825f09b613740ff8193037604f202cc05915fa276c4ec80b918a606b461b81a5186206ac61380c7000e16546308c5b06d608246f98009047609dc13e8b7b0d05031e28381db0e060604005800904ca097c75281ff09c206ec09e819080d709a40ba405980d630c405c8c53018e2e9c02c8c450a2a009461f86ed0d8a382414881df17a1016602c806b83ae309c05c8c53034630dc0128c3f142601ac62241d78172067c62940b98c1a3182012c0b918a6009457e891507a902e60128afd04160e2462785a7186e075c6188d550171075e0eb819f184d075e105802515fa0e2462785a10b4e001c00e8c36804b00941c58c5303ae31b461341d78716314c0eb86d91889075e1c58c53034e067461b8c31086614a45c081d706390e2e1c5892700490e2e0d58c2686d706b438f8c36841700944938c270356067c57e80c7186102e62cd8c5a809f19a410540258172314c4ec804f15fa0094622836b184e23ac0d28c3086d702e4629804f021f06ac57e40258172314c28a8ba7009e2bf41bc8025186e27640d58c27007e37bc62f840d17be06945e88c3100ca19ea027c04f184e02e46298025186e067c6188d5518b6166c2ca8c4f0132001a059c03306fe24ea02cce491861013e05c8c53009e0d8c1b98c450166313a027c04f188a02cc1bf8058809f009461b8625000e02e4629804f00ff16846274059804a30dc31280330a1a061434d869d1b7a128c1e685d314b1013e05c8c530a2a14340128c370d362d9c0198ba70712223c03e8b8100b2013c5e84025871602e4629802507121b4a012c38b09ee309c286869d1b7a009427b8c270d3a101c1b58c450172314c1b1810f17020e2c02b850d007e104462f84eb13de061403f8bd104aa04bc26b436b86d60e2e1c58afc8a5f0dec71b410f821e309c27bc0b90352314a087c50d007e27641c58afd09ee016c00d810f09e913de05c8c53034630c21b5c0b918a60dac2968906871702e40d68c52821f3114297820a8173043c61b80b9188a04c457e854b123102e605c87071701043e05c8b8109fe043c57e813107163a3c38643d5970204c462284ff071613da087c0b9021e2e0427f83d5070e3a3c36c870d98b60f6462243d59702313c1ea8712821f02e45c0810f17a2019c6228707863a13fc1c384f79d1e082e1ec8c5a821f2e9c0a080b900da043c0a6820b184e13dc0ce8c3089ef2e04294806903ae311418ec3d5189d082e004820b088200843a9420b963e1c0c293837d0e0e075c34e84f71b9d02e6105800900ae018457e8c311216309c0d080b884170c74613803f0f9e02e661b80b912ba2764105870c8f9f0c74613891715fa27643e78919834230c248bc03f0716223a18ec90b186210cc61b831d189e0e1c0d38afd0066223a18ec90b186210cc61b831d034e3a3457e431d86fa0c72391c72318b50c76391831d18891c4e3898c449217242c48ac057170d242e0ce8afc920f167462d46d38b4e313a366cd5507af165462d41f386ae30fc0f98c4500d630c46aa8c5b0a2a) (ReplayFast.packedGroup 6 0x17c239dc7cd135621fa2f8c7710b1a1e1229bc5f10a6d1c6e0d681a119a5069e0d681a7196107be40480ab03dd1bae5378cbb033e338a068c1b510d5017e02f80d08da711a472746a58e760eb232cc033005e1072090c12118b1171649786a30b891886189843a8b47136c38d459d89be138c2a0449399ca0f8c695859d1a610f8e2cc85a31a590db60a986a485432b1c0d18ac284bb0bec16f83b3079209746bc8d771262385a12ec2fb0362248c1d9801110f909265928b1503462d22123c46b07a235fc21d41ef83d215440f7850703d106564218529032a39f210bc24701b609720bec37906da2cca08fc3fb042d02d61f4858c81231ddc04883e300d602d42b486a1023d048662e86a31156165462a40b58492024604883e30982196445e80b5023f0a6c516409189260f8c048824d1016191c379806b096205f453e83e7098a1be437f87290ce2047c2a989970f05047e0d88d59044a0a82077c121023e03ba2b4c4c107ce25e2249c3e30536124c1f1874308b21de43508a2c894b0fec2e9878f01fe3aec74a449387c60a6c51683e3098202d41f387710ef61e0c2c186d2849301ac080c4c107e60f9c62840ff87f610ec0338e46816b093405a893d049212943cd856901fe04042f8834507e611043f5839687df0bd4178886c87c7024403583e314fa1d9c3d1876311e61efc18786f90d2229ec06a89370f7a1e8c06a87bf09620b543cd8bc30f85079e49781e7126d0f8e048806b098229f43b387bb0f461d8c1f184b1098a1be434884930f7e29ec06a872905aa09243e188c50c421bac2dd84a308420fbc6de80508ecf0f9c048806b0ee61d6453e84b1098a1be437f86910ce2178c23f87430d330a543ba424987f6129417685cb0f3637dc1248ca68cff1234243881a823710fc21d811b1cf118c6083809d1751161e2c387da8b9334bc2ca8d348b0f1db43d686290fc515ae16882cf0ed5114e0a9891084a700cc01e814c841f0aa40f4416785da172434c40ff85da14f430385690c6103be33f80a30029027604e87670ea2036c3d3409185d603fc0778091094e03f407a8167013e06443c740f185d600541d680f102cd0246077829501de0a6c07780ff0bda12fc30b82eb02a2114c451856b11fe04641d68d5102be386c0c8809101820c0c6f2858704a6083c2b78d7281df03fc0778a2c84a7136c26f84dd04a637f2077c78f0bda12fc1fd843b00ce129c48680fd05d6241c077823a920f0bac186456b8bda12fc1e8843f080615aa47fc11b023224523d2c121023e005207fc7851aa223fc3bb890701fe12cc03586ed09121e9416584d6922b0eb4384490f84a6138c0cb490b8f9a1bb2483c7771aa21f3403586ec91ff23fc3c244538ef2114c3be49038efa16cc3b948ff9aa201ac3bb878309660b445e1877a91d71efc3e185b30f45233e22083d100c615ae1d6821087a311ac1e845658ad61594273467f8cfe0052460c48b090e1f62391cddb0e450c2617a8308917f0e7c6d148b792ba25541ca48b584d6183a459cdc9005e0e52455c53d0a7e139a44fc401087d223e29584848cff386c63b44ef9c922d646bd447f859622b20c8c11b03210eb604f847e849f093c4604245916e22d42d988aa83f71154441406b898201ac313829d06b503a61fd84a303f501ae6a880e90ef601ac4fb8cd507d20a643b9860904720bec33f87430f06115416b877d07f6129c221841b01260c6c27740e9853a057c17581630eee1df41228783095a31ac38480e9013e00541d685b5114617c436443ad88a61de2122c29b0ee635443bd83e905d6058c3be87cd00d606c40a885590b7a16cc396872f0d6a1b6c447861706060b1c122839b075a102c4d3488f8e4e356c3eec9450f0916d600a8603114508f602e84408323046400a406b8fba01ac2c78a2c80d71f743b887731aa21dec11e82eb04421e142da8653135612b46358709052618b465486dd0c1601ac46a8191022d16d62da87828fbb0a7411ec9f705360bac4fb8163047a1f743bb877d0ee21dcc3c1822f13851f760af87dc847b27dc0af82eb02c6354439b87770efa1dec3c287710ee60b2c11783e9047a3a0c2a987831952240c635870908a617ec074809f0ef2228c00a47dd98d61c24074809f002a046c281c5ed0a0611022dac2d713ce16d2048c09f012211b410846dd80220024084463f805e343a066c4ad019918ae29e86dc8bd70fb4193839082f705ec31f447f814a0052066c62b06060bbc0a886151226191c2f5847f1952170c2e480df0de61f746ea80cd04a6293427845eb85de191c23f810d0136170c2f5462b8c8e18ac364890f0bd71bcc2f5863e8bcb179437945ef89121bb22b4c5690bdd21f66bc82528f9f127426383ed0aed110e11c81b105be110c0f485070aa2255421040af815e387a3b2c553113d1266123849882bf0bac0af47539aea16ca391c955079d1c7e30c8dd08e3b12741f68de08e3304ec5e9417385b605ca389c2d7178510ce21986208cf70bd433d46af8ab61aba131c5bd04c51c3617a8a8a8e0f195c66a41e583ca10e41244705859a3292381c22f05e61b0218ec2dd063a29442cc8a408ddb0f9c2bf8a408dbb0d241ca40238ab60b6c1f380228da70b4411787008d9b0cac77446a18ba624ba34cc5690c611a0e2178cfe8cf7266c13b46699ad6))) (q (ReplayFast.packedGroup 6 0x8bc379426584ca0a6414d89f6821f0b6c0874265853604820fdc5dd0c6905ee0cb821c82b70ddc3de41218e8602be2278229015d03ce2d287fe815f02bc0798569095e16943fb87ff11321fc2081c39d115503ce05782e901e6163c08180230509040e07980af0b1e07ea079c0af05d203cc258817b015e056a079c26501e60dc42528023024103ce13280af01e60a6408188150e1a2032081c4b304ca02bc079829902061cc4041884107ce0c72081c66f0dc6171c1fa810284cb02bc0798821109609941b884a505b10996057829910e603cc376417b82f6113c423417b971a1bac1ee8455089e220440e815910ed056e2278886815f0a64057815b122616943fb87f50fe2200424483e9046a09920adc299015e16943fb87f50fca025c3f840af86c20f3c05787f50fe21c1440040af879e0d84057858f146a056c42684871089056e38283e2815f16c4258828f079e0d84057810302f60f9c2628459091a205a081c67f061d02be37f8671015e20fc4208103101902be37f86710df21a441d58815015e12340ad43ab87de2a4a1d3c66113a50ba617487f0874b067461541b983720eac1d383a4874730242168d1481d303a430741ef836207ba0d3c3a3034e23b21d1ccef0a6e2cba14bc8e50e36270467740e989be136c2fc40dd889e111c3fc40af90de037440a40598efe03a405783a3052e0162057c0e90ee21dec1e780530f0602bc3b743f581aa174a1b8c3f31002110c22a86a111090ba601187fe85b3008c18784f111050a163f8812188aa2112079c48b091a2082074c77f0ee21ddc074829b07e503a6079828501d20b64460822902410b6611782f305d2173445e8361017212c42a98371110a21341f386a4850b0fd414284b105b20f9c2c6870305a2222a16cc48d1182163c16c4285894a28b2090c62f02420a1442543f585d217341b080b90aa60dc42ea816d07e917564428455100103ce4fb80f3140d129625f85ed09490b662ea882082b70b640ad85d28de708d4412415d82ba225c04987648dd70fac5c646e7888e1fb2361c2d10e01121e24386ec8d831234482416d859e05b4360437185e608bc1b841b3836631da360c48d0c4908fe11f87991871189625886248d4b0b3424386c08c4b0f9c38145d5891618bc14245d38ba624a2075c4a301d50a8615081a1035a2dca09bce31026d0f2e1e58dcf066218921b4c369161632b40d28c6e825b0034004812c86d30da40cf81ab16350da6667819d16a505f61b4817d0dd50da61b4837306ea2cd22e1cb9b02762b321b1cb4906c62cfa2c4c03d06710496033812489cb139441c85d68aab136c1a644198d4a0d421e7c4a90aa905ee2ea892e826f106476583ce80e70d5c039409b8606191c086817b01360aac2c486f3026e139a2c4c6470b86379a0bdc4e10b1205ea077c2cd01dd00de17784ad1d8a00da35fc2f50d8506be2c0822f19e903be0d786bf01dd0b7616e86e6836f0ab40db87fa8dc31b841a6470b846a1d12375cd0306de2d22370c6970d49093e0d882ff049d06e61d581b88d4b14b4724821c8cfb140413746598c963b9a321c5ed03e50eb61d6868c8c83024c119c55b010638bc1194631949a250409242a785be361a12dc2a704b50dde3c583770ec517c61b681088b8b113c114411182221dd22d8c44f0efd1696227856987e61dfa119c23303911556329894887e701643bd42a5846626ba04bc55d046a0b344f982a5012d016602c874280d708cc0bb8c7a80b30164035822113ed01ae1f3805900a601ac260864107e6155202cc053091215a43c289f702d61dbc1f4855d046601643c182db0e1501664d5829900b115a61f4878500a6122425984c50dfe19c437c87290ede0d9c2b4877705ea2a4a2b4c9ab144915562ba875d18950af615e8782839705dc5da406b80d608840e540af8b0602ba0e5c77b03961dc2229c4530029072e3c284b300a61dbc1f48554812f0ddc04b81ca89e31b8406e44439002116443d43f58b1e208a1f1c45511090f7e2bf885883df0bac0f7430b8b4a0f8a184c2eb0d49085e16a8216804712c401141198232190a12ec16f061108a6029877e80f70dfc03d422780ae1bd20ccc5090b61061e24d867c80d7014c03541738c8e1472090c2f3044e0c2a081c2cf115903be1668714815f08a40b9409187be1ef2035c4c107e608fc4fb879907ce30ca01bc187007600dc278405980b21c2202fc603087d014e048805319aa024414e80910532024414980ef01220fec02982fb03620b7c02f8d510c12110c74a892f0152040c014836c80bf03bc048822100a60bec11c81b105be01ac26083f307ce27244e386030c120b1c12e844300be198446780ae81df024414c809100d6194c460830f0df21ca4481878280a7024414e812101de024403582210be21644029810107ea1712090c0ef012208841498591033201ac2b4810107ea3544318824d0aca04822f8c293033114de0d58c82832b1bac02840b5891202d2077c09100d608842f883fb00a614dc42181990bea065473e843b0ece03040778469064e19641ca453780d6024411085f100a616441fa85c50e750fd61a2853d0a6d014e2c884c101020f9c1fa8c4d15ee014c1b2837906de310462486d918751d9e048822100d61cea2f8c06b0122088432988c10be11cee39d85f187ce) (q (ReplayFast.packedGroup 6 0x18a425980f304521dfc314848d05461d443a281e70dd61d3a079c48d084e113c3e3810d0ea1025e3aa844f08aa1164114877f0fb21f2404b87948047036c0418101015e1d04227822900461d6a06ec0db010602d40798247096603f205ac0db010602d40b38175015e026c2c38757089e11643bf81e70f95020e06d80dd02b208fc22680910f061de4078808282b3036c3c182bd047d03c6251848d047e12bc078410d894603c6193815d02b1037606d8167053a040424580af0dda1d8a06dc18f0ca60b8c07889ab021a037411489b7052602bc083819307e612a431685bb0396178c06d84550d261ad410b81771125072e05781070e8a02740e5419381ba1dfa086c18f0ca626ac07880af045e064c08682290302095422a89bb105109564dd87e6845f113c3734193848e0f3c3f740b5848e02d2078c0f1031f1ddc16682cb0966135a0b3c0af01361db2080c0af104103c6171805905f6024411c8310815f02bc08080f081f3026c43340af815e03c40c98167084e03e40c7809b01e2091c0b383e7015e0c1409784c10a16110c21c892e82cf059c3bf418f81e2063c0578193933609720c7c0f101360f8a057c0f1089e08a405780230edd02be057818f144a03c20c7c9ab0f0502be05780f10c3a113c11482d2815f21cc07882471aa202bc01b8243054a21020bac09b1115059e22780f081fb1c4c3fb40f18e860a7406680f1047e1ddc142869881e303c412a823f095e026c3f184470fb608bc0c940f184aa016404882eb095a0a740b3864d05b20b6c2e580f506d603f46fb8421013e15e42b1817503c22c141ff83fd09ce22ac078818f1c0d0b6e048864d12160b3216cc29d0eed0b3604d878485470b642f1423f845202420f2c09b09820792090c9f9045103e604d82a304521e5a05ac09b0ead020e156822880b3026c3c28771016a1dec041877302420164223877d089a03e419387788107026c39b87710f0a192439f86710e721ca417c823f045202443b7874301062a4c22a87830eee26ac3be423f81361cdc3b887850c921ce439480b50ef6111c3be823f0f06122c16b858d07ba0fac2198778847f026c3b88785088e1df405a877b047e113c3a1423f92e60242117c2fd0121064e04d87d50e261eb204dc26501361dca080c0af0ee5033614d87728137040409780cd075613043fe810101361b042f1409b8326026c245830f0dfe19c4261409b8202091c117809b019a2082117c193019a08bc410848b059908be08080cd0756064c12386470a2e08bc38841938756033440a4101819a0eac2608627020218740c9822905d1064e08083e90e8612bc24583e7098a1bfc338847f0d3104063c183ab0c8e040428b809b047d03361f483ab05b602444fb80cd091618f43b740cd875603340c982db090e02440a886170ffe113c22c877f10f212fc2f6891b126e03fc45f4487812227dc1e780f30efe0af625782bc85b703341d5805305d635443bf84af05b60af406681930f050b6e0b189f6857b1c4c3bd40cd87560af4029809113ee0f3c1f480cd05b6122c17484550c7a211216dc84b11820b6a066c3ab0c8e033428b823e87d30eac3bb43df846a1e421e7c3f300a602421dec3e70f1212c45c687aa875f02443f843ab872608842d84393853a1d0a174c09105d106f6090874882ef0b8c12a81bd02ee26dc5d24377921e0b1a1b8c42f15b22f740d28bd486d7129c4ef436782ee1dba183ce31194605820d1cbd717aa068c5ee42dd8726217a08dc5ed02361472115c2cb0456382a166c2cb0c4a203a13bc8510b85096e2488e5c849f0b2c1b8415382a6093a057c12f015d06ce05181b2848f04bc2d2421b877a0daa0e4c8b30211071e234824682bb0f7426286f90d221ca40ae82dc812f1e0c0f38096817335dc10d4091853a1ddc3b7809101720d9c3998671059a08c41b88698823b363c47c4091839202e41d5809118d61c2406a8093023a140c3c282f5059a08c40bb83070d7a3634359825b038d0476384809318d6035475f877d059a04743ba82f1046a15741f4827706ee1af436a8409075d0eae132877286ef19a41b842f385e6215a05cc0b90ef50dc6178830683930af404880f50172099475f86c70ef61dcc3c183670126157c39786b10462072215ec77f055b111c3be42a380461f8a05cc0b90edd07e61e0841c81731ddc166823503f21dc417980b90f06122c2ad8e4a83f302e43c1848b046a02441f38ee1021e1e142bd830303f2058c77282ad048602fa0fcc77d088e202c3bf40b98122099401b877307ce02e40bb80508173024438482ef09823b5c3a38609017105b63a9894482b7160c1ef4097857a1dea048ca0702da025c04884b1102a123426286f90d22056a04bc16d140e025c503848d09621c841518a1e82db1ddc0fc8a070eb212341d5802302da1e0c04d877083f31ddc5038377091a09941f383710962131437f86710f0a07e41d54377940e208c382880c831b087c0c68b6e812f0f3c1328377012d0eae1d5830e87eb21742268862879f1234244881887571bfc3388265107a11fc14a883e812f20f442f809710210dde18786ff0ce211fc14a881286e320f43828866819f042c0a980ce85a71e2c01187c283f30b4c0fc4361980e10b4689431d85961afa16dc23511490b663488546850b0d746a9847e845f) (ReplayFast.packedGroup 6 0x5a43ac422786722f8419b422387be1efa103c7af0f7e1f0c3b184990f4507e61818e9c83cf01e4040805d071d07961bb822283c72dfc63c41cb91be231c0d088cc837b33ac2cb8cec835f13dc12c803d152d064e5ad859516bd05660ac85c90b2e166c69e41919d72133a0c7c18f198e0674648418f83560694632417b80a2297431c8b1482ef05dc1ba837306be2d020bbc36306f20d946884175815e255c0f9416f82de056c0b9cafb02762f3a0b7c15b02db050c09c8ae682d711ac0f1416782ce34642178bfc82cf10ac2168c0c82c70aa4453415f90a209dc0a0813515ad057626d835482b3351c69f85a11a6d05563048caa826f11b46b04109869a353429681f280c3128401c806082030fec201810881bb05e476c8108812b0fb406e406199661dfa02bc4db125900663ae84d5006d005e04a80050aa60a7416082af002e29dc0f582270032018414c8158802f025414c8d810012018402b817f002d025614c8239040e0a740aa8d5d000a154c23c8471062e2a1c267800509060544238835b0202236409b809482b3005c0ac80090031056600b895d063e0ea2090c30b0926167c2d38d38823331a40d08b06821f0e341f84027881a009c34f80f8821b12f426984cc8047008c27e41018046209a07ec023100903e6011845c81eb008c23040f38046116a078c02308c503be02b879e81d71c6457f40df89760f5206ec49f0ca2132a06dc6190c36139a057c51b0a7e1c74057877b0f060a4406d8776815f02bc3b840db8c0a193a057c64b015e02d61818c10815f179476e40a1894219ca04dc6051901024e4a6814c8123018c73d4053815e00e43bf80a1094238cc1ee86cf0126020c029809b012202d204dc0a1094200e43bf8e3307ba1b3c041809300a602bc25d83f1013602d614a8ee101b502be05086cf012619ec3f140a18046024c3ef80390efe02843e880910fae124404187930f5208d42ad89970e6619c412782950f69028601180930fbe020c3c980390efe008c24a82351dbe0a441f0810f0fc20e2c3d04093804600e43bf8083095a024c37887e10cf61e4a048c0f5111a0fec0b18ee501220aac05081491daa03ac2ff823c8137020c01c877f02a222340b18ee50c660cbc15883b70331024e0b985030c8e04644f54091895605346d580a1032102261e08b90810700e43bf8d5102be00dc2508e3304fe003c00884bb099e16d41f8406b9c6600da01cc29b00721dca029c7ab0f5a3b843c44039853a00dc367829500720f1c268847300a6354476b808300d602ba041c4a101ea07e47724053806e128414a8053010606dc0488037052a00e404180890eee1b3c035c09300d5020e01c80370942366414a86cf05d609fc6d2830d00ea035404180ef013502460b18ee50552250412189be8113014c3848ca913d602244a080df048605ea041c4a10106177c3154039806e128401c809101ea3b943048e95084211cc1e084cc812300dc01c8d510ca20a54367806b012200dc36782950ca200e46a880af80d61ebc46888ea80d7037443a4039852a00dc25080530c1202bc0db824300d603d40b18ee508420aa44a0803919ce248a035c037094202bc1838651052a1b3c03580b501230bd404840b5806e1b3c14a8651016901ae121806b01bb036c445406b8aea01ac45d40af806e0a5436780ef01b90246048835d046e02ba077c77701270fbc2bf809281bb00dc25082eb061a03546d28651052a1b3c04d40db8f721f6c3cb82f104c502d63e287c301b635d405a40db86ba1eba05ac9690489024e25b8092815f1edc27487b081371ee43f1825b0fb501ae44a88b90ab201aa04bc5e904a1024e31b80918e7e19c42e040838ca21b22029c0371db61dcc16c8053010602443678da513f6024c42c831d052a213a049c0f50e4a024c3678da505ae1e143b784b70d5d024601188551b4a3b9442480930ab603ba041c2d900a600dc367808310b205b4429408385b2014c01b86cf04561aec35e8d5b0e5216cc454888480a7020c42b82d901060bcc04884b70b02014c31b409181060244367888a8123008c44440838ee20b6401b809105de32741828082812300dc367878481071944654899f078e1b2c0d740538e7e19c411540378f02008e0298023006e05bc3a14053804600dc18284c10c4e0244029877f1b4a0ab202cc39b07b500de01b80590046055c0b54059853a00dc0118157140d00de02c803702d6008a01bc059006e020c04b82471aa236243b78265012608cc3b940978136025c6a88d890c820eba04dc2990fe5025e3bd8559079e1dfc2458969088e1cbc3be86db07622ada041c05913ee008a02cc29d00b21d8a01bc2cd0eb21e0c04180970efe0f3c0298265006e1dcc3298ed706ce0f9c0284097853a099414987730e8609d43ba4083804627dc02cc0911b4a0482011c26500b2026c30e8023037a17141de4059815e026c04b802300b2024411f805305be08e425780830e6a0fd437c80f105b902be05a80af0105026e0118865012e26ac05a80af013502d601180f8815f123401186ed0f45026e04b8023015e20d44d58023015e025c04d87e9048e116422785cb105e24bc419409b815e008c416809b106e025c04881e50bde20c204bc02310c2008c22a8447047e06f2041c023015e2042011c02301b6020c05a80dd012e)))) (q (q (ReplayFast.packedGroup 6 0x37e1378233164102de1548e7281371c2c3a6409986c210bc2158bfa810b2d5c5148b3c80ab2ce45148b5080a328a4579404f8c1a05da024cb5701762d1a01cc0390efd008e5a3842b16c5000e0248561009201440018023009e149c1a8800914622c8427c802b1c922c441898add1652181459680550c162caa02ac40904e6147c2d781db0e2e364438784d90aae0c92027c52706a200245188e49056a067465c402380923924189802300a20fec027860507a201545bc80738c16106a02ac62307f6000c0f6887100aa18343058bf3027603f414e85790caa0e9202ac003038a067465f40238c1a008a028c0b700930124137804f8c1a2cba024c60d19c101160228b2504de336a022c269051a2c8a011cb2f051a33a200fc63b01cd000e02a8b010006088463c82b518e6008c36c8c748007007c5eb80551602008c63a813b009201540118c75003e2f5c00182d71cad000e02a8b0100062eac0118c75003e2f5c09d80f50dca1a2c0228e6c800739dc02a8b01009e31e4110802318ea007c5eb813b1cae03d437286ef0d1619e4001404584e20472001c055160231e41108045027601cc47c800300d2363c73082711cae0452027c02318ea0154580801f17ae04ec46389e3010a0a3415a811b00a231cc27f804f007a0ed463f854b0676318c2038417086e320472b85af0a3e09cc07c81df0bc102160118c7500aa2c0400f8bd7027601261be8c7301e2073a011c0551602007c5eb8045027609bc216802301ea32043728e09057a1454132401f80aa2c0400f8c750092037c63982b5013231e42be8c630a42026c15e86d7010a04a204dc01f18ea026463c842b0135007e02a8b010502037c639809918f2096c02a8b01003e0ad403980470afa318a12dc0551602037c63982b5013231e41c080670cee36c407a84271dd1037e04c8c7900aa2c0406f826f062631d206fc09918f20df463a809b00aa2c04140802281330154580853911f2176c0428c811d2e008c63a408580aa0a045804055810a01540288099006e1dfc06f81d587c21dea094cdb101e9021602a8427010a014404c812918ea0e140ea412392a62eba02ac2db175602641c18c7504b6048c04c838318ea00cc16d80551755048e213842d02450b6e01982db0e85096e019874304b62eac16dc13f1839096e04c838318ea096c0198055871a31e428a838918e600bc7508c6300aa0af436b8db101e6101c20482da8247048c5eb41298066109c216812904b710ac216825b190104a60948bd685b731fc135863e8133026463a80bb18f2183464141318976246a04cce91026201444738c7d0a4e31e45148c730132165463d413189f6078c639813118f1075604881d485af3a6c47c428182863072132c60518f103c620485ad1b0603c212dc28717ad046e11082b518f2046c639419b8566066a0f3c025028604e4574407d80fa09920cdc07116a1052e0f3817c80670a7401940e187a232ca066c603099d01d6172867480c310bc5e6403380c21d640cd877b006e03343bf80330efa0fe40704033819a1dfc0cd877b006601d401b814b0936096c20f841d175a0a0212dc3f701c103363bb82cf0199038624b814f0eee0b3c1cd84b510761e1428d83d70f0503363bb807f10761e12019c03701c200cc3be82a30efe1e7414a829b019a1e0c3ba825b0ee503860308758819b038406642cb89760b2a019c0370296126c019841d084211cc30484ce806700dc24d819b029600cc113877f052a0a6c76087850ee61dd43bb823706390b4e2de8782859b126c2e742cb887a11ac75b8cb2833700dc24e80610eee1d64167814990763b043c2407d885a10ac60a4061806e05240a58725005a00e403e80610efe037c49d8eb680fb00dc0a58725005a020c0a48039128201843bf807d1d6e0e0c0dd4195832a078c27d8cc319b2066c64440f586ae03d2160c357064503ce1ab80f281e30d5c07842bd86ae0d0a15ac36f0ef10ace29d877880df01bc3bc42ad87ca1de2152c4510ef10a8e224877884df0d943bc426986be1de2119c3590ef108861bc877883c70dcc3bc41d59716078a00cc553003105ce0b68172836f06c40db410980fe04220e3c0090d9905e62508725005e1bf208dc4ff0b1101fe01b86590c86192c03f85ed1d8e32cc395819107a2019c6dc860f0f3a139203fc07f006d02be72383fb0c4101fe25f85ed0c960c0403f88b5015e05e426582330236071a0bcc5ed0c9601fc45a80af157a0fc203fc64b157a17b4110864b0cb222bc15982a904820ad4321817900fe075430785d104d21b446ac879883ab02bc29185410ba219f203fc8af05520acc32c83010c9612fc151826f0c160a6c03f81d50e8604fc70342a38c8617b4134c64b04d2183c0578680850b115c3bc427f8bce227a13bc42d08562fc2132cd2718061104217877e84c72fbc2178cde84bb12740f68c1f079909561ca817707da04ca128c5590f05064625d8190837b15fc3ed41218242124c0de84930b361684678424f8a6a01a425d8354848f0544114c2290eed08ae0a6822a826b091c09a814115c1091e5ce813b15a105f60be83990ef109160008dbd0d3a0ed448d423f86821de2038c0710ef105de1cb81770ef108f60338e7a837306e43bc423592ee2602119c46b155108be58e842f15b508ae0af87428453) (q (ReplayFast.packedGroup 6 0x133c3e786150c2e00d406680a10a32228400b4035806e11bc021830d02ca00d424082c508fa11dc26787cf01061d0c00082c30c2a019412081eb0a92028431f8e290c2e0b8a032c03708de11dc768404380ca00dc23b82c5090211f423784cf050200cc14a812f0c36186445586090c0600dc23b82c5090211f4140800100860dec6c78369060a03c40e08a56808711dc23e843b0efe031c02181ab0382031446e40c794e210ac5504065806e11dc162848108fa11bc267828100ca0e2406a8001057e254c511826b08361a52032c03708ee11bc267874301de0404099813d0272235c032860d11ed019601b88cd08fa067c47180650506031c6e3413d8e86050c099c8db040204ec4c481ab033a27342be89bc81df04fc0a088da81ab00dc24082c508fa11dc23784cf0f9e1d0c06a80ef0c12040420f809c8203257c0a188d281df1d0c00082c3058a11dc237861508fa08d4083854903e21d7447d814313a1035601b847708de133c32b8481058a11f4140838307120354077810712b2106c06582df0bf61dfc0d1802081df00dc23b846f099e11f44b686030876260c073c42b0efd035606a89010139033601b84a105d60c34175808301ce2354066804105f20a7c73082eb0362054409e80831c4e1dfc3a18e2b0042050c46b842d11dd039e04182f90082062c14f40cd806e0bac250830d006e010404180cd001201a4032810107a5033601b83ad0082004420180cb019a065c2fa8037097610fa066c037097614cc29a8444811f023c24240bf9bda00da05cc0b911c22baa05cc14102762e8a020c08305f2010414f40a58d9e00da04fc2a50efd010601b80830082054c76c88ca808300dc17584a100820c32030c3950371010601b80a5006e0c0417f827101060bac0d884a102a207d43a1809f019a02fc163836d04f6101c13c86230efe04cc306860902ca08ec02080b9054a03bc64c806100ba008434481670272039c0cf8bea81cf10ac0cf8be480c30a940f3839500c210bc073854302aa05b456f8143179105b601584f905821b142c9865d031216bc5f4415595b2050c5e240b98362076405c8184826700dc0a8808305d6033405f81b104f60bfc16382790c461dfc203836d013e35443a1827103ea08ec54d84d10082182c33183f1026601740108139180a10ac60c413383ce018409981890d523644217815515b22b7c01584f905810556217814982862f4a099c22f028604ec5e340618a26147c0308143162d033601b809f05fe020c250847d08ee03340aa841a819b186c15f863f0dba38a416b828b09b618142fa80cd06a606e2066c3550729027e01b82ff01060bac2508151013e02fc71482bf08ee0334145409f806e25546a882ff036204cc23b809f0c0632aa04fc03702a20bac38f861b08ee0afc20980830e86128414583150052152419681f109ce027c18487a506921dfc0218149033a35220a4c143040104ce01b89551aa205440d882ff05d61c7c17c82c704f609e418581330a0a1b444be81e10d1904ce01b81b105d6054413d82ff058e09e4311841312aa04cc38f808303e205b4306814901020fc428881768293255417581b103e205b4196814909cd05b601b860f16f213420a4c037065a255417581b103e20be4311877f01061d0c25081510c1a05245c48389098e00840b38eef02da16540d44149806e188c3bf89550e860c1c03d81e70eee00dc3b9814906d2095c1b8430b806e188c3bf813305d6054426d84e1067222ac30785a30cea027c18483490742105c263830783aa0262182c8cd113a23da052c0a50d190c0e2f5803685f31c1c01b40df85f2037c66b42fd8c1a0af217cc0df056a2c8a109c955042605f2179c0091c990bbe1108cdc85d316442ba875d02b62a9a047c063011d0b8e2c8816e85bf100c1e942d58442078c59242d3964e0a34671427584420ad46864217851a09a427d8b3082af055c541822111e1055e14681e311e90376149877501ba00dc32b81571d8e1dfc14c83930f0a09d43b941578efa0a6414e874302ae1d0c01b844b0f3a1dfa0abc77305aa1dec16982170d6a1e0c396861e81bb09c40ab80371bae193c03f829905be101c3c187730b7a0a742ff80dc85bf1df416ec7b3006d014e76d8052845330142178d28834708a43a140fb836213bc10c40ed8a8a068a06ec77f0e86049c083809d02222e82050c777006e1284050878305a20522050c0a101da03ec76d80dc85b725142bf85aa85af17cc1454277800623e2131c27704c502d62918541100e27c430280b484a309443bd42a9855234ca15ec2bd04de0ad468042bd968e08cc59e42bb85762ccc1378cf685770ad41198b3e83a7074c6a64281899215da05ac5bf016a20e208dc589082e003e26d811b001e0d42132c605015d096e03b80d284730414033815e842b30042158c1283d335343568c9b0575077e2068bbc83b72f74571819d17cd073e67e826f1671072e0e580bb04422d0a063c4bb1b1e031c1e941cb969e09bc68b412982522cdc5148b4e82530ad41108d08823b04745a18233166d047615a826f19f5046e26e83310741045605d8af481fb03f4683828d167903f627d82b5169901460288af881f3072c211840e817f06c417f82150be1005e11c82fb03620b7c1d980bf002e273c6b981e90b72376a07ac3b5082d) (ReplayFast.packedGroup 6 0x84c45b8153067e01643bd407d8066016c0ae829d052a1dfc16e8785061203b439e866d096e01f419f8d8f022505761ee80d903a9044e0bd83db02a60e6c3bd40ed85ee2514434407d80b60b7414e83090f0a1dfc0198295053605340bb82550606005c03e80ed0c0616dc75486e9058a1ddc11b883b19ea0b240ff40ed8c1e0504123407d82ee063c216807d044a03b203ec3dd053a1e1447c824303f21ddc12884b880b700cc14a829b029a1df44a6826500fa05740f9817700c209540a98253067a136c282811300b609440d441f3853a1dfc3be83f9129a0cfc6cf8e7b096a07cc3c283090c26081c1ee81530ef60e6c24783db0dbe19b4332873d029e251440a4207827a0504103826d90760b443c1415d8aa200ec0ae88b680fb1dfc302860d0c1614f409e8355070e01f4204828884cb1df4151877e81d331b413680e90aa1095e0b6816b00bd091e14e81d506121ddc3bd82370d861e0a122cc47085a2f4a113c807062104060638100841711bc00b806a822b045457c826f188507f6225877c802f0ac400b405183460142007c17d001e05da0fdc4e309ea09fa0efc0c703be18340f541df861607ec12b807f018e0f7411281eb03be050402182431aa207f414d82950efa1e1415982db10b621cc4348499102907f61218d51034507ee30586090109077e1858050839704dc16b40f381e6360c1604189831208840ed418f831e072a0ecc28d0576078c2178ae283af1b4c08041cd87ba04f20ddc1bb0071072e4588b028163241c05881e0837b1db42ee8760835f2b4c05d8ace83132b7c5148ae282eb05d411082b514a905d647a8a2911d104a61ce839f09ce0d2c00a411d82da0992064c2a5010f010c12c406f8486082c12040658e9620043aa81fb0e99013612388d8808f011c0e5804d008e0472026c047009a0194300826f1a4501960378c6d009a011c032860d0c16061a037c04d04de011c0038065011a1dfc2178bff192606742be8cc880cb09bc27f8a31007a019468f86071a4501960ef8e8f02ea06f468e404d808e072c3068b5a808f011c005831b0251011e30682e90ac1002e12280651c9206bc0058ccd008e068403781a919d61a740eb892716da08ec5df8b75069a326c34b86ad1a9a143c6058b9703fa001c13980c9010e0622005c1af00160914177804d0ac236dc0048a3102620ed40ec41af848a342429380651c9233142a08501033a322a08dc6050399002e12282ef00ca013400583f1051a3412005c51102da046c113800b00120d4429584db066a10540d742ef952a296c27f896481cb181430680e080cb091459b8b4f09fe149c03280e50671019627f88fb009a15846db8009067604c41da8064848b088459b81e3169623ec0268245000e0b3621b81d30a62353408d83510012089a0e9c0c7076a074a122c1e3169614e40268e49059a05b412281a8859b1dfc64d842f15c9046e08d8dea8577078c1468b5484d30aec5a3826916990aee146826f1a2909d609485991a160ad45a840fb9c9203ea119c23304de0bba119cb2301762c9a042c2750109073e06f811d0b320c3c11981ce818b031466c82b5164d0a26144842b085a2fda144c68317e9059659a8cc3033a3222028c05104420ad461e411584420452007c00f05e636da007c2890a2200a41fd816d02ca055c242800f0672162400482cc8513378c19a8289066e136c0728176842f085c15d41918a4614940f9860d03220c4e3bf8311861208fc692430f839e0ad45a24307861e149429181f3060e00cc1848b5c861f1494183860d01022d8a186c1b116f214a4291827d14621a74005800902c620aa185c03301010c262bf8784860f1494137860d1a510c0606e875885d30ba409e42f982da0bae021813283fb33345cb81fd1a710ba60f580c707e1062632f86a90311007e0b6847b08da07342a6843d003e03ba166c165059a055c005888e80a7183409e403780a600da05ac0b5006d0b2e165803685c72ab401b40e181c200da166c2cd006d04c60988036849f093c01b425584aa00da0bcc179006d097612e803685bf365401b42d79ce200da162c45f006d0b0e1ec80368323064401b4227844e00da0ddc1bb006d06be0d780368213042401b42bf9d0200da15cc567006d0a7e208803682eb05d401b4095812a00da0b5c16b006d04360868036826f04dc01b428b9dba00da141c3c7006d07ce0f9803685030f5401b405b80b600da071c0e3006d09ee40f803684f3226c01b4271860200da046c08d006d061e0c3803684d71b2c01b42598ebe00da12bc259006d08ee54b8036846b32dc01b421f983e00da100ca9b006d07e66ff803683eb327401b41f1993e00da0f5ccb3006d079e6cc803683c31c9401b41d99c6a00da095c12b006d06e635b8036832f119401b418b9b3600da0b6c4bb006d059624d803682ab12f401b415387da00da0a0c651006d04f626880368267133c01b4101899a00da077c4cb006d035e263803681ab127c01b40c7893a00da062c22114522c8202ac539025208842ca8054815f07e401b4065806e12ec44d8601015d010e32b8036806b3b0401b4017806e11dc23784cf09020b1423e87cf002e010c3c680350c2a185c1744035806e0ae423b846f099e186c16186190c2e035c10c88fd043d005e01b846f008611dc162848108fa))) (q (q (ReplayFast.packedGroup 6 0x1dfc0b6813103320da401381af007a033a000c00102a60044025832b06520c9c00ac1bb053a043414a829b003d0046000804b06520c9c0598015003600440a98051007e00ec0f8828102da0d5411c874280a300040a981b90002012c00a801b0166004429a815300a2015c2b6805880af054c448809480a3000429a804b0166005400d801102a60144448829f00a9014600a80c700ae084400080150036012c059853500220152025c001002a054c09b818a80370df4081818a802b00040a9801b002200540258051007700ec02cc243016d01460a9837f005a00cc0a5404b810e000200dc01b000100ee12782808037054c02940158002005400d85270aca00ea00dc01b00ba00cc37a401b802a017c0004015814602a40008153018e02cc194837d0776006c7158015003b0c140e0866b11910056059801100020df406381530152028c19483bb003638ac0df8327002a018c1a484e700fa06d43518155003a0f242c8401d82aa38ac03381bf0156015402c8241041a07741638261012500560598011078a00041be80c702a602a405183290776006c71581a902f61dfc19380ab002a367c73d801d0cc204840e881dd00a2012c06585a101c901560d187d280a30a740648742809711cc73d80151c56012c125825a8097055400881bf0002054c1208c99003f081c3c2401d8502000200dc16d12720d1c06d84528023007c279801d16da00040088955124e02cc00d829905362024025401d803e13cc000832902a600fc1a28349003900fe06384e70aca2e0a00ec01f000200444aa80b3003639ec14d815304f613cc493880912aa097c195801d007e06cc06085850097068c32d403f802a0a3c093815302d6034a00fc0010022054c00f834902fa00cc4e5403b82a6072a00fc00102a6002c06384e70a0e075a005c0c7001500460a980c70a4e0df428084e700170e746a7804b05bd000600080110016031c00f8317007600246f7860f03d6353201dc317018e07ac1a7401f80020044509800b003e002473c8197053a1d0c3c28071056615fc5a8401f80020a740088a130016392400f82a700760f243a1859102b6066a01dce4916b21614060401f8022000414c817e800300445098001001600140be801f00aa019403581df003e05d406381ef00a200fc01d406b830205c40bf4065818e0a6c08f826700ca090c062809b050a088a032c80900a10156509834f069a1b8400484db048606142a888090536014201fc16d00ce10d40478418803f09044ff80c48023002c0028e490022323c6a68c9b0efe0624072842f1452088459d401180160014185801103be05f2008c30b002214b4270816d003e002c00280c705d6392401f8141052d00fe7248195018a27fc01f86ab01f606c41e1820e807f03142b8805504e9004600f8109001600147248e911c6e139c0be81df018a004434785910a9e086415482fb0461007e084800b000a392426d834d1d2238dc0be8d7703be004610e80c513fe010c14b400b8ac205b4063860d0265001636c8005001614b40768011007e019406383cd1cf2019c00f86ac80cb02cc014808b1c9206fc356816d018e05ac242403f8a1a1a7434d83ca802339e400486ad0022087c6f789270475004665a83b51cf2002435680b31c9206fc098833b00fe35da005c005016639240058011007e353464d877f01ca0884117819f06e22c3201fce49016606fc1e083bf076a031c0b6806502c600fc03786750a5e136c158811280cb090c01fc3170265004600583b5000a000410f850d007e25540c186a309ce14c4008816d026203fc77b40118efe004414e82a50e85004664d869707821bec11280b31c92090403781e9015e0adc00880d705361d0c0d180ea80231dfc1e086fb0bee0ed420b814d02be068c032400b800a002c008850d0d3609ea008c0b31c9205ec07b80c700d5002e0598e49003a0ab40bd40058166392407c800b0aa60efc1dc8505000a004401f81830d3a1594098853101a2038464d877f03b203a2008ce49016602da005c0110016048207bcd4d193607643bf400b8166002c10f803f1bde249c11d8c9b0efe0a940a68742801703dc5c483b501660c6c0058e4901f206fc47c81ed0542070c08586e1043a044e0b6891b139e0cea085c22d0f0d03de72480b301f2136c28685091c6e06fc47c821d0242074c4ff80430c1d004600884dd0d5a14b403f858a802339e400480110d5a05b472480b301f20cec094891b063e055c5c481f681db141434740e99996068412440e181a2078c0d6824881a30b5416940b782f623e42a285a7023102b61c88216812315bc15f857280fb031c06d835509ce00441ce840480bf054c0be405b8536255202cc0910a5a39ec2c8858b015a02dc068403b856600cc02c814d02da0b2c14a829b1b1e016c02f860908060fec085877d04a600ec1b4840902c9016e1058033027a0b1407082cd0109016615980590066053402d82dd01d2180c2ff807c81d31dfc019814d02ce10c407285550aa103960ed842f16aa33440ce8cae80fb00a43bf8295027a0b14074860f03ce045c0d380851d52074c104831080b3183430580e50efe016c02c82dd04021b64113405980b60164306860b027a0e1c1004059853a00cc14a877f00b60b743c2830901da1cf433684b7029a03dc14d815d00fa) (ReplayFast.packedGroup 6 0x35c00e81530026006e3a180178272006a009c16d08d2199c2d48baf002602c200ac1a302da1dfc09e86030c1a005404c812302ed00560ea8d510eee05543c280118cf61dba007c1d50022003c00a801f00f6005c3bf401f802211a4005838f0296093c0028031005e00b402181610346200a00bc0990c060e8a00ac1d500221d0c0be8177026a093c493817a80230a5414d803302fa05dc4aa8d8f002207540bd40118066003c00580d902fa0ca40e38014801f095c09e400b803e003c005830b02ed002e18583f10016010c14e80c703d61a12005c3f1001e007c030800b001e007c0308017043e0fc41e08010802f003c00f806107e20f041da80c70666005c14d87230021005e1f8800f003e0184005c115002e068c005801d82da1a12007c00f003e00741a6802709c6000200ecc8f001f003c0b681fb0039003e0b68101003e0c2c007402787e2003a00fc59d00a6007600083f080130e6c2754005800a0e0c09e4005800a00cc0408005800a09a407e8009003a34bc1468b56803b08840f18b4c801315840b6827901de031c6f14005803e00140048049044209bc68d40098012021401482cc801324241108aa2800b00ac00f8085003a00ec217877f02da110421f8e470802087c13e8089008e001435380091c9239e4013819316ad009e1108cb1033a334a002c03b085e0214002802680772d8c1108d42804f00ec1108b61161e2b540a28026807735046588b77178207140134005800a37aa015c01f010a00a400e80b90ed204ec0248909059a183a00fc01f067e0074216802b0efd007e00f803b00571814220401f803e00246dc401f803e28c401582e300771dfc3028228805728c408e8560803f0fc415e80c703d6158200ec9b513660734604801b02a60074607801f180a36e4212856100122bac0b6811b12360ad45188bf8803f0734604801b02a6007c1378aea803f00cc0e68c09003e006a00ec1cd1812006c0a98a29017608845fc8c0501662baa00dc1cd18120074607803b00362bac1c4838317f23014276803d17c600ac01f8c17081203cc0cf842b17da394460c403f839a302401d801b15d60e245fc803d17c600ac00e8c0f07063014276803f1746102c079842b0bfe306201fc03d17c6006c575801d181e00bc0198ea1033e2fb201ec01b15d600f46f88c16807b00f43a1803f174604fc5e9403f803a00f40e68c090076006c575838312a600fc13381c8807f0734604801b15d600ec1c485bb040100f600d803315d5006e036822b003a303c00d81ab17c5006e00e8c0f039a3024036801b124e018201dc1cd07e2302200ec1cd1812043c0e68c0907e22bac0a481cd18120e04602801d182e17f460c844101cd00760e68c09070e03c45fc401b95d60884575853900363064298803b084e00741aa403b8efe0d1c0d28e6117d9006e1c08c0f07062bac2ec801b1c56093c1e88132803b303c034801b834a2fb2006c00d005a05e2005c151078207d40f082e701ea086a001c57b0346065c1844001803a0004001815300a605da001c00b0096000c000801d00761d0c3028285054a1dfc046801b046e1efa01dc60d04d1006e000801d00061814046804b003613fc10f85410a5209dc120830d0485006e00e800103be037a001c00b0e86012c014800100160074001817700c20efc1e0803b00360ed4038804d0262027a01dc243046208ca00dc06102ee087c33a82e5020e027415981af04de2eea001c04b003a000401e800300c20efc1e0801b043e00ec120824300ea033201dc01b007a0074000800300c20ed41e083bf009608cc12e8230803700f400e8001000601841da83c1077e012c063804506661bec11987230035000e01e804b003a002c00080c70c0a02d401f811d0efe01140208529007627fc13180df024e199c1e083b5051e1c8c001403b843a0e9c01d8262808b09041218687019900fe025803f1aa2090a01fc0b5003a181401e804b00160004022877f008214a401f826313fe08744e78a3105f9010605a8040808b02d400e8605007a012c0058001088200fc020c54117b613fc0e7403f85fa136c05a821f1462273c71e8003007e27fa01ec04b003a00040568177008228c401e880904860112020c01d000205dc05684ff0a8214a402580450482090c3438040808b0074000804b00760112025c087018e0be40058684803b002c00e80010096020400f838f064e1dfc0fe87428097002c00f8052803b05b4005801c807f087417f818c803f054c040401d85020202005c001003a007c0a9803f071e002c455403f80b6007201dc2370eed007e00e805b003a000401980610a0206442a0401d80660074029801d0002007c0a982fc803f054c302801f08821dfc27f85410c1a0c1c2158228803f054c063860d052a182c0a381eb030e04b4518401d8002007401981770782018200ec0010066004614e817702a601841df801d048619d417282b1055e00440bb8153053a090c0418241040a082403083b5018e0b6400f80d7007619142ed814d04a603d4067403b856608940bb83dd05b61e1200fc1eb01c60c4a00ec29d0466006e0f68230802305dc0a98061077e011c14e818f04de02ec5838ac70a8a071411982430cea0b94176823f053a05dc0a9818f04de02ec58385450466090c041801d037e01841da812f018e)) (q (ReplayFast.packedGroup 5 0x19c4004876105e23992004c2710011002e052826d0f0900264a2876c8003003400180010256002a000c7850002003c0088008801f00243be89450e721ca43b985b305721e0a000c00f049a0002007c00305020992006c0c7006900260028776800f1ae400440058006010c00582c305060c02001c005001a06e40218007053a055423c847708d20054007815b00060bec66a81f105c20a6400581530f1a29340db894103c9003e009816d000a0e4c00a8111053a049c00681b9000e11a4239817300160a640078389027e08545cf85ff083618fa003c0050526001402183930026001c12c82a4800f05b40aa86e9000a09ac0218cd5002e35dc00980dd0032398c0de8006802f001413582fb02aa35e423c8477046a0b84021829305320c6462b8202802b0a4c002401382da1dfa006c16d001a1dfa007c16d0706323a006c00507260a9400680d702da001414e8293024e003c1c18244801f001414e816d024e003406b80eb072500360dc80048013053c24b839b001210a4233400582da001401c87590eee05543c289450e7e19c417a82cf1cc900160b6846908e6004c0068015001600140338125047a389c1aa88c3083e24d426d84e106f618240488158800b004c0068015000a002c3a1800f02a6035c00b80ea801f002c06c800e800b05b423484730186007420d860900090056006801302da11a4239856106fa01ca006c0130e8605b4006801b0cce00bc00a400d801a0284009824f0e8605b40058077002a041413383550a7a015200dc05d00f10036009874302da007c00681070036057c64783830c1204f200dc00d003e004c127816d0cce019c64d835509c6136c29e85d7028204f41c1866300a9003600f874308d200844838161001a057c005860904b2006a006c01300ba003403c4021803e004c127874302da055436e89931c4e0d5473d834f017a138c26d85d7028232a47768709027a0c841c1821d02dd007e009816d003e008436e8e2706aa367c1a784e30a7a183c06b8001001d0086009874302da11a42398907017e0584155802102be034c647842507060174053800e804305b423981270036025c000401f8026093c3a1816d0346041c00a866700ce326c1aa812309b614f40c287d2802b05b423a815f191e1094061838300ba003c37a82de802700540b6877f0026007c00a801302da1dfc09e86030041007e06b8244802b005409e801d009d00560b68013024e0f7400a401d82da048a00dc16d0c610056143816d0efe0094215816d0efe310406b87c080271d0c0b6877f002a035c009801b024e0a1c0a180228037007400a815301ae006a009c1a3002a) (ReplayFast.packedGroup 2 0xa1ddc001800101aa0504099400180121d0c0008083006e1dba000c75900021dec3c186f70e4e356c3ee80010ef61e0c37b8731000e0a443b8400780fe1dfc30880010ef60a2c2bd84b5000d0026000877b0f061bdc3998671001205a4261400980021dec005856b0ed61bdc39387331ab6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24468 : (runProg 6 (evenMask 217) (s24468,get4 s24468 0) p24468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have good : Claims4 f s24468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4936 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1177,(R Z6400 u64 64),Z1177,Z1177⟩,⟨(R u109 Z2121 109),Z7366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5292 u15 15) u79 79),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u92 Z1393 92),(R Z6600 u64 64),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2325 109),Z7510,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3376⟩,⟨⟨Z505,Z6018,Z505,Z505⟩,⟨(R u93 Z1592 93),Z6794,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z7740 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6226,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1850,(R Z7080 u80 80),Z1850,Z1850⟩,(R u56 Z2796 56),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5071 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,Z6440,Z1199,Z1199⟩,⟨(R Z2186 u108 108),(R Z7403 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z282,Z5501,Z282,Z282⟩,⟨(R u29 Z1468 29),Z6668,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z7542,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3491⟩,⟨⟨Z558,Z6072,Z558,Z558⟩,⟨(R Z1735 u33 33),Z6819,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2591 49),Z7789,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩,⟨⟨(R u20 Z995 20),Z6272,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7185,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 Z2852 56),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5211 u15 15) u79 79),Z88,Z88⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6482,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z2239 u108 108),(R Z7453 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3260⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5772,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1496 93),(R Z6712 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z7577 u64 64),Z2435,Z2435⟩,Z3618⟩,⟨⟨(R u44 Z580 44),Z6134,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u39 Z1770 39),Z6850,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7841 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1108,(R Z6310 u80 80),Z1108,Z1108⟩,⟨Z1963,(R Z7282 u64 64),Z1963,Z1963⟩,(R Z2970 u60 60),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5240 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1336 92),Z6558,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7488 u64 64) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3320⟩,⟨⟨Z478,Z5978,Z478,Z478⟩,⟨(R u93 Z1529 93),Z6771,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R Z7659 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩,⟨⟨(R Z719 u80 80),Z6178,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1825,(R Z6882 u64 64),Z1825,Z1825⟩,Z2768,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1137,Z6352,Z1137,Z1137⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7318,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R Z3023 u60 60),(R (R Z4897 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z6412,Z1181,Z1181⟩,⟨(R u44 Z2150 44),(R Z7376 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5305 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z6612,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z7525,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3420⟩,⟨⟨Z509,(R Z6026 u64 64),Z509,Z509⟩,⟨(R (R Z1629 u28 28) u64 64),Z6801,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z7754,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3826⟩,⟨⟨(R Z962 u17 17),(R Z6236 u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1857,Z7086,Z1857,Z1857⟩,Z2831,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5095,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1205 56),Z6454,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2191 44),(R (R Z7410 u64 64) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3205⟩,⟨⟨Z292,Z5566,Z292,Z292⟩,⟨(R u93 Z1484 93),Z6678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z7552,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3500⟩,⟨⟨Z562,Z6086,Z562,Z562⟩,⟨Z1750,Z6824,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R Z7796 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3874⟩,⟨⟨(R u20 Z1002 20),Z6280,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1940,(R (R Z7201 u64 64) u80 80),Z1940,Z1940⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5217 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z6490 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2244 44),(R Z7462 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3293⟩,⟨⟨(R u1 Z408 1),Z5800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z6730 u64 64),Z1500,Z1500⟩,⟨Z2475,Z7600,Z2475,Z2475⟩,Z3635⟩,⟨⟨(R u92 Z599 92),Z6146,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1801,Z6857,Z1801,Z1801⟩,⟨(R u113 Z2713 113),Z7846,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1118,(R Z6320 u80 80),Z1118,Z1118⟩,⟨Z1972,(R Z7297 u80 80),Z1972,Z1972⟩,(R u124 Z2983 124),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5247 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1348 92),(R Z6568 u64 64),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2313 109),Z7495,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3326⟩,⟨⟨Z486,Z5990,Z486,Z486⟩,⟨(R u93 Z1533 93),Z6777,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),(R Z7666 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3727⟩,⟨⟨Z789,Z6194,Z789,Z789⟩,⟨(R u44 Z1829 44),Z6947,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2778,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z1142,Z6364,Z1142,Z1142⟩,⟨(R u56 Z2044 56),Z7329,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3029 124),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5060 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z6420,Z1187,Z1187⟩,⟨Z2170,Z7390,Z2170,Z2170⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z244,Z5437,Z244,Z244⟩,⟨(R u92 Z1445 92),Z6624,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2335 45),Z7533,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨Z522,Z6046,Z522,Z522⟩,⟨(R u92 Z1637 92),Z6806,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2576 49),Z7770,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3847⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6244,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1866 u108 108),Z7092,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1212 20),Z6462,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2209,(R Z7421 u80 80),Z2209,Z2209⟩,Z3209⟩,⟨⟨(R Z296 u72 72),Z5636,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1488 93),(R Z6688 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7556 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3531⟩,⟨⟨Z566,(R Z6098 u64 64),Z566,Z566⟩,⟨Z1755,Z6839,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z7808,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3878⟩,⟨⟨(R u93 Z1070 93),Z6288,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z7210,Z1948,Z1948⟩,(R u113 Z2927 113),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5225 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z6538,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2251 44),(R (R Z7467 u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u65 Z446 65),Z5962,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),Z6756,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7621,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6154,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6870,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2731,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1124,(R Z6332 u80 80),Z1124,Z1124⟩,⟨Z1976,(R Z7305 u80 80),Z1976,Z1976⟩,(R u124 Z2987 124),(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5263 u15 15) u79 79),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1360,Z6580,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z7500 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨Z496,Z5998,Z496,Z496⟩,⟨(R u29 Z1554 29),(R Z6781 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z7678,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z6204,(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨Z1834,Z6959,Z1834,Z1834⟩,(R Z2782 u120 120),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1146,Z6372,Z1146,Z1146⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7341,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 Z3033 124),(R (R Z4922 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5064 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1195,Z6432,Z1195,Z1195⟩,⟨Z2182,(R Z7397 u64 64),Z2182,Z2182⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z268 u8 8),Z5466,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z6660,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2339 45),Z7537,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3470⟩,⟨⟨Z542,Z6056,Z542,Z542⟩,⟨(R Z1656 u80 80),Z6813,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2586 49),Z7785,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3854⟩,⟨⟨(R Z988 u81 81),Z6256,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1870 u108 108),Z7165,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u56 Z2844 56),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1229,Z6474,Z1229,Z1229⟩,⟨Z2235,(R (R Z7433 u64 64) u80 80),Z2235,Z2235⟩,Z3237⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5724,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1492 93),Z6696,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7568,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3613⟩,⟨⟨(R u44 Z572 44),Z6118,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1761 u97 97),Z6844,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2628,Z7833,Z2628,Z2628⟩,Z3882⟩,⟨⟨(R u93 Z1083 93),(R Z6296 u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z7232,Z1956,Z1956⟩,Z2942,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5234 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,Z6550,Z1327,Z1327⟩,⟨(R u44 Z2260 44),(R (R Z7482 u64 64) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z466,(R Z5970 u80 80),Z466,Z466⟩,⟨(R u29 Z1508 29),Z6765,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7646,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3651⟩,⟨⟨Z682,(R Z6166 u64 64),Z682,Z682⟩,⟨(R u44 Z1820 44),Z6876,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2748 56),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1133,(R Z6342 u80 80),Z1133,Z1133⟩,⟨(R u39 Z1996 39),Z7311,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2999,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5275 u15 15) u79 79),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u92 Z1389 92),Z6588,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2321 109),Z7506,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3359⟩,⟨⟨Z501,Z6010,Z501,Z501⟩,⟨(R u29 Z1568 29),(R Z6787 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z7735,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩,⟨⟨(R Z908 u17 17),Z6218,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u44 Z1838 44),Z7029,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2786 u120 120),(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1155,Z6386,Z1155,Z1155⟩,⟨(R u45 Z2084 45),(R Z7361 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3051,(R (R Z4930 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4960,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1178,Z6402,Z1178,Z1178⟩,⟨(R u109 Z2122 109),Z7367,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5296 u15 15) u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u92 Z1394 92),Z6606,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2326 109),(R Z7511 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨Z506,Z6020,Z506,Z506⟩,⟨(R u93 Z1594 93),Z6797,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z7742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3767⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6228,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1851,Z7082,Z1851,Z1851⟩,(R u56 (R u39 Z2797 39) 56),(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5072 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z6442,Z1200,Z1200⟩,⟨Z2187,(R Z7405 u80 80),Z2187,Z2187⟩,(R Z3182 u64 64)⟩,⟨⟨Z283,Z5526,Z283,Z283⟩,⟨(R u29 Z1470 29),(R Z6670 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z7543,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R Z559 u79 79),Z6078,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1736 u33 33),Z6820,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2602 113),(R Z7790 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3866⟩,⟨⟨(R u20 Z996 20),Z6274,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,(R Z7187 u64 64),Z1924,Z1924⟩,(R u56 Z2853 56),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5213 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6484,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z2240 u108 108),(R Z7455 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3261⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5773,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1497 93),Z6718,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2453 44),Z7591,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3619⟩,⟨⟨(R u44 Z583 44),Z6136,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1789 u33 33),Z6851,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2681,(R Z7842 u64 64),Z2681,Z2681⟩,(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1111,(R Z6314 u80 80),Z1111,Z1111⟩,⟨Z1966,Z7285,Z1966,Z1966⟩,(R u124 Z2973 124),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5241 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z6560,Z1343,Z1343⟩,⟨(R (R u44 Z2268 44) u60 60),Z7489,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3321⟩,⟨⟨Z481,Z5980,Z481,Z481⟩,⟨(R u93 Z1530 93),Z6773,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z7661,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3686⟩,⟨⟨(R Z720 u80 80),Z6182,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u44 Z1826 44),(R Z6883 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2769,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1138,Z6354,Z1138,Z1138⟩,⟨(R u39 Z2035 39),(R Z7319 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3024 u60 60),(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,Z6414,Z1182,Z1182⟩,⟨(R u44 Z2151 44),Z7383,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5312 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6614,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z7526,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3422⟩,⟨⟨Z510,(R Z6028 u64 64),Z510,Z510⟩,⟨(R Z1630 u64 64),Z6803,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2557 113),Z7755,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3827⟩,⟨⟨Z979,Z6238,Z979,Z979⟩,⟨Z1860,Z7087,Z1860,Z1860⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),Z6456,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u44 Z2197 44),(R Z7411 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3206⟩,⟨⟨Z293,Z5599,Z293,Z293⟩,⟨(R u93 Z1485 93),Z6680,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z7553,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3503⟩,⟨⟨(R Z563 u79 79),Z6088,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1751,Z6826,Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z7803,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩,⟨⟨(R u20 Z1005 20),Z6282,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1943,Z7203,Z1943,Z1943⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5220 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R Z6492 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2246 44),(R Z7463 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u65 Z434 65),Z5809,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z6748,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),Z7606,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3637⟩,⟨⟨(R u92 Z605 92),Z6148,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1811,Z6858,Z1811,Z1811⟩,⟨(R u113 Z2714 113),(R Z7848 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z1119,(R Z6326 u80 80),Z1119,Z1119⟩,⟨Z1973,(R Z7298 u80 80),Z1973,Z1973⟩,(R u124 Z2984 124),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5252 u15 15) u79 79),Z139,Z139⟩,⟨(R u92 Z1349 92),Z6570,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2314 109),Z7496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩,⟨⟨Z489,Z5992,Z489,Z489⟩,⟨(R u93 Z1534 93),(R Z6778 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z7673,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3729⟩,⟨⟨Z790,Z6196,Z790,Z790⟩,⟨Z1830,Z6950,Z1830,Z1830⟩,Z2779,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1143,Z6366,Z1143,Z1143⟩,⟨(R u56 Z2047 56),Z7330,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3030 124),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5061 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z6426,Z1191,Z1191⟩,⟨Z2171,Z7393,Z2171,Z2171⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z247,Z5447,Z247,Z247⟩,⟨(R u124 (R u92 Z1446 92) 124),Z6654,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2336 45),Z7534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨(R Z534 u15 15),Z6050,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u92 Z1643 92),Z6809,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2577 49),Z7774,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3848⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6246,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1867,Z7093,Z1867,Z1867⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5121,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z6464,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2229,(R Z7426 u80 80),Z2229,Z2229⟩,Z3211⟩,⟨⟨(R Z297 u72 72),Z5697,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1489 93),Z6690,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z7558,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3564⟩,⟨⟨Z567,Z6102,Z567,Z567⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z7810,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3879⟩,⟨⟨(R u93 Z1076 93),(R Z6290 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1950,Z7211,Z1950,Z1950⟩,(R u113 Z2928 113),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5228 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1304 u81 81),Z6540,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2253 44),(R Z7477 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u124 Z3303 124)⟩,⟨⟨Z455,Z5964,Z455,Z455⟩,⟨(R u29 Z1505 29),Z6758,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7622 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6156,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1815 u97 97),Z6871,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2734,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1125,(R Z6334 u80 80),Z1125,Z1125⟩,⟨(R u39 Z1983 39),(R (R Z7306 u64 64) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2988 124),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5266 u15 15) u79 79),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1380,Z6582,Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z7502,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3351⟩,⟨⟨Z497,Z6000,Z497,Z497⟩,⟨(R u29 Z1555 29),(R Z6783 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z7680,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3739⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z6210,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u44 Z1835 44),Z6965,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2783 u120 120),(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1147,Z6378,Z1147,Z1147⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7342 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 Z3034 124),(R (R Z4924 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5066 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,Z6434,Z1196,Z1196⟩,⟨(R Z2183 u108 108),(R Z7398 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z269 u8 8),Z5474,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6662,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2356 109),(R Z7538 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3471⟩,⟨⟨Z547,Z6062,Z547,Z547⟩,⟨Z1712,Z6815,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7786 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩,⟨⟨(R u20 Z990 20),Z6258,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7173 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2846 56),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5172,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6476,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2236 u108 108),(R Z7445 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3242⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5752,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1493 93),(R Z6700 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z7570,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3614⟩,⟨⟨(R u44 Z574 44),Z6122,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1762 u97 97),Z6846,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7835,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3883⟩,⟨⟨(R Z1091 u81 81),(R Z6298 u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1957,Z7259,Z1957,Z1957⟩,Z2946,(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5236 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),Z6552,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z7484 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3317⟩,⟨⟨Z471,(R Z5972 u80 80),Z471,Z471⟩,⟨(R u29 Z1509 29),Z6766,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z7652,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩,⟨⟨Z694,Z6170,Z694,Z694⟩,⟨Z1821,(R Z6877 u64 64),Z1821,Z1821⟩,(R u56 Z2749 56),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1134,(R Z6344 u80 80),Z1134,Z1134⟩,⟨(R u39 Z1998 39),Z7312,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3015,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5276 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u92 Z1390 92),Z6590,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2322 109),Z7507,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩,⟨⟨Z502,Z6012,Z502,Z502⟩,⟨(R u93 Z1581 93),(R Z6789 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z7736,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩,⟨⟨Z926,Z6220,Z926,Z926⟩,⟨Z1845,Z7039,Z1845,Z1845⟩,Z2787,(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1158,Z6394,Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z7362,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3079 124),(R (R Z4931 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4961,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1179,Z6404,Z1179,Z1179⟩,⟨(R Z2133 u97 97),(R Z7369 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z194,(R (R Z5297 u15 15) u79 79),Z194,Z194⟩,⟨(R u92 Z1395 92),Z6608,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2328 109),Z7522,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩,⟨⟨Z507,Z6022,Z507,Z507⟩,⟨Z1606,Z6798,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6232 u64 64),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1854,Z7083,Z1854,Z1854⟩,(R u39 Z2807 39),(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z6446 u64 64),Z1201,Z1201⟩,⟨(R Z2188 u108 108),(R Z7407 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3195⟩,⟨⟨Z290,Z5550,Z290,Z290⟩,⟨(R u29 Z1474 29),(R Z6672 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z7544,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R Z560 u79 79),Z6080,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1737 u33 33),Z6821,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2603 113),(R Z7793 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3868⟩,⟨⟨(R u20 Z999 20),Z6276,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1936,(R Z7188 u80 80),Z1936,Z1936⟩,(R u56 Z2856 56),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5215 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z6486,Z1254,Z1254⟩,⟨Z2241,(R Z7459 u80 80),Z2241,Z2241⟩,Z3263⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5778,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1498 93),Z6719,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2459 u64 64),Z7592,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3632⟩,⟨⟨Z593,Z6138,Z593,Z593⟩,⟨Z1799,Z6852,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z7844,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1114,(R Z6316 u80 80),Z1114,Z1114⟩,⟨Z1969,(R Z7293 u80 80),Z1969,Z1969⟩,(R u124 Z2975 124),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5245 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1344 92),Z6562,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2299 45),Z7492,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3323⟩,⟨⟨Z483,Z5982,Z483,Z483⟩,⟨(R u93 Z1531 93),Z6774,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z7662,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3725⟩,⟨⟨(R Z721 u80 80),Z6186,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u44 Z1827 44),Z6887,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2770,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1139,Z6356,Z1139,Z1139⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7323,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3026 124),(R (R Z4904 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5058 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1183,Z6416,Z1183,Z1183⟩,⟨(R u44 Z2152 44),Z7386,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u65 Z232 65),Z5430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1442 92),Z6616,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2333 45),Z7527,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨Z511,Z6030,Z511,Z511⟩,⟨(R (R Z1631 u28 28) u64 64),Z6804,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7758 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩,⟨⟨Z980,Z6240,Z980,Z980⟩,⟨Z1863,Z7089,Z1863,Z1863⟩,(R Z2835 u120 120),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z6458,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u44 Z2198 44),(R Z7415 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3207⟩,⟨⟨(R Z294 u72 72),Z5608,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1486 93),Z6682,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z7554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3505⟩,⟨⟨(R Z564 u79 79),Z6090,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1752,Z6827,Z1752,Z1752⟩,⟨(R u113 Z2613 113),Z7804,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3876⟩,⟨⟨(R u20 Z1008 20),Z6284,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1945,Z7206,Z1945,Z1945⟩,Z2893,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5221 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z6534,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2247 44),(R Z7464 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u65 Z440 65),Z5954,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z6749 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7618,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3639⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6150,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6862 u64 64),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2719 113),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1121,(R Z6328 u80 80),Z1121,Z1121⟩,⟨Z1974,(R Z7301 u80 80),Z1974,Z1974⟩,(R u124 Z2985 124),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5257 u15 15) u79 79),Z141,Z141⟩,⟨Z1353,Z6572,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z7497,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩,⟨⟨Z491,Z5994,Z491,Z491⟩,⟨(R u93 Z1535 93),(R Z6779 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z7674,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3730⟩,⟨⟨Z793,Z6200,Z793,Z793⟩,⟨(R u44 Z1832 44),Z6951,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2780,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1144,Z6368,Z1144,Z1144⟩,⟨Z2067,(R Z7331 u64 64),Z2067,Z2067⟩,(R u124 Z3031 124),Z4914⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5062 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1192,Z6428,Z1192,Z1192⟩,⟨Z2179,Z7395,Z2179,Z2179⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z255,Z5463,Z255,Z255⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6656,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2337 45),Z7535,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨Z536,Z6052,Z536,Z536⟩,⟨Z1647,Z6810,Z1647,Z1647⟩,⟨(R u49 Z2578 49),(R Z7775 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3849⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6248,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1868 u108 108),(R Z7094 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2841 56),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5125,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1216 56),Z6470,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2230,(R Z7428 u80 80),Z2230,Z2230⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z299 u72 72),Z5718,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1490 93),Z6692,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7559,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3566⟩,⟨⟨(R u44 Z569 44),Z6106,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1759 u97 97),Z6842,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7811 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩,⟨⟨(R u93 Z1077 93),(R Z6292 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R Z7214 u64 64),Z1951,Z1951⟩,(R u113 Z2933 113),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5230 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z6546,Z1307,Z1307⟩,⟨(R u44 Z2255 44),(R (R Z7478 u64 64) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3306⟩,⟨⟨Z459,Z5966,Z459,Z459⟩,⟨(R u29 Z1506 29),(R Z6763 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z7625,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6158,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6872,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u56 Z2736 56),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1128,(R Z6336 u80 80),Z1128,Z1128⟩,⟨(R u39 Z1984 39),Z7307,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2991,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z5267 u15 15) u79 79),Z176,Z176⟩,⟨(R Z1383 u28 28),Z6584,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),Z7503,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3352⟩,⟨⟨Z498,Z6006,Z498,Z498⟩,⟨(R u29 Z1557 29),(R Z6784 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z7684 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨Z883,Z6212,Z883,Z883⟩,⟨(R u44 Z1836 44),Z7022,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2784 u120 120),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1148,Z6380,Z1148,Z1148⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7353,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 Z3035 124),(R (R Z4926 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5067 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,Z6436,Z1197,Z1197⟩,⟨(R Z2184 u108 108),(R Z7399 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3158⟩,⟨⟨(R Z270 u8 8),Z5476,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6664,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2357 109),Z7540,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3472⟩,⟨⟨Z548,Z6068,Z548,Z548⟩,⟨(R Z1733 u33 33),Z6816,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2589 49),Z7787,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3856⟩,⟨⟨(R u20 Z992 20),Z6260,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1905 109),Z7180,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2847 56),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5209 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6478,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2237 u108 108),(R Z7447 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3258⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5754,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1494 93),Z6702,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z7572,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3615⟩,⟨⟨Z576,Z6130,Z576,Z576⟩,⟨(R Z1763 u97 97),(R Z6847 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u124 Z2662 124),(R Z7836 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3884⟩,⟨⟨Z1095,(R Z6300 u80 80),Z1095,Z1095⟩,⟨Z1961,Z7260,Z1961,Z1961⟩,Z2965,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5237 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),Z6554,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7485 u64 64) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3318⟩,⟨⟨Z472,Z5974,Z472,Z472⟩,⟨(R u29 Z1510 29),Z6767,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z7654,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩,⟨⟨Z695,(R Z6174 u80 80),Z695,Z695⟩,⟨Z1822,Z6879,Z1822,Z1822⟩,(R u56 Z2750 56),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z6348 u64 64) u80 80),Z1135,Z1135⟩,⟨Z2030,Z7314,Z2030,Z2030⟩,Z3018,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5280 u15 15) u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u92 Z1391 92),Z6594,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2323 109),Z7508,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩,⟨⟨Z503,Z6014,Z503,Z503⟩,⟨(R u93 Z1583 93),(R Z6791 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z7737,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨Z927,Z6222,Z927,Z927⟩,⟨Z1847,Z7054,Z1847,Z1847⟩,(R u56 (R u39 Z2790 39) 56),(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1167,Z6396,Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z7364,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3080 124),(R (R Z4932 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5014,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1180,Z6410,Z1180,Z1180⟩,⟨Z2136,Z7375,Z2136,Z2136⟩,(R u124 Z3089 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5301 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1396 92),Z6610,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2330 45),Z7523,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨Z508,Z6024,Z508,Z508⟩,⟨(R (R Z1628 u28 28) u64 64),Z6800,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7747 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩,⟨⟨(R Z934 u81 81),(R Z6234 u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1856,Z7085,Z1856,Z1856⟩,Z2828,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1203,(R Z6448 u64 64),Z1203,Z1203⟩,⟨Z2189,(R Z7409 u80 80),Z2189,Z2189⟩,Z3201⟩,⟨⟨Z291,Z5552,Z291,Z291⟩,⟨(R u29 Z1477 29),Z6676,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z7545 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩,⟨⟨(R Z561 u79 79),Z6082,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1749,Z6823,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z7794,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3873⟩,⟨⟨(R u20 Z1001 20),Z6278,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1937,(R Z7200 u80 80),Z1937,Z1937⟩,(R u56 Z2859 56),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5216 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z6488,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2243 44),(R (R Z7460 u64 64) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3291 124)⟩,⟨⟨Z406,Z5797,Z406,Z406⟩,⟨(R u93 Z1499 93),Z6725,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,Z7599,Z2469,Z2469⟩,Z3633⟩,⟨⟨(R u92 Z594 92),Z6140,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1800,(R Z6855 u64 64),Z1800,Z1800⟩,⟨(R u113 Z2708 113),(R Z7845 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1116,(R Z6318 u80 80),Z1116,Z1116⟩,⟨Z1971,(R Z7294 u80 80),Z1971,Z1971⟩,(R u124 Z2976 124),(R (R Z4862 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5246 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1347 92),Z6564,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2312 45),Z7493,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3324⟩,⟨⟨Z485,Z5984,Z485,Z485⟩,⟨(R u93 Z1532 93),Z6775,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7663,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3726⟩,⟨⟨Z722,Z6188,Z722,Z722⟩,⟨Z1828,(R Z6944 u80 80),Z1828,Z1828⟩,Z2777,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1140,Z6362,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7326,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3028 124),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5059 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,Z6418,Z1184,Z1184⟩,⟨Z2156,(R Z7387 u64 64),Z2156,Z2156⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u65 Z233 65),Z5436,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6620,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2334 45),Z7531,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3430⟩,⟨⟨Z512,Z6034,Z512,Z512⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6805 u64 64),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2575,Z7761,Z2575,Z2575⟩,Z3843⟩,⟨⟨Z981,Z6242,Z981,Z981⟩,⟨(R Z1865 u108 108),Z7091,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5117,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1210 56),Z6460,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2199 44),(R Z7417 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3208⟩,⟨⟨(R Z295 u72 72),Z5632,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1487 93),Z6684,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z7555,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3528⟩,⟨⟨Z565,Z6094,Z565,Z565⟩,⟨Z1753,(R Z6828 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R Z7807 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3877⟩,⟨⟨(R u29 Z1044 29),Z6286,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,Z7207,Z1947,Z1947⟩,(R u49 Z2895 49),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5223 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z6536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2249 44),(R Z7466 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3300⟩,⟨⟨(R u65 Z441 65),Z5958,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1503 29),Z6755,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7620,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3641⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6152,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6869,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2720 113),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z1122,(R Z6330 u80 80),Z1122,Z1122⟩,⟨Z1975,(R Z7303 u80 80),Z1975,Z1975⟩,(R u124 Z2986 124),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5261 u15 15) u79 79),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1358,Z6578,Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z7498,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨Z492,Z5996,Z492,Z492⟩,⟨(R u93 Z1536 93),(R Z6780 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R Z7677 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3732⟩,⟨⟨Z796,Z6202,Z796,Z796⟩,⟨(R u44 Z1833 44),Z6955,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2781 u120 120),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1145,Z6370,Z1145,Z1145⟩,⟨(R (R Z2078 u72 72) u103 103),Z7334,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u124 Z3032 124),Z4915⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5063 u15 15) u79 79),Z35,Z35⟩,⟨Z1193,Z6430,Z1193,Z1193⟩,⟨Z2180,(R Z7396 u64 64),Z2180,Z2180⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z267,Z5464,Z267,Z267⟩,⟨(R u92 Z1451 92),Z6658,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2338 45),Z7536,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R Z537 u15 15),Z6054,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u92 Z1650 92),Z6812,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2579 49),Z7782,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3852⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6254,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1869 u108 108),Z7158,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u56 Z2843 56),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5126,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z6472,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2232,(R Z7432 u80 80),Z2232,Z2232⟩,(R Z3235 u64 64)⟩,⟨⟨Z300,Z5723,Z300,Z300⟩,⟨(R u93 Z1491 93),Z6694,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z7562,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3575⟩,⟨⟨Z570,Z6114,Z570,Z570⟩,⟨(R Z1760 u97 97),Z6843,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2626,(R Z7814 u64 64),Z2626,Z2626⟩,Z3881⟩,⟨⟨(R u93 Z1082 93),(R Z6294 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,Z7215,Z1954,Z1954⟩,(R u113 Z2934 113),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5233 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1325,Z6548,Z1325,Z1325⟩,⟨(R u44 Z2257 44),(R Z7481 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u124 Z3309 124)⟩,⟨⟨Z460,Z5968,Z460,Z460⟩,⟨(R u29 Z1507 29),(R Z6764 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),Z7643,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3647⟩,⟨⟨Z671,Z6162,Z671,Z671⟩,⟨Z1818,(R Z6873 u64 64),Z1818,Z1818⟩,Z2742,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z1132,(R Z6338 u80 80),Z1132,Z1132⟩,⟨(R u39 Z1987 39),Z7308,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2997,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z5271 u15 15) u79 79),Z182,Z182⟩,⟨(R u92 Z1388 92),Z6586,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2320 109),Z7504,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3355⟩,⟨⟨Z500,Z6008,Z500,Z500⟩,⟨(R u29 Z1566 29),(R Z6785 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z7733,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩,⟨⟨(R u20 Z894 20),Z6214,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,(R Z7026 u64 64),Z1837,Z1837⟩,Z2785,(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1154,Z6382,Z1154,Z1154⟩,⟨Z2083,Z7360,Z2083,Z2083⟩,Z3044,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5068 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1198,Z6438,Z1198,Z1198⟩,⟨(R Z2185 u108 108),(R Z7402 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z281,Z5488,Z281,Z281⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6666,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2358 109),Z7541,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3489⟩,⟨⟨Z554,Z6070,Z554,Z554⟩,⟨(R Z1734 u33 33),(R Z6817 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2590 49),Z7788,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3857⟩,⟨⟨(R u20 Z993 20),Z6270,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1906 109),Z7184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2850 56),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5210 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6480,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2238 u108 108),(R Z7451 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3259⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5768,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),(R Z6708 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z7573,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3617⟩,⟨⟨(R u44 Z578 44),Z6132,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1765,Z6848,Z1765,Z1765⟩,⟨(R u124 Z2668 124),(R Z7839 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3886⟩,⟨⟨Z1107,(R Z6302 u80 80),Z1107,Z1107⟩,⟨Z1962,Z7278,Z1962,Z1962⟩,(R Z2967 u60 60),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5238 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1335 92),Z6556,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7486 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3319⟩,⟨⟨Z475,Z5976,Z475,Z475⟩,⟨(R u93 Z1528 93),Z6769,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z7658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R Z718 u80 80),(R Z6176 u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u44 Z1823 44),(R Z6880 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2754,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1136,Z6350,Z1136,Z1136⟩,⟨(R u39 Z2032 39),Z7316,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z3022 u60 60),(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5283 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1392 92),(R Z6598 u64 64),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2324 109),Z7509,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩,⟨⟨Z504,Z6016,Z504,Z504⟩,⟨(R u93 Z1590 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z7739,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6224,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1848,(R Z7068 u80 80),Z1848,Z1848⟩,(R u56 (R u39 Z2795 39) 56),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1175,(R Z6398 u64 64),Z1175,Z1175⟩,⟨(R u109 Z2116 109),Z7365,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R u92 Z3082 92) 124),(R (R Z4935 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24468 ok24468)
