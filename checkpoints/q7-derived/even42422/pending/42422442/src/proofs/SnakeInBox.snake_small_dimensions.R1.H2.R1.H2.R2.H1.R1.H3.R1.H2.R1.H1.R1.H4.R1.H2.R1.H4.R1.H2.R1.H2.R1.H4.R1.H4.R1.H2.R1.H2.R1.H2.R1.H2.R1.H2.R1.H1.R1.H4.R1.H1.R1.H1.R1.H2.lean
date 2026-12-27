import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 1130534357481406472) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 135253218738246) (lf 6912794663) (lf 6912794663))) (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (node (lf 105564794618000) (lf 12080513076) (lf 105564794618000) (lf 105564794618000)) (node (lf 8707854109071898083468) (lf 828752501791981604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 8707908152260916215888) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745353871) (lf 819750800632234030) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 78074452492296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9335178535360133824700)) (node (node (lf 1253401) (lf 783705507516235792) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8265060175009817395246) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 127552879132686) (lf 1843423) (lf 1843423)) (lf 3375405))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 1134990677303492632) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 140754333827084) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161833) (lf 135256305746036) (lf 7584161833) (lf 7584161833))) (node (node (lf 900799099506311300) (lf 15033720928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 117661166649416) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074081079438) (lf 1130534359494672422) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16577880275)) (node (node (lf 14026940553) (lf 112163273179212) (lf 14026940553) (lf 14026940553)) (node (lf 35737953542169) (lf 1008905279020367912) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761433) (lf 6789140484234552836104) (lf 1761433) (lf 1761433)) (lf 3219847)) (node (node (lf 1302683) (lf 94568200896536) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 1008905280094470196) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 90170020102166) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 12214255656) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 16845553686) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 9076843009546522525732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 900827138461597726) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 900806791724859422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 936856485035114564) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974951)) (node (node (lf 12147925125) (lf 94567664025616) (lf 12147925125) (lf 12147925125)) (node (lf 864792845495992472) (lf 112157702848552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 8707908112678497615880) (lf 1810643) (lf 1810643)) (lf 3293453)) (node (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 8265060184905422045248) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 108862657576996) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 900803493190197272) (lf 4764852231) (lf 4764852231)) (node (lf 11745452175) (lf 11543642156) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 13959913552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 9076734934150581715000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750411) (lf 112163272884264) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107957911) (lf 8264952079822667284510) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 140754334384208) (lf 1990867) (lf 1990867)) (lf 206716105818216)) (node (node (lf 87421443301511) (lf 783705503087001616) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 17181016076) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 8412526040113556504708) (lf 7084333434206809341976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 1130484879457419272) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241445) (lf 108863999754296) (lf 15638241445) (lf 15638241445)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 864774698855563288) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 140754333794312) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 130855843250256) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 12885450816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 16040730823) (lf 1071946881670430756) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 9076897076931306881104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898509) (lf 878301994975412276) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 82472499068936) (lf 14430134471) (lf 14430134471)) (lf 210014103650366)) (node (node (lf 31337759285257) (lf 8264961079325340647440) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 9298122879135705120814) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 8707908115977032499214) (lf 1826975) (lf 1826975)) (lf 3408175))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1130533258372415502) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 7231871364596804927524) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 917571) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 117661435084876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (lf 68727329415221)) (node (node (lf 3422740499) (lf 138551552344176) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 1008906378532012072) (lf 3825639449) (lf 3825639449)) (node (lf 1843353) (lf 6789149491433807593480) (lf 1843353) (lf 1843353)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 105563317338136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 7896071254737473241142) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 129752439291926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 15906218125) (lf 14362001448) (lf 15906218125) (lf 15906218125)) (node (lf 12175328511995280900106) (lf 1107970730551590934) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722662989) (lf 8560118003799113007142) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552868493) (lf 107212987826206) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 1130537660042870852) (lf 15101206733) (lf 15101206733)) (lf 7986896951)) (node (node (lf 47830433718291) (lf 105562780467216) (lf 47830433718291) (lf 47830433718291)) (node (lf 516157) (lf 123152819290152) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1153051256106614792) (lf 1827027) (lf 1827027)) (lf 3326223)) (node (node (lf 29140078370853) (lf 810731499300388888) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559289) (lf 1135012667536048192) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 130852890460196) (lf 7315726437) (lf 7315726437)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 105564793733166) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 15838961772) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 1153049060304551992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448981879765196806) (lf 13087146024) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802505339063) (lf 8264961087021922041886) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728661) (lf 1130538761970434152) (lf 1728661) (lf 1728661)) (lf 206715971502136)) (node (node (lf 118209782161559) (lf 79172353720336) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 8265105209906579554348) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 8560027917512914272268) (lf 16980386013) (lf 16980386013)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 783709905562746904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 738675560167014408) (lf 13758963909) (lf 13758963909)) (node (lf 16443547845) (lf 130854232637496) (lf 16443547845) (lf 16443547845)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 900803495874592792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453641) (lf 1130504670935449612) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 130857453863016) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209028) (lf 13423370312) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 828753601303609382) (lf 16040681671) (lf 16040681671)) (node (lf 13577312605488510992464) (lf 1153052362060709992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080250851336) (lf 100066497790006) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 94565516541992) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 107761266884616) (lf 16577650887) (lf 16577650887)) (lf 17249042624)) (node (node (lf 101715094462601) (lf 8265060158517142978576) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 7084369478396991160372) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 129752305074196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 112160789856286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512009) (lf 1130504671472320532) (lf 13490512009) (lf 13490512009)) (node (lf 15638249672) (lf 1153012775078117412) (lf 15638249672) (lf 15638249672))) (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 123159664394326) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 1130531062167699512) (lf 62128917192781) (lf 62128917192781)) (lf 139104664576181)) (node (node (lf 7748434236364146507923) (lf 6420151563962208682000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 1008911876090232872) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 8560117987306438590472) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 123155503644696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8560027923010472411158) (lf 1876163) (lf 1876163)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 963877532305375248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049810471) (lf 95669054717996) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 11141341222) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 9076734924254977064998) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046280383705464964) (lf 95668450738216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 1130533262130511942) (lf 15101206673) (lf 15101206673)) (lf 135805928259766)) (node (node (lf 47832447000599) (lf 123154966773776) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 7527055302971760164908) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 91268860657676) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 918817891967893528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 9298122895628379537484) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 101166210285606) (lf 7315693637) (lf 7315693637)) (lf 3244369))) (node (node (node (lf 10134610055) (lf 1597480) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 16375832692) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 8707800059272789360708) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671497359) (lf 900827139401121836) (lf 10671497359) (lf 10671497359)) (node (lf 100617327796375) (lf 864777997390446622) (lf 100617327796375) (lf 100617327796375)) (node (lf 2007237) (lf 140754334613612) (lf 2007237) (lf 2007237)) (lf 2072701)) (node (node (lf 118208171532423) (lf 7379472327789397770256) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 82472901722126) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 819750800901554310) (lf 7379508360984463310872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 114362363281476) (lf 7449944167) (lf 7449944167)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 3020251147) (lf 8265105198911463276568) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 1130517865075179532) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 135255768875116) (lf 7584161895) (lf 7584161895))) (node (node (lf 110511187370117) (lf 14362001443) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 1044926383417786406) (lf 16040648847) (lf 16040648847)) (lf 1657386792527921232)) (node (node (lf 14026940559) (lf 963880277192015939) (lf 14026940559) (lf 14026940559)) (node (lf 31339772715033) (lf 1135002771930857512) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 129751499767816) (lf 135804116066455) (lf 135804116066455)) (lf 141304157438144)) (node (node (lf 12416393365) (lf 9298167898639304491024) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 8560027921910960783380) (lf 17248821471) (lf 17248821471)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 138549069316126) (lf 11611234445) (lf 11611234445)) (node (lf 13490495625) (lf 1130537656821645332) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 1153022670682914852) (lf 15906726091) (lf 15906726091))) (node (node (lf 42332338626565) (lf 783715955963707422) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 1130537659237564472) (lf 53331750363153) (lf 53331750363153)) (lf 16980549813)) (node (node (lf 99516071190675) (lf 8264825971336519286800) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 109958679560232) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 1153029265873731592) (lf 778315) (lf 778315)) (lf 3293449)) (node (node (lf 319523) (lf 6641539518842936737816) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 1008906379606097974) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1153056754604359702) (lf 1892547) (lf 1892547)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 109962706092076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 13154607172) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1153056755678101542) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 109962102112296) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 1130533262801600592) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986913385)) (node (node (lf 84023517546404981246148614) (lf 6346391609265000529936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 127552744914956) (lf 1663131) (lf 1663131)) (lf 3293463)) (node (node (lf 810742502000967812) (lf 7084324427007554584600) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (node (lf 12953428113) (lf 109963242962996) (lf 12953428113) (lf 12953428113)) (node (lf 8707854109071898132676) (lf 2097307) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 8707800060372300988486) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 107213927350316) (lf 11745222795) (lf 11745222795)) (node (lf 135802505322663) (lf 7896125284738862252062) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269451923604) (lf 140754334695542) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 141304224719085)) (node (node (lf 7896026205551489900690) (lf 9297933711458680799248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 91268994875406) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 8486322024707295297670) (lf 810731503327019032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 1130517864806744072) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 17181474884) (lf 7449927751) (lf 7449927751)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 7527136356769936703512) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1130537656016338952) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 17181491270) (lf 16040927463) (lf 16040927463))) (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (node (lf 12886327440) (lf 138550545711156) (lf 12886327440) (lf 12886327440)) (node (lf 14027415751) (lf 1130504672546062372) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 9076843033735778336848) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 918829992434565166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076626847213796245654) (lf 963857189192777758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 8707502788712033533960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 210014640652382)) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 918829989012013102) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 135249460641806) (lf 15101321375) (lf 15101321375)) (lf 3391789))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 10603528222) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 10403037198) (lf 13490512069) (lf 13490512069)) (node (lf 62129453998121) (lf 17181868148) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803497552822404) (lf 15033172035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864341) (lf 123158724870216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159822) (lf 1130537658029604902) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9224480056519836713138)) (node (node (lf 936828446616682632) (lf 1135019267223158860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 900819985864507432) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 8560027915313891016712) (lf 15101255881) (lf 15101255881)) (lf 3227907)) (node (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 9298167918430513791028) (lf 516127) (lf 516127)) (node (lf 843877) (lf 101165136543766) (lf 843877) (lf 843877)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 12885426216) (lf 15906218149) (lf 15906218149)) (node (lf 15638012041) (lf 1130511268676403222) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1153049058962374692) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 918841536971112478) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 1008893184392364062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 1130517868833275972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 974935)) (node (node (lf 810731505810817156) (lf 95667175669776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857240) (lf 1135019264605519912) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 1153049057083326472) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 1400995) (lf 711652311524687896) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 8265105220901695832128) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 114360215797796) (lf 1990851) (lf 1990851)) (lf 3424585))) (node (node (node (lf 2617434119) (lf 900827138058944536) (lf 2617434119) (lf 2617434119)) (node (lf 16040452267) (lf 138550008840236) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 16846028880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 1153035866164822072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961376916589078724614) (lf 117660831105064) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135802102669491) (lf 810734801861902366) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 1130533264412213352) (lf 1728659) (lf 1728659)) (lf 1693418338862825528)) (node (node (lf 100615985504407) (lf 900799095143464976) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 6125057699778824273932) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 1368103) (lf 7527055291976643887128) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1130485978969063432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 114361557975096) (lf 16443613413) (lf 16443613413)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 9298023787849274884120) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 135253889826896) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 13087801408) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557187603) (lf 117659958689846) (lf 3557187603) (lf 3557187603)) (node (lf 14027382927) (lf 1130534359360454692) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946257) (lf 8781713156148537688168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 864790095440904244) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 1134993975838375966) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 90169080578056) (lf 14430134423) (lf 14430134423)) (lf 1720439936224313406)) (node (node (lf 10330428896601853558792) (lf 819734304535265296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058221) (lf 1008901981559586862) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297)) (lf 3457327))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 10403086356) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249700) (lf 7305658340891777351716) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722763) (lf 1597552) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1130512370469748792) (lf 53331750395977) (lf 53331750395977)) (lf 8389566517)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 100063074762792) (lf 35737953443865) (lf 35737953443865)) (node (lf 1646745) (lf 8560036922513145774088) (lf 1646745) (lf 1646745)) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 135249997512726) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 15033172008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 1130538756467507222) (lf 1679563) (lf 1679563)) (node (lf 62129722662957) (lf 8707691956389057855526) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112711552835717) (lf 1135014319085289502) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 1130538759554515012) (lf 14027432081) (lf 14027432081)) (lf 7986667575)) (node (node (lf 17044108140551) (lf 109960827043856) (lf 17044108140551) (lf 17044108140551)) (node (lf 499763) (lf 1135030259721961512) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 78074720927756) (lf 1827019) (lf 1827019)) (lf 3457297)) (node (node (lf 29140078338053) (lf 819738698689347608) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151800) (lf 918844282663174216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 109962840309806) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 16846258284) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1153051259327840312) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 138551552344104) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 7379562407478526738462) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443400389) (lf 140754334580840) (lf 16443400389) (lf 16443400389)) (lf 2072827)) (node (node (lf 100615985488019) (lf 1134986279256391696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 1008900882047959084) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 9076626823570268815372) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 9297942723055982067736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 135252279214136) (lf 16443547813) (lf 16443547813)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 7896125281440327368728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 882790748511567884) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 135255500439656) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 13691543628) (lf 84122371432583) (lf 84122371432583)) (node (lf 16308936883) (lf 109964048269376) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 1130504672680280102) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171752) (lf 1153056760107286632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225023080250834952) (lf 1135007172595253302) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558569) (lf 1135001672419213352) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430036119) (lf 108860778528776) (lf 14430036119) (lf 14430036119)) (lf 141304157438144)) (node (node (lf 10268893321) (lf 918813496337596432) (lf 10268893321) (lf 10268893321)) (node (lf 4362592303) (lf 8264961099116549947444) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818512) (lf 135249863294996) (lf 193520556818512) (lf 193520556818512)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 117658348077086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 1130517865612050452) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638233288) (lf 8560118002699601379364) (lf 15638233288) (lf 15638233288))) (node (node (lf 13624500363) (lf 89620801191966) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 14362214486) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 1130533261190987832) (lf 53331750395921) (lf 53331750395921)) (lf 16443662517)) (node (node (lf 1220629) (lf 7084234350616960499728) (lf 1220629) (lf 1220629)) (node (lf 94298575369917379513745432) (lf 918844280247222312) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761939) (lf 8707691939896383438856) (lf 761939) (lf 761939)) (lf 3383707)) (node (node (lf 999903581552459918) (lf 10201464856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 9076536757075279380502) (lf 1876131) (lf 1876131)) (lf 3227973))) (node (node (node (lf 1105927) (lf 107212048302096) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 16845684774) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 8707908129171172032550) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891648401546) (lf 107214061027368) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 774706004842872862) (lf 65424767508503) (lf 65424767508503)) (node (lf 114912724066449) (lf 1130534361642156102) (lf 114912724066449) (lf 114912724066449)) (lf 135805928128694)) (node (node (lf 47832447049751) (lf 9664593936) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 8264925065921484406828) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403)) (lf 3162391)) (node (node (lf 88255274414894044026257412) (lf 963853888912687128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1008918474234003532) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 108862791794726) (lf 7315693605) (lf 7315693605)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 11677859886) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629957) (lf 16846323828) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 9076734940747651481668) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 918828892922937388) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 9298023791147809767454) (lf 135801968418983) (lf 135801968418983)) (node (lf 1613973) (lf 1130538762373087342) (lf 1613973) (lf 1613973)) (lf 1711436585663037500)) (node (node (lf 118209782210711) (lf 7527046280379342618640) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 7896026214343152943150) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 6789077437138304417806) (lf 6510338135) (lf 6510338135)) (lf 3211559)) (node (node (lf 1035927981531652258) (lf 7527082313574408159256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 1130504670667014152) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 963853890657894424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1130531059214909452) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 17181802604) (lf 7047274537) (lf 7047274537))) (node (node (lf 110511187435657) (lf 14362632278) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 12885819456) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845455) (lf 1130531060959739942) (lf 16040845455) (lf 16040845455)) (lf 7986913395)) (node (node (lf 9731940489) (lf 109964249923656) (lf 9731940489) (lf 9731940489)) (node (lf 3825655849) (lf 819754091852234792) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 135249057988616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 12416393353) (lf 1134986279256981520) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 918833287546896436) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 8707800032884510294036) (lf 15101305041) (lf 15101305041)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 11543085096) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 1130538756333289492) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 7305793448880598712356) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 878300893987373086) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 16912449648) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843385361) (lf 1130538758749208632) (lf 62127843385361) (lf 62127843385361)) (lf 1135041812513980596)) (node (node (lf 12147925139) (lf 684626315713904656) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703129) (lf 1135017065582231592) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1153030365385375752) (lf 778267) (lf 778267)) (lf 3326217)) (node (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 9298167919530025418806) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 810737553325326360) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 112161729380396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 16845930564) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 9076680890955053170744) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17043571204107) (lf 109955995164712) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855654) (lf 8264925058224903012382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 1130534362313244752) (lf 1728595) (lf 1728595)) (lf 7986913337)) (node (node (lf 84023517546408279848181766) (lf 7084261372214724771856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 129751768203276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 1026919682631049378) (lf 7527046284777389129752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 1135030259722092640) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 135251071254566) (lf 15906709733) (lf 15906709733)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 105564794618000) (lf 112162266251316) (lf 105564794618000) (lf 105564794618000)) (node (lf 8117504253868195217548) (lf 2097403) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 9076734941847163109446) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96217938911367) (lf 1135001675037114412) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 8265060166213724373022) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (lf 9445872513900345131196)) (node (node (lf 7896026202252887867526) (lf 7084333429808762830864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 864786793483468846) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 101164599672846) (lf 6376054815) (lf 6376054815)) (lf 3375401)) (node (node (lf 31338833174565) (lf 7084369463003828371480) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 1044920334828765192) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 114362497499206) (lf 7449927719) (lf 7449927719)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 7896071238244798824472) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1130538755527983112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 127557308317776) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926016521) (lf 12885426211) (lf 40134926016521) (lf 40134926016521)) (node (lf 12886311056) (lf 105565330604086) (lf 12886311056) (lf 12886311056)) (node (lf 14027415695) (lf 1044925283906158628) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 8781713142954398154832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 95668451278894) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9298122870339612098590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 81372987424776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 210014640652350)) (node (node (lf 31337759301653) (lf 8264952072126085890064) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 9298077843139431333934) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 17181032462) (lf 1827031) (lf 1827031)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 16845488142) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 17181884534) (lf 7047028777) (lf 7047028777))) (node (node (lf 900803498022609030) (lf 15033983072) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987297813) (lf 13422690376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065127054) (lf 1130538757541249062) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2007157)) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 918834384642424872) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101255833) (lf 8707601867903835865096) (lf 15101255833) (lf 15101255833)) (lf 3293443)) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 1135006070466281524) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 108861718052886) (lf 827427) (lf 827427)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 13422362664) (lf 12684992653) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 1130512368188047382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 1153051257985663012) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743109) (lf 963877533244899358) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 86868935114782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078722576) (lf 1130531062973005892) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974903)) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 1008923970718318632) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 8781713103371979554824) (lf 2056413) (lf 2056413)) (lf 3211535)) (node (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 1008911877164236864) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 127554355527716) (lf 1990819) (lf 1990819)) (lf 3457353))) (node (node (node (lf 4764917767) (lf 1008913529116033048) (lf 4764917767) (lf 4764917767)) (node (lf 12819226791) (lf 98967723868206) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 15570526312) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 8707908139066776682552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448974183116652550) (lf 123158389325864) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015777091751) (lf 7084369466302363254814) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (lf 206716105818168)) (node (node (lf 118208171548823) (lf 918813493921382416) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 8265042159511796252716) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 7231862344203410636812) (lf 1843421) (lf 1843421)) (lf 3490079)) (node (node (lf 30239724216359) (lf 7895990173451506008088) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 10402988040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 127555697705016) (lf 15906676933) (lf 15906676933)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 7527172385566955733016) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 10403020812) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 17181573200) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 13423108168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031301390908245950482) (lf 123157516910646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040845521) (lf 1130537657895387172) (lf 16040845521) (lf 16040845521)) (node (lf 62129856913489) (lf 9003074085033454960744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 918828887084204072) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 91268592222216) (lf 14967038151) (lf 14967038151)) (lf 141304224555201)) (node (node (lf 1261038683667218440) (lf 7527172381168909221904) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980091061) (lf 9298167915131978907694) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 90169885884436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 105563719991326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 16845537300) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 8560036937906308562980) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 13691125836) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 1130517868027969592) (lf 62127843418185) (lf 62127843418185)) (lf 68727329300533)) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 1135007169977434152) (lf 4362543145) (lf 4362543145)) (node (lf 15101141145) (lf 8707610875103090622472) (lf 15101141145) (lf 15101141145)) (lf 3449251)) (node (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 864791191529979958) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 17181098006) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 900827137522073616) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 917544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 11007123492) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1153022670817132582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774698310208405636) (lf 94568939094056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 7527046288075924013086) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 1130517868967493702) (lf 15101206729) (lf 15101206729)) (lf 135805189939383)) (node (node (lf 30238650343447) (lf 112159850332176) (lf 30238650343447) (lf 30238650343447)) (node (lf 499755) (lf 138546787516456) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 6051198665889813790732) (lf 2056415) (lf 2056415)) (lf 3522833)) (node (node (lf 55528894341157) (lf 864774695634141208) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1008916275210747976) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 135250937036836) (lf 7047258181) (lf 7047258181)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 327715) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 112161863598126) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 15973179502) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 1153056756886061112) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956871) (lf 819749701120606252) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 7896071241543333707806) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810629) (lf 1130534364192292972) (lf 1810629) (lf 1810629)) (lf 2056435)) (node (node (lf 118208171532435) (lf 6420241635954756255760) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 9298167914032467279916) (lf 1466523) (lf 1466523)) (node (lf 2072797) (lf 8707800028486463782924) (lf 2072797) (lf 2072797)) (lf 3309861)) (node (node (lf 88859811120685952352403462) (lf 6715425574329711493144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 747682759421771784) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 17181376568) (lf 15369543845) (lf 15369543845)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8265060162915189489688) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130512367516958732) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 17181769832) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 13690830915) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 1130511269750145062) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662171728) (lf 1153055660864077932) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956877) (lf 900827140743299136) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 900815587817930792) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650839) (lf 114358336749576) (lf 16577650839) (lf 16577650839)) (lf 141304157438144)) (node (node (lf 12416393367) (lf 9298077826646756917264) (lf 12416393367) (lf 12416393367)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802128) (lf 17181081620) (lf 193520556802128) (lf 193520556802128)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 123155906297886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399365) (lf 1130531059751780372) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 8707691955289546227748) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 107212987236382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 1071957876786708536) (lf 62127843418129) (lf 62127843418129)) (lf 16980549861)) (node (node (lf 1243006692703223812) (lf 7379382255796850196496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288719541) (lf 963880277192015912) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 138548666662936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8265105215404137693238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 8707800033984021921814) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 100067101294636) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 12349300792) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1153049059096592422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 100066497314856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258023) (lf 9297933719155262193694) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085556881) (lf 140754334302278) (lf 123709085556881) (lf 123709085556881)) (lf 1112522164304265398)) (node (node (lf 84022336846697872777953286) (lf 138548129792016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 783720900679024684) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 107761535320076) (lf 1728667) (lf 1728667)) (lf 3211543)) (node (node (lf 99517413499013) (lf 1008889885857480728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9298167931624653324364) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 114360350015526) (lf 7852564549) (lf 7852564549)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 13087637548) (lf 13355835527) (lf 13355835527)) (node (lf 11745468561) (lf 138550143057966) (lf 11745468561) (lf 11745468561)) (node (lf 121509793800333) (lf 16510050422) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211051) (lf 1153049061109858372) (lf 7584211051) (lf 7584211051))) (node (node (lf 96217938911371) (lf 918841537910636588) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418967) (lf 7896107270340352737310) (lf 135801968418967) (lf 135801968418967)) (node (lf 2007189) (lf 1130538762775740532) (lf 2007189) (lf 2007189)) (lf 1711436585662906428)) (node (node (lf 6715326495144419672198) (lf 8264916043329066860560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 8559964868217642598414) (lf 794719) (lf 794719)) (lf 3260711)) (node (node (lf 1035923583015338118) (lf 7896017195049270280216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 1130511267736879112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 129755526299716) (lf 7047274535) (lf 7047274535)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1008889886931681304) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 1130533258238197772) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584161893) (lf 135255903092846) (lf 7584161893) (lf 7584161893))) (node (node (lf 684626317392527492) (lf 14362001475) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987412517) (lf 138551351017536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159878) (lf 1130533259983028262) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 7986896979)) (node (node (lf 114908697043081) (lf 1135017070347386952) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655833) (lf 864790088797028392) (lf 3825655833) (lf 3825655833)) (node (lf 1843415) (lf 17180983304) (lf 1843415) (lf 1843415)) (lf 3187075)) (node (node (lf 828746454143238280) (lf 86871619387416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 9298077846437966217268) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 8707908119275567382548) (lf 17248821469) (lf 17248821469)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 11677319208) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077641) (lf 10066550806) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 8560181053094384680996) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 900806791724818462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859460757) (lf 774706000279437342) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192721) (lf 891820483057057819) (lf 62128917192721) (lf 62128917192721)) (lf 2023543)) (node (node (lf 99516071190661) (lf 86871082516496) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 963882476215304232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 8707800026287440527368) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195149)) (node (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 8265042170506912530496) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 101166076067876) (lf 1990891) (lf 1990891)) (lf 3227975))) (node (node (node (lf 1543626759) (lf 819744752580083736) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 117659287601196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 13288824902) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1153029269094957112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 109964249595944) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104730989123407855638) (lf 783713204097630238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12470512451469747699730) (lf 1130537660848177232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 7986815033)) (node (node (lf 87421443301523) (lf 8264852992934283558928) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 810742498443296812) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 130851279847436) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 1026915284114751620) (lf 8264916047727113371672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 17181229094) (lf 16443580645) (lf 16443580645)) (lf 3539287))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 12886327468) (lf 117659824472116) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132620) (lf 747687708499165220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 1153049061244076102) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480967) (lf 1135014320024813612) (lf 10671480967) (lf 10671480967)) (node (lf 7010591510958326464662) (lf 918821192918990878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1152998479547695112) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345000124)) (node (node (lf 7896026205551489900678) (lf 7527055287578597376016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 9298023799943902789678) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 108861181181966) (lf 778271) (lf 778271)) (lf 3457321)) (node (node (lf 22542605918217) (lf 7527091320773662916632) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 1130531058946473992) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 127556637229126) (lf 7986798663) (lf 7986798663)) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 8265006119719660945432) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 140747891343368) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 129756331606096) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926082057) (lf 12886237248) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 14966988999) (lf 1130533259848810532) (lf 14966988999) (lf 14966988999)) (node (lf 131407344877742) (lf 9003074071839315427408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1008893185466564638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 8707529810309797806088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640521278)) (node (node (lf 31337759301641) (lf 810727105280507920) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 8707800029585975410702) (lf 14967038111) (lf 14967038111)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 95668115193886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 1130531059349127182) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 6789149506826970382372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900803498022609028) (lf 1335408) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93089501971846011145191444) (lf 138551887888456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978770662473870) (lf 140754334040102) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8389566579)) (node (node (lf 1543675923) (lf 138549404860528) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 963870381587218472) (lf 3825639465) (lf 3825639465)) (node (lf 1843401) (lf 1153011673687425032) (lf 1843401) (lf 1843401)) (lf 3326211)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 7527136373262611120182) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 114359276273686) (lf 843843) (lf 843843)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (node (lf 15906349229) (lf 13690830888) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 1130517865746268182) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 1153056755543883812) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112709673787525) (lf 1008913529518686238) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002839869819446395028) (lf 1134993975837786142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 1130533261996294212) (lf 14027432137) (lf 14027432137)) (lf 7986667575)) (node (node (lf 17044108140563) (lf 100065222246416) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532881048) (lf 117655261069352) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 9003074032256896827400) (lf 1810587) (lf 1810587)) (lf 3244303)) (node (node (lf 1351717) (lf 783709901133512728) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 9298167925027583557696) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 100067235512366) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 16846225512) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598604) (lf 9076843020541638803512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961448981879765196810) (lf 10939662376) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015777091735) (lf 7527091324072197799966) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728709) (lf 1130537662458789992) (lf 1728709) (lf 1728709)) (lf 206716105719864)) (node (node (lf 100615582834823) (lf 1008885487810969616) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 8265060173910305767468) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 7305649320498383061004) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 88858040197222780681601030) (lf 8264925054926368129048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 16845438984) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 129754720993336) (lf 15906676901) (lf 15906676901)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440740) (lf 8265042148516679974936) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 16845471756) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 129757942218856) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 13422362691) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282405043) (lf 12214730806) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 140754334023716) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 1153051262549065832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851340) (lf 1008913531129298998) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772813337) (lf 1008900880973791272) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038103) (lf 101164197019656) (lf 14967038103) (lf 14967038103)) (lf 17249042656)) (node (node (lf 1261038683667202056) (lf 900799097828081680) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16980091053) (lf 1135002771931398190) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818524) (lf 101165002326036) (lf 193520556818524) (lf 193520556818524)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 109961766567966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012103) (lf 1130493676355878932) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 8707610890496253411364) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 1044936279022436408) (lf 44535388905489) (lf 44535388905489)) (lf 16980549875)) (node (node (lf 14161207443) (lf 684626310882066448) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 918839882200645672) (lf 4362543129) (lf 4362543129)) (node (lf 123159665246360) (lf 1153012773199069192) (lf 123159665246360) (lf 123159665246360)) (lf 3482023)) (node (node (lf 999886538786652302) (lf 117657945423896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 7527172402059630149686) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 6789140491931134230550) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 918841536031588368) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 16912449576) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 16845668388) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 8707800042780114944038) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918813498284261508) (lf 107213926793256) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772698647) (lf 7895981169550786134046) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 1130531063107223622) (lf 14027399313) (lf 14027399313)) (lf 135805928259798)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (node (lf 499739) (lf 7084333445201925619756) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971)) (lf 3178773)) (node (node (lf 88255274378863047984037892) (lf 900803493189976088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 963882477960216652) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 17181212708) (lf 7047258149) (lf 7047258149)) (lf 3211601))) (node (node (node (lf 13355786375) (lf 1335336) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 16846274670) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 1153030369411907652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938927759) (lf 878301994438541356) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669463) (lf 8265006123018195828766) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810581) (lf 1130537662727225452) (lf 1810581) (lf 1810581)) (lf 2056427)) (node (node (lf 100615985488007) (lf 6715389541134645952528) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1153052355886694412) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 100617059360903) (lf 7084360455804573614104) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1130494775062216712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 918817894384107544) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 936833944040112140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 13691805772) (lf 84122371432581) (lf 84122371432581)) (node (lf 8929043885775664726162) (lf 117660629778496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 1130512369261789222) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662138960) (lf 1153056760509939822) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 918844288233209928) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 1008901980485435432) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 127552476479496) (lf 118211661586583) (lf 118211661586583)) (lf 17248813248)) (node (node (lf 10268876937) (lf 1008885488885170192) (lf 10268876937) (lf 10268876937)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 7231862348601457147924) (lf 15101321425) (lf 15101321425)) (lf 3277113))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 10604118046) (lf 11611234469) (lf 11611234469)) (node (lf 15638012101) (lf 1130533258775068692) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 9076626836764408348708) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 774708756708950046) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 15033303136) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 1130534360702631992) (lf 62128917192777) (lf 62128917192777)) (lf 139104664461493)) (node (node (lf 10182836929063844724740) (lf 7526956208386795044880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 1008916274136809512) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 8707745983091911983112) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 303139) (lf 6420178589958019465240) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 963870383332311094) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1153051257046138902) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 10201096216) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 105564659515436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 16845832248) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 1153051258119880742) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828891648401540) (lf 107214597963816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085524113) (lf 1130531063778312272) (lf 123709085524113) (lf 123709085524113)) (lf 135805122822326)) (node (node (lf 84023517546408279848181778) (lf 711647908646338576) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 11584834534455200006170) (lf 7084360466799689891884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395)) (lf 3277079)) (node (node (lf 125906229502117) (lf 83570400231448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1008923971792142422) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 11678277678) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 105565196386356) (lf 12953444497) (lf 12953444497)) (node (lf 130305886822541) (lf 16846340214) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 1153051260133146692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671480971) (lf 94568939651116) (lf 10671480971) (lf 10671480971)) (node (lf 105015642742935) (lf 8265042151815214858270) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443482309) (lf 140754334679156) (lf 16443482309) (lf 16443482309)) (lf 1711436585126035516)) (node (node (lf 7895918115861830975622) (lf 774698308261478416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 7527136368864564609070) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 90169483231246) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 1035927981061849222) (lf 8264952076524132401176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 135253084520516) (lf 7986864231) (lf 7986864231)) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 9298167903037351002136) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 1130537656284774412) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7584161865) (lf 17181818990) (lf 7584161865) (lf 7584161865))) (node (node (lf 7379382255801213173892) (lf 14362894422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (node (lf 999913480043151502) (lf 1071947981182058534) (lf 999913480043151502) (lf 999913480043151502)) (lf 16577896691)) (node (node (lf 14026940557) (lf 112161125695564) (lf 14026940557) (lf 14026940557)) (node (lf 35737953542185) (lf 963869282075574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761481) (lf 6125057697579801018376) (lf 1761481) (lf 1761481)) (lf 3195139)) (node (node (lf 253979) (lf 10200875032) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8265105214304626065460) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 1153051256911921172) (lf 17248821457) (lf 17248821457)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 12080021544) (lf 12684992677) (lf 12684992677)) (node (lf 14027399305) (lf 10403102742) (lf 14027399305) (lf 14027399305)) (node (lf 15772246187) (lf 8707908128071660404772) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 900806791725080606) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 819741997224230942) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 1130512371275055172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 974963)) (node (node (lf 12147957909) (lf 9664004112) (lf 12147957909) (lf 12147957909)) (node (lf 105565532897460) (lf 1008918473160097832) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 1153035862943596552) (lf 1827037) (lf 1827037)) (lf 3244301)) (node (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 7896125303430559924288) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 107763145932836) (lf 1925315) (lf 1925315)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 864780748853870616) (lf 2617368583) (lf 2617368583)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 16845946950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1153030368606601272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 112155286634531) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 9297942726354516951070) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761491) (lf 1130538760359821392) (lf 1761491) (lf 1761491)) (lf 7852597305)) (node (node (lf 100615582834835) (lf 711647913478176784) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548443) (lf 9297969755648862617644) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 135249326424076) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 1026919682161262724) (lf 9297933715856727310360) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940561512800755778) (lf 1130481580922486792) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 107764488110136) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 13745036271621) (lf 13087703092) (lf 13745036271621) (lf 13745036271621)) (node (lf 11678351504) (lf 123157382692916) (lf 11678351504) (lf 11678351504)) (node (lf 8707854107422429315212) (lf 1130494776941264932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 1153051260267364422) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 819750793317302307) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 9298077834343338311710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 5534662808028219293704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9445872513899808129212)) (node (node (lf 7896026205551422750854) (lf 8264925050528321617936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 7896125293534955274286) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 114358739402766) (lf 15101321431) (lf 15101321431)) (lf 3244331)) (node (node (lf 57727112241189) (lf 7896026202248525037592) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1130533257969762312) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 129755660517446) (lf 7986798631) (lf 7986798631)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p27629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee631a865885d30b8c17482389f6f049c0ac4f938c0e0f5c2178f929f6b099c78b44778b7216ec013447588ee0fba235c47508d6156a2fcc5f907e93ece130823b0162089a17cc2f305f20dd23fac8270fea16a279ec6f91e793ec60e081f6884b181c21280918bbe18ba047c7bb1eb50006047800101213ebe17681f69f570f347d54fad844a0dd27a8cf510f613eae01883e49f5318243154fa7837218040f54f198c123c627d2c79f0f823d6a7d1c19b0149091626f851a8473091411c83749f433bbc3dd471d8e3a1eba415c60b1056143e2de86868a17143c285855a9f3f3cdc3ff4f9d879a17541f243f78bfa13f41fb4f9b811a1ce63f187389f33064c03580a2860b1844037840486070c0c1b183049f2f17743174f21836e3c827cac17b02f2003c078809e8e8f20643a34f938a2610127c8c00f001605d27c7c00b02ed3e360dc820103d23d4c046475782b21dd4165c80d0ead0b1e165835b058d3bb603d8eec972f16042d04b579f1a2e5c1c18b569f1b0df41bc837b16bd05f601f809d002a03420bcc17d002e05e27c5cf8b1f1a37141038de49f1b082c1068dbc9f17345c68782091a15388e7118dcf054a36527c4c1bf009207627c3c3950aee14d27c2c331065a27ba338c44b093d19b633885ad0cd91e1640b87849f0717b40f04f81815603327bfc0f7004d3df617482e306e935b605d8d6c9ef70eac17e4f79825605da7bbc5ab1eeb16b43434f738a9a127a75aceb504b53dc605d8aaa9edf179476f4f6d8e3a1ffa0e7c1b7006a08ac0e74f6b8b0a156a7b4c0ab01a11b5e37587128da71b4c2db86d69d9f0684767855a9ecf14fc2a1849c8f3b21041ab87ad0f393d9616e8f6390761e56410879483670ebc0d94f61874e1a1a3dcc1c3043e009a1e0c3c10e2d1c7638e87b907e93d7e27086a29ebb00642e34f5b8c020fd61e783f484d709ac3434f59851e0dd27abc2c9068d3d560e0860f0b8d3d4e3b887348ed71dac7a8c8270e6d3d3e3b887fe9e9b139c2ad4f4b9e6e1f327a4c7b9104a1cd27a3c41b081e2fda61cccb9053e30e27a2c5c70dda1a842ad4f2b89e23caa7a1c4370c513d06301862a9e7f00243b488250e353b9e0db8ee703a53cf629387189e770e4c1da481f905e1b94396c72d103d3ce61be86f287c70f341f143f3879e0fca79bc8250f713cd62a3855908f53cce1688b229e6306dc0e74f2f80de127a795c5e30df219a479586669e5b01ec24f4f2b8df21c3c794c2491df50ab615683749e4f0f342e6841507c53c96225847a9e4713ac2ad4f21853e173c01c81d09e3f0874058810281af1ae437e40d381a6003406b4ebf875a3afa29ac5350b1d3c762b583e908f53c6e0cf839b029a06a2788c3931e213c3e35a86af0b8d3aa636187029bab0e0c32a86f69ba7164429ac3b908c71fb43f787a8836306840d8445f88be14d42314da78ac6193475446ff8a061f643b040a78ade1bfa052c0a700160292390c06b01491c7e00487210e3d119e057846701a136962c88d7d8e121dbe74e87e48ebb20843ae41f980ae016402d805500a61dbc6be8da51ba6099c0e08f171bfa07e43098e010dba378417581f083f33c5c6fe81c11e3207e46f082fb0dba38026b8c5cf039d1dbe086805700aa1dbc6d3848b1ae11dbe086805900aa014c3b78d7f1baa099c30a8f171dea3c6470282fb1bc61b74705476f80b201540298f0f0c2a1dba78cc1c11e311dbe1eb876e9e330bac0fb442b885618c227bc4eb09ee156a78bc1c10c1207d236ac2fb0da909be058826f02053c562b5847c9e270a3c17f4f1186fa0ee23cbc80d0f2d3c3e2458d789e1b0f540df804f004d3c2e2b5855a901320944044f098906121c28b855a9e0f17b402783ee8f6b1f8c3da4f05904e1daa36ac69f0da91dbe289842908091ca6394876e816b069405a4f0384ca097c1ba4f018176298277dc5670896132423d47318ece164439887f08ebf3bec3af4eff8c2607da77ec12d02e93bee41b87e49df3123c24c8dfa9def3ba42c841b38b12068408081b29deb070430a81f88e7f206439f4751901a1d42402c81910093bce2b3847a9de31bac37f4eef904e1ec2776c61503ed3bae40288190f651f5e41b87d68f0720b43c14ee99d4e1f9a3edc7ef0fb51f6639687d89dcf1ed43f1876c9dcb15bc23f4ee38f62209c4004ee18d560e0437a4edf8c6e19a241ac8150d2918ce30286288c6318c42d586329057182c3684733906a188439988110d2d1cae415864f0e56204c34c4815906a20dc408472f8e5e205276ece9d10513b6e183836b04e13b660e181c506e93b5e375838f0cca1c0276ac6210d2d3b4e0ff8dcc9da33b0c1da4ecf825e06c23c7c82d0f1d3b361ec83db0ab53b2e1478ec69d930df45534ec7843a0e2c1ba4ec586461aac1da86f31d873a9c3d14ec186aa0b7275fc1a102c606c275ec7690ee320943b84ebb877a0eea75cc7a107693ade42083b50f571cc43d547f38e3a1fcc2d44eb59d621c22759c25b1d6320f43c5c8170f153abe12d88110f0f20dc3c34ead8256009a755c1a103653aa634a86f710263a9e416882a9d4b067c1ca83b903563a8e3d08ea1906e1d7a74fc83f0ecb1fbc3b24e9d906e20d274dc3b9077b20d441b87a087770ef41a483ba8b2b067c2bb83950351164e2ca85310b253a6618a83910775) (q (ReplayFast.packedGroup 6 0x4012072d01d1b420174072886115ea22fc0a488bd0152353a430c05d1b8a36ec0a3814f1a9e36fc0dc891901524052072c05d10c236ec6a78dc9204602a4129874501c940164e78b35029e2b027e7c9cf166a05445914f4386b20c1a004c00901c90c1631883049b5f177c1f743059b863d0c03788211fbe10142d58dc31f9e024402283ef089640142514091860a02446d790110c6200fc80f811b2035407e0cd901ea05300ec7ce4f8d875a06b2182c06f060a20840cd8f8d1b7902be05780ce9c6f1b0c71b40919b860244814902b1b85406e03680a09b6318147e84daf9b86404480d819b205a36bc6d8819709423fd42a486031f2e13e26d8cd4f1b86406c808819b205a36bc6df84591b61405680a8fa69b63370c80984a11fea3c944c680931b7a37145998837040636ea6d7c06f060a208441283031b5e36f46e28db11b7522f607188bd001140b6814902b9b8210246df502980de20847e740098e8e002238ec0371f4e17cc38e502180da20da6d9c7d10f6536c61678203164536be6d88daf0dba36ca80dd0290bbe406c8105029833613c46e28dbd0dbe372a813c583035d408e02f81b91b1a353c6d08127006602a438f501f9b7636f4811901f1f4a3702812c5e51fd5408e1678da0a03701bc4104091a04601bc80d84a10c060242811d01b1042177c810c7e30941406e6e1901b00de3d0a80dcdc320363d0a227c44f0169406e8088305104a066c80d4edb87563b6a80dc3031b7a36ec80d901f164e1b0c6e6501f8406371280ec589035d406e16782d11b65406677783e0a02f11641f145a38b460f8a80ac71b0f5d404e6bb81091a9d40467cc800f00d6064c413500f9dc63ffa806cfff0b9a00ec400900b9dde0f92802c5810a5d400e75081a89fff17343134fdf8c1a10127e7cdc5082a36fa7d3c4591e4d3e5622c83e09d533aa47ad4f8d9b8a1b746e645498a92154424f4f439b8a103c6e04f2b8b063aaa754c7c10ef207a26b8c4a1106f09a430781f4905b1604338482782ee05ec1d685891d55209630a84049043181c202481981c21c7a40bc0711f29203602c8f8c8ffb182c7ef47fb8c6e3caa3fcc3d520151fde03990048fdf00fc80147ed80d23ffa3f1c6030c59169603185a48fc3176c31543f7879e0fda3efc0671f9d1f560db8d7081af1bac06b47d38af23aa23d6c5df1e8506ae0cf81aa83a706dc0e941d1836e07421efc3cd07bd0f861e683e087cf0f341f341a9833e06a20f6c1b903d9079e0dc81e683d306e40f447678f5a1d9a3a6c7ad0e991e7e3f787ec8e4f1e7c39347498f3e1d2239dc79f0e751c963f187248f7f1f8c3df47598fc61d623a0c7e30e811f2e40b87ca8f8b205c3e2477d902e1df23a5c8170e951f0e41087c28f2320843c8477f905a1dfa1abc82d06ad1f2641687c88a7b20dc29e4793906e1e4a391c80d0e450a36406828c88932064224421b9032086a3e8c8190fa11cf6413873c8e37209438d45a98ffa16a23e3c7fb0b511e6e3fc85a88f1b1fdc2d4453d8fbe14f23bfc7e10a7913763ea84dc8e471f4c26e44498f8e11221abc79b06ad0a363c6828c84371dfc10d40098e46002238dc71b00111c9639280088e4f1c9c00445f980c217e27c1c0671f4d0c161eb83049ebf06fc7c145d38dda3d7a0e7c5d3039d3d6e0338f5a814f1bac0534f2184123c82137c07304dd04c60d181308d471bb435142278386089a0fac1c103e907ce0e081f283c306fc0f041df837e077a0edc1bf03b507760df81dc83e307040f846418dde190237ec6eb0df91bee37586fa880b0f5c2024297838a0a5a0ecc1bf03b106be0d081ae836b06840da41ad834206b2380c6eb0e010fbe1ea83ee85f701dc17d44a58c22129278cc0771e313ece0e18fb29f6b01cc7da4ef580f63bd2783c3d51e0d3b5e2b78ed6a01711c41f75009804e16e40fa4721822e1c82803c15d004d401608b80a0a007046c04e42b385660dd2800c06d0382099c0fa4fff822e02727fec1171f453fee05480e49ff300740664ff788620f5c28883049feb14fc2a1849e88eb179423a4ff385063b1c1424ecb87563b2a7f8c06d0a951de63cf87789f7f080c7df4fef8152038a7f6c2df06e93fae225847c9fd3182c3674f4f9e9e189a7b6c04508723e6277fc5f31ed936962ba8da485f7070417d8efe9f3f3e7c3134fe78aa2146a7f2c1c105da184c0f94fe38b123f86225849c83ef07040fb81f505be3c0a2a5c1c10a953f7e28786ce9fbb06e412981e887cb0f341f241eb837207aa7dfc1b90bea3efa7d9c63b1f653f6e17583449fb3041c0454faf8be60fd2776c1c11dd93e4e07c80269ddb0bac776454b8c263eba28cc0791f2513a6274855a892f125c2ad44a587ae01e428c8404894312842a584a49faf069c0bb4743904a1d0a3abc05b0306049c16b84fd0eae3e9a7eac1970082028a3ccc8370f320d5a240c56b09013f4e2da862a85d308e4091427b83720b34174833503da093c13d4fd18d3e1b3a7e1cfc30bf1168e2d183f49f9f0b3c7d34fcd832e010404f4fa580ce3e947d34fcb83823bb27e4c04101393e967d287789f8f17747a04fc587ea3f0e07287470f793f062ee87b18c0a18aa047c7b1104e019c0474091887602423a9c8250ea516962d285a31f7f0b3c0f5447587aa012c23a4fbd849e1a027ddc44b0945) (ReplayFast.packedGroup 6 0x15a483c50cd894a209417f50cb8cfa43261d1857d0e11114e22980b4a18f12c441a50c58bce0772861c70d1de1143e2db850ea183158c37b50bf8ad21c3483c50bd870a0f2a85dc07703e142e62f381da855307241178355055142de33e8704a16b085c41488310f0e1e143978257045e07fc34950b383b617ac2f38700a163190c857c217046537562b18dd4a15b112c23c50ab88061282849c453212542a60f78f7aa10315e484050a78d8642961cb8706a1470bf417f81690ff942863ed8502a13f3a7484ec57520bd426e08b80b4a12b031484a5099863e0ed284bc67d0e11425605f8026a12703ac05a5091851e0b12768ced10de9423e35e8145060542362be905ea1170ed4844cec30ded421e3ca8760a10b183c0f950838d8a1c1c83186e290471eac41150818d861c1a83fc8291dc141f63108698a0f7079416d4bb18d8a2ec283cc4d1172d41de09f82c4a0eb19f441a50738b0213442b285a0a0e31e7c2c6506f8d8a0b7241ac8350e1141b62c18ebea0bb0ebc82e506b87461c1c74f81aaa0d33a9c7704e978d8a3a5a833c6551575419637290638e5a20ea830c6cb0e0d417e1ce86c50e0d41760778f2aa0b718240f947db8fb620fa82cc5eb03b51f2e41887cb08c1415e2f186bb0b7a199a82ac04d03b1414e0a286bd060141462f081daa09f076c0ec85ab001607d2826c3a506720f2a825c3ab1fda09c2824c5e10ed7010c0ee400183123fa43b580009d5b01c475650458c0207a20fcc08d03f20002809c4b52089206601890128e6b17847a045a7809207720aac7350ea61dc439b81b91fae0b3c09385a703ce20640aa504787860dd2822c08f07c5353621a8d4ca08710bc3185035809a40d2820c5d90f9d40fe00581de9b8f17b40278dc6857f01342f582bf03bd40f6018808c9fb300ac02a8fd8a0770ae40ef4487890e156a81cc4ed206f120c286c50d0a12156a3e6c2530f9922f62f888bc8ff3012c3fc44978926125a81ac5e120670adc0ef502f854240ba818c5d907c540be2eb81d0a02f176480b444d889a1902816c28f060140ae20386308ea317ec0f44137826e1d443ba4b23859e2c8a811c07b03ed3d4e2fd80590216094c0458f5303d1404e809808ca03f10f431850158c0e10bc3175013a0161cda808d00f03ee16ac0ef81dd055608dc781837505ca07c2807c23f056a0762802c61503e93fc611b83749e9301542fc8f4901113fbe03680a293970b3c4e54fe980760a7c0e84fd780c60b3c0f54fcf8bd6077a7dfc28f07560c027d3c5ab03b93e96303862e9f3f010c0368dca9e9717840ee4e3d89be3daa71dc7b70e520742715c03d0bb2402a714c8610ed11ffe3ff86269b9718242f08dc79f6207d40ef8ecb03b937062f681de9b7f17b40ee4db3848207720c8c06b032202726d0c04303b136662c28fba9b2f01b404e4d8d80de10cc0504d658b1206c26b1c045087602826a6c47109b11f3e01e83e48f9b17d410281e88eff162c38b471d80760f8236acf25089614fc24e44efa01e0c12274c4ef09d10556093818502a908f630986d48007000c6bb40ad847a18ec05640e9806e116407445a38b1e1dfc3f340e989861f3c3e68eef1e6e168a073c28f0581024630981f4800b03a400280e68007000c048871d1a9a110c03084071fe237342fe83f50f763bbc6e286d91b9610e46df85cd09ea0f9401d8d8c9a9b000c04884431b7a371436e86df1b9a09ec6e5492f8a9e156424f49199f4217e23a1c3f109411c9e2da866684f7184c7e840ad815a089a092c6030fc1000e6bb809108860244001871d0e4e36ec6e280910872101c6e18f5b0f821de43dd860100c20f3c3a18105021236fc6d0827b1f7e04946de4743812210e42038dc31eb61eec7778dbf060a1d0c08d8d4e8e8702442038dc31eb61eec77780610f821de421c8dbf060a18041e787431b7a2464092c4f5189a313c6a78dcb0db237346e783c9024924666e1827b9dde408c6c6803b1e4e115422b827a917f115c793474384063e9418e892e8e4f36ec03084071eb61f043bc819b1232371238ec09108623702070cdb30985000e04884071b8601ac0c987ef20261d0c03088bf000638b438e8d62800702441ee80611b860f3c03587ef2026101c0dc86011eb61eec3de87c11dde1d1c3bc872701c21734071800307c922fe45f84391c5122fe03083cf00d61fbc20381b90c023d6c3dd87bd0f821d1c3bc8727087235940708fee8e871d0c2188e2a8e8722fc0c9806b0372017c21887431c7922fe21888be8e3f3d6c7a584c084f7371c124817c824b0d1413d834681c33bbc02f81b9034e05dc0bc8f79024a0b340f680e10e3e365c6b2803b1a99365e18280331b2d35a61e482829acf0f2414247438e86359a393c06b0fde35a405480e3034e05dc7bc81251b3200cc3934dc985c205ea6b8c0631f7d1d0e1e680a9060a00dc3d787430e36038c0928fd6923336f47df8da0917f10e471d48bd87ea1a347cf47ff8ffe218679b8f5a8d3f159c23c4091812201b44128d70898b04ec0984305806e3e9a0a4c69f1fd10246318809081cb3b8c1ef40919aee370c8088091060a0394052810510c205246e08dc51b763d6c3de852f0fa218842c584c490c340446d040e5860a02448088dc300de3f7c05280a3020a00a4022803f008203920a4cfcf1f1a))) (q (q (ReplayFast.packedGroup 6 0x9a71dc5d9007a38ea7cdc14d187d3aa60338ea89c773e741528e3a9ebb00c48814f5780363d72796cf2d03123e6c3b64ea98c023aa2000c5d900013cb62ec8fe89def17341f1442188424412657cef70ded092e024824a99331be4648c3c90e213206026913c98fb013c89e4bf1800631a206ad12900e603522a5c0732009035608c90048007000c2ac85470a96035463e85e7227a090c024804f08f63f4c5f6912919012fb66488bfb17da080c5f84c818ab2152c63e913d0016153c8994c7d81aa152c00185590a9e2fa48948c8117e2447463e8bfa9903152c00180d517d244a42ac854f190231f46574c818a96000c06a8be9225215642a78c9918fb4464217849e97d331f45f48bed03f62fc206ac54b000615642a780d51e5a32042ed910e9e5b15641af85470bce44f412180490c7a013c23d8d670dfa19b2640c5590a9e321489491330a9e15647968c8498e306947ab40d58a96444406a824918e2002c89e854b0006320464240d598e2002c89e854b0006153c06a911b190a01ec0398670a237152c888c5db202a444206acc71001644f42a58003034a03546408c850bb63f4a640c073024531c62a5800303460d7c2a381a518e2446c89e824300923c3431e8c810cda1bf41e4827d01e6048a7e9cfd307f9446e638854b0ab2153c88d910fa02a443a88dc003190a20dc2a5854f0ab244a42514c718006176c2f38c70990b32148a18bfa990315642a380c708f531c688d8be48a9745248a38c810bce090c80f8c65040a08346288c550a9618f463a86d918e132066409146a293451c005913d1901451e0018be4a28b0f2463c514198aa08346324c91a2824512640d01f223531f66408207040231f2640cc9103fa320288dcc4d04163192657ccaf0416320264cc20d223532168a38c9903fa32128a3c205041631f28a2ccaf040a32428a1cbed03fe2fa28a0c20d0402326288ec209041a2fa288dcbfb040e321288cc609223940160d281a104ce040a7abc2490199092e2f3824b03b9000e80280031f8a3142001c00318aa07ec7ab5057a0ae08241018c7ca0af32040ff8c90a00b000c62a8c6504123d5a001c19b00053f162ed8fa89eaf11dc626465f822e127a001c4770006068c0d08c3f00d605d41758c4d03a644fa23bc0432279074e2218630800711dc0148045008600fc02080030b5a16d47ab82290cbe19746068c4d18b2176488c8c6108b23f140e9876d0f6a40c418284070c5a31927e2cc2b05320a9482b8c709eaf11dc01f8041008a44642ac854708f619b42aa8c790df213e2001c477000615640228547007e010488c847b00860d7c1b69145079219b41a386f905910ff62ed866a800711dc00580431eae000c1fe827303ea02946268443227d0ff60528407001600fc141824f181a10c4221843f18ba31948988c6100ca17cc61181091f89000e7ab84770086002c88d80a5034a06841398103228210b4219900507fa000a8a0c1a1034a040c052843f125d446e2d580a508ee00fc022911b0cce10fc79a511b88ee0104021835f06da0d1c35c82c89eaf11dc01f8041008601142ac8547024209e423d911b0b56199c7ab86f901ae0d1a7abc35f06da3d5a88dc4770082010c1af836d2236178c7ab511b86be0db43338f570022004c358834688ef15642a39119227a450405187ef013a11dc8a1843908f6446c33582750c5611dc0fa913f1899446e0d181a52235000e89f8002a28b0d7c2a3866d0cd6178c37e5143834606942df85c1004d450603787ed223224ba89fcc5103fe319288cc121223144f612190c4a07717ac81d513b8bc218b23f1c7e3094d44e620683f4a26f011c066411d823a44d601f80a0a26720dc25151318ab2153c0d281a1020609b424e512984ce01cc41b9128a25f07f4045512d8afa06aa895c5c9040a189a894c5590a9e448424e512783fe370a892c4310939448e75183b6a24301ec80247858f0a1e9a88fc57d211a3a7c78d511d8bb618b288dc5b10b66009a88cc43f014943f687e8c58a22f17cc0308fc4a22b0f5c24e5113834606941ea8045004d44462ac854f221f049424e506b8afa41aa886cc59081a31727e2c0a91f89442e2908404a20b17948825109834606842898176a20f179421a910588de0fba23bc1a3034a11da881c08b20321cda168c2d1163544062f584f8a1ff13c416450fd98ba102c63250eb8aee43aa7dbc4fb059a015c0c18fb69b8f14441804cc187ae129a60bc395076d304e60b845b08ae304a60bcc1708ba330206bc56d071a035a35bc61500f6371a31ec2b903b505c6377863d0ab505b60b68171004d1ac635886b70b8d43ee2ba909d0ede163a87cc081022543de1d6858702e606c287ac3ad02c606b2879c58702ca06ba878c58702ca06c2877c3ad02de06b2791cf2308f11d7e3af8592a1db164c087874d8e9a1fc2875c1ab046b1d7c2c74231846a0d3411850e99d3a3a841d190c9035619cc06c84a69fcf16147f384a6a1cf0ea438b50e5889611fa871c7a3076943861bd90ae905f349471f82051c5d1e462658f2485531aac1c1864f0de620bc41887910f0a0aa286fc3bd0e0d430e2b490c2a1bb184c0f950db8ac23b8286cc3a704fd435e0e483270c420f2471950d587121c3482650d387123bc2868c38506760f2a867c07303e13a463108e90a0f3) (ReplayFast.packedGroup 6 0x2ba450080df01020cc46bd8d0f245b01a4916809c9dfb041418d922b1ba207944f38081029a343c6d1806b1dfa4782917c069014248b60068102a45747fc56d52298976489e30f86969f233e44911d21f16e93e46082922313ce2b6c0408319029a368c6878f9100d60272911d2230732374418c8a1d23f22702912c1fd1b79488e0f2921ea44315ec1d1906102a646ea90fcbb924022ba290ed21b046e0dd45f3820118a5486e90d8207040236ea90dcd0d03f6342a90cd2190406080468b52199bae08346865217962e2d245948ac3073247e290ac3a12101484e2d7862aa423469c8e8520f89760442906c29106e935d6902838b1ae71c3c1e54cff99fe35cc1068d74a3ff07948ff51e1871601ac8f0809ca417058c903911aa3a316240d891d11d5548261048dbaa40f0c0430981f500e606b26cbc38b1b2e47860ea91e0a40b479454c454b8a96308a901c6c51c4948061cf91f8978319345e051ad8d7a1c2a7bfc0df22f619f48d687628f730e2c1ba8f7f027a1ee278fcc551af60dd40388f1ea3ff0c6c6e851fd87520e2c1e551fb802a033a8fcc67d22f63a7c86451e5876247928fbc287059147d65c081e5176547ce2bc9024a3e3053416e51ef828a06c28f3d08523cd47b62be8f1aa3d7158c22d86f6a3d301dc7f351e79dea433c2504d279a4e07fc6a151e5820a1c5463c8c7b23ca3b2c14151e581fa1c548ce83451bd9478e87b8a18a3c301041604a0f8102021450751df8e3237b28c0d181177547761be86f48daf1b5c63d51db820a0a1207ed1cb01f947661bd8a5ea3af15b438051d58e2e37b285bc6c5216d09461288704a3a7161441240fd81fa2ae28e8c15d05b542ae342802701f642aa320c2250c8143863c290e0a39f0cb452551cd866e45661479158a3971c5c06b51c98c861be411781c7058547162b6838d238935e61c58d78a0b7085412a4d79849a1be41634d779aee416c6bc51c78d723b5a8e2c6b90e0146065a581e5171903f607e86f10e260cdc8e1918106120df41cb83b70f423a74840852117694606184837d072e0edc3d08e9d20c21e8c7538c79211a06cc5808c7b220646028e1c105050547063628a8ca37f06540d851b984460dd28c7c3f9094103f607e837d072e463c14791b9077146f68ad91bb9d3e06a28dcc3ab0f423a8474e9199146a15f4829d15b20a606a28c7d18f01f946de2a0855108fd463e1cb837d07721e8474e8a8d20c22ac48c7857d236628d28c7c39706fa0ee43d08e9d231d46d619683baa36705948a951ab98f231ec765518fa0be2a3207eca7101fa463a110c6ef04420dd207ec39306fa0ee43d08ea11d3a03f48d591b281fb0a3c1d6911b02c60c0435e86130e0e15c40da80fd03e945ee2be917a85ab0b5412b518f951a1bc4389918ea36744b451a500782c2401a8d8c069014146be3278217045d46b63c5825ca31b46345c551ab946a037c5384f7f87160dd416081d50f710b6e07e8f7e84a30d5412882daa3530e7c0d54f939d4e1bda07dc0ff1f2503d607d80f4a34f075409e82c6a34b35ec8678dd0a34707946e851a1827e0b028cdc32d2335467e03b81f4a33b0cbc18b8a00a3370c5c594519982c6454a8bac56b22e9465e75183b8a32b0e541979123228d464e1c9839515b5464609f82c6a31f0c5c6f6518d81be2c1a8c5ca1902a627021aec36b06ba0b0a07ac0f5004d33061ec8cc0a31328045da814f15d1461e16182c5009a07728c2c64f16cd460e2b18aaa8c8311443205181960e430457d517f8522009a8bec56b08f136060248f4a9aef35dc6c0820b03fe34048bc8d78a2f7037c0d5511587b24452893d1271c9d3fc61c582ab1fe145e603681f0a2ef0d5412b517587d211e2058c0b1044d45ce2638f1ca2e3131c7f5516f8f560ee28b6c3ad06e936ce0248db2a2d7054c2bd81a8a2d31eac8a650c18c9a43028b3c6211c29459619583baa2c7193c70d51398b0a128a895c0bb21f105560318154a0eb0e8483a50138976404a841c39d21053bfe2048efe81d3102407450978bea44aa811c61520453f0e0308fc2917b103c45e44ef882a13ba812c3a1212d405e22590249fd3175c7f44dc980b644e2154c327055107e601581f88f9b01643e64035806a405a096c12d1b911c8e1e9872289bb0f4c26e428d837a0a3210dc1bb043511261e88448a2b715f48ad5061873a41828abc58122ad44462b39110a06300f4818504580ce4112884c079221118f62f5863c847b145411e43f780ca0fda8b0c3a91e553b161be8ec4a2a716248a94dbf809e36fa861c3892185209603d88249ebf013c7af515f875243c28aec55f096216428adc3a30e0d45661c6813f0d720b12830c57920c1437e2bc83970d86437c8a651578896132425151558afa3a8474e81a905a61c1a8a9c3af020206d28a8c5750b1d4096812847aa29f15dc0a985030b2a14cc11a514d865e0eea8a5c1731f191bfe37f81a885ab3a7438487050a760b543cc514986260eea8a3c57b029e06a28a1c589226703c475551298b1e44763b78706a237058c1d682fca223112c264847ca21f199405351058e6206aa239c55f0b2111a623484730ab5440e2b5844b1c79402e2cf870ea00b30340838c229fd30a940e84fd3807a402a7a7cf4f03d13e76263867098e331a40238c7091b3068c0d288dd11b2)) (q (ReplayFast.packedGroup 6 0x3f451a91b9874615f454689b1238248ca07ec0fd1d3e0e34375815f067646e492b856f0e0223941b68291027e440c163913d0086002c0bf819ca4af0cec0af925724a946e635c8e9ea26f46e489b526786f608ba932c4a707f21362931c639094d46f64e0808115852c1e8de8b0691cb0e348c3870090cb219419888e4a4c30b1402682c2a26f44dc2d3525f802a002c068525d8da639b292dc0210026033292cc57d074606a28aac3a322a9406e01f901aa25b0e8c896525794960c6c5464e9fa3fa06cc74f52538ad611fc2a884f89d3f3a7c92b4f9da3a2010c1604e9f870a47f41d38e9f066a35ca74fcf9d16122eec1cd92530676287c2be91ed0d8a3a7a7ced257070a3e7419a91fd075635ca92bc15f23b5495608280d31ee2354a929d1fd24a30e141d38d72a49f19b470d40fd81fa2a62697c2031a5d493632a8bd2a49714cc281524987220eca923c5e10bba0b1a7cec15f151a28d41cd86c50afa42348358839107e3a7406c8ea70eca06a40a98ab10b0a297c9238dd507f23e74555524790222adc5258aa30c9e188c25d8698a48b05440a68b00a487178c33452399d6e1c22229c22308a548ce8f68e9f9d3e1c1a918c72f0d2548ae2288e3ca10f421c16c51d1858247440ee5225a23e2d8290ec5e70cd11c2e365870a9f5b1bbc7d652198b6a19a290bc6732191484e0b7816b004d45ce22591729a1b345c68681ff1a153f1e7e389e69ee33dc452f5211936202045255207940e020459851fd82be041413f50e1a1c247ea3edc7db09fd1396272855aa3f70dec1dc51e18c9e19f467645a7a3a2169c16050538afa0e8c7508e9d20a5474616085eb0589469e35e851aa34b0eb417f519d80f205ea8b6c28f22d9461e16185e7230d42de41f8765228d42a637591029af335e437b42d587421e1c16a50a3872e0ee20bac07102e9416e1988081031d09461cc8e9d0f2609443cc503180d20272802c04b1f013ace33e83a11d6640927f2c4572061096e1d0867d04b53f1e0408b169f230ea47554f1f889645f277ec4bb0225365e30f86989af314c43844d77a2421282695c6110da134a62c48ebe9a3f28d49008ab699ff34a468f82091a5509be90c8d0f1ba208146f2415f82be472c1374b8b89b2383237fc57b0dfd243e01f91fa918f46742a58b308f7307fc6e8416782ce42a229fc399216d057e0af826f0792035a0afc27302be09bc375838b0a7e2c5c4ea83a1169247e456181a107521ee41478375046e1ae416147b9962e2d2433e8b290d8a0c746f5882b1bd11ec61d483ca8a7f057c13786eb0716041429f81a107521ec446387b9051e481c1ba921d1ba208dc9128d0e8f73152c3dc8d0f0102280450e81e50cfa484c6e848c79aca4784035836b1fca02740ea80411af11ee65c58b748f6347f429f454b86360cc4500453f82be09bc375838b020a14fc1e1854b051e1ec46cb8d771f1608dc120837501aa40145f247b1851e0e2c08282ff243e47843d88c551e3e343c11c81071aa51ec690d87b12431152e7c881e303e6421486e90cf03e245e4304807719fd14fe1c583cb04de057c1b183a51dfa3bd484290cf22f235dc7c582430a7e434a110c60f0d0d057e137810502be0ea411088e50dd60e2c0d08ed923a21ae48d342218dd60e2c0d08ed921e208842a5890f16ea2ee45da86d30cfa18843618e131c3a3f1c908454b851e481c88d4221a1e20b3436986c5063637aa0afd1a5242e0f0c9119231051e09bc375838b020a152c4638adb160e057c33e86211aee3844632860f04421a1a0afc28f243e428c0b3815f24661ee22a5c28f04de1bac1c58105074646f40f18a7101be45ec2a5876306ea1e2c82d5217a34a0e2c82692229aef18246bb51a5859a469456d8ac3160e19f4915831b242742146f451a5859a485c5c580df03ca0c6c8d24b8b859a2e2c18d92058d8a18846f592051bc946f62be83a3051e0bfc90f86bd028a46f2902c60524261b427bfc1e51efd09be1379239074e48128f2d1e50ec148e691c9204a4830fec250523984de0efc91c523f94e2480451a523984de0e941d49223242e0f0c91c523d83ca3772137c26f240948ee1d1857d2376432291cc31b1bd909be139826ea46f1b0c5da521f851e0bf28f2c75d0319470e0d880711d55463674e90609fcb00fc04e454385b606b229fc53f0a86129a6bbc62b0716487a6bac44b094d1ec60eb87b088770fe42c2849c84df35d421d91211fca47941c58105231a2de45988d77051e0cdc1758a070102470c68d8d1317ca2f9c68484fd06ea2f0c87b8aef04de037c68051c3820a2de46b28aef245a037c3898d849aef2cc45bc81e3020a07c48678077035a2bbc06f8c250a963fc46bb518d866a0f240f981f1219e182403b81ad1b0a385490b86212319349e6938d2e887735d421d8335238510ee5258d7523ca2a641e48c790792377463d8ff11b9e07fc0fe8e151a3a18c4220843b086638346fc8e030bb200f48098b8b03ca2ee290fc1d70bba0b0a8a0d14117c9481e147921f240d48d6309807303e9487e0d0828f0716058c0b791e11e2e3e2c11b837517ce315c1068c6699ff33fc4f38b7501020c646874cffa43e33fc8c680df138219f418c8de899ff33fc8d282d31b0548ce0d28c5118da040c1298c22a4632c5c5a4920115853bf60828efd16ea) (ReplayFast.packedGroup 6 0x34c469081ff041633fa698cd23041a080c67f4d219a4208147134d239a4634c40fd820719fd34c672481fd1a61348e7198e2d0402348a8c5c139027a03ea8bfced922fe0dd28c4cec3077545de2bb8395220945ae1cf90eaa2c70e4c78891fb15a945663cf8592883b020c25c841ca1e703c4879513381e243d2869c44b0192132c78a4d97895a365a857c3971d6f3adc84047818f0242ba843c3ad228541fe1cf9146a0f736f48288de4a0c7492c770504ba19219447e3d2311079388e8f687630f1619f40f291771c4508be1178a7e9eff36fc85c8f8909011bee2a390d317e108be37d827704f23a9455b8a3514e2297c525857d042e07241bf8f7f15720e248b5822f0f0348cc3c04f7f94960aa452f4e238746053471146fb800e259c4cb89851efe09cc4ba81c91f8e1bec4cc4fc7930a259c15489749eff001c4cb897f0cfa259c3108e151c3e3dd67a086031ee93d5e8128edd21813cb61ce91f09d4b16241d491329c47421c8f64d659dba1bda503ca07231135662f586ba9a3f00c47964bc58896131c23c433fa5120cfc2e34bc18b6e05d2507cbc517822f1a503d24523150c4e1898b2916420c2c598490fa4e248da2dbc01d002e040a19fcf570042040a177c1e5063645dc83d42e383e245e403b819c82af055c83f42e19d6e4182165d0630dcd091e2c491ee80c706cc13f40079ab216dc177916301fa0414141821d048e0e3c5038ded067e37b41278c7b030231e416683ab06ea0b8417182df1b5a38946ee80630bfe07b43ba82cb15320de493786c3000d091e177890f156e091c63c8a99072e0de41dc87a31d4e283c55590c11571283e63d8a35151a488493f4247a2c60bbc487810505062adc5078309043a31ec5258c79075628d41d1857d15320de41dc926f1d4a1e9c0f1826904ce0b7c3be8e1f209608e41238d611c36041c3448210941f292c1938dec940f0c9c52545b7820a0bbc63c916301fa292c63d8283043a16dc6f6833d121e0eac55b8a0706ea08e41238e1b141e0e3c68f8ab90c9a2aaa68fc56b22e1283e08280a5141e3472503c0fd067a0b34127810505c20b7c1718dad1bba389403185ff03da1dcc3bb8eef0f7e347c68e80a5140e101c25a83f71c1a10b47014d1fa40e46f41bc926e940f029420383f71c0601bc2138433013a37e470a80291ded243e177810503660a0a2dbc31f064a281a177d16304e6458c1c382ef1a3e0ea490183ca85df458c2db8ab7221e0e1c13982ef121e34748de92011f8d243e5258105014a48b44878d851ac204243108e0d08823852177c0fd07521ec41a190f71aca0bbc93e8ab08b6f458c13985b7156e458c1c38e23067245647bf920386720ea48af9203176a1b4c93e4e2394960f2c8268ded07520c3491145b7a2c609cc55b923f1496458c1c380fd020a0ea41e585b7242234722dbc3431aca0bac0c88ddd0082010c7118dcf03fe16da94bc3a91ac9056e1ce815a9eff292c5388a8d1efe28d28bdc3a122f5243e48787eea52b2d240e48b6aa527416485c8f891ebe41549295163a2c635622dbc5b71c29436686c83caa2c704141428a5f156e292c07e81c922c61bee1c48dcf20b242e437d51639496072407e8dcf2172458c55c52658c9e4992948c0d924994a3e0b99152a0bf09241404b7596de0c2c5ba453b86fa1bda0abc3811d3a055c29d905e9e8b18447a251f1a3da1d843ca91f0a4db085c1bf8356a3e31b148f852658d561bca8f8c289061e47c285bc3a3216e4202926c58524ca44e28d7c0d924d90a763c18357053a08ba14dc64f07063a9c14d85370ded3b7e76f863724f50a6e10b83830f060d5c14d91aea30b06cc1404bd5a30a2f545b6865117b54616926864d230949369268b6aa21f0e3c88751238616448a946c38f06e94a2e2f38666a513007c00c81028cf719ec30c8696a50f0c3c16e528586164922941c3bd211948e61cb9238a407480c878d0f10da51c2e0a2915284a30de493a415b8af21c2a0abc28904a1001e0ad800702ad4a0687b8b9ea4ff440c558527d8d863892275c1a10dd616242b7844b0ab63b3476b866509c613ac77280cb0186484c2a1527b8b561a1a93cc1511d3d09463628250a4ef190c34a425d84ba1e8293ac3971f5949ce3d08e9d210149ae7508e9d225a432406c926aa4e30c8c1948a06a4df0e5c2be8ea5077203643d08ea11d3a06a48ad90c924db051435e86731db549ae3398270a4d3190c3528700a4af43d44ea50d38c86434a92ac6070b8d48de5ca832f13ed48ce74e9024a3fb03648a5516b8c8619440538aaaa2b30e841ce8b74a26f31ec63c91029a3f347c5384f938a623e4a7d6c323076d3dc60f182569d3f0e743658f6520c137061ca83b89abb17840ef425d9d4244b212cc25d06a209626acc0fd14fd16de2ee862b0b6e1aea583c39b22d51ee60278dc086270c4c5c9831f17550c4e18683131729098e0248fce82bf1ee46f240fd81fa057c0828263066a0a12131c10502be0a140af8e9f01fa0a3c13188e58ade219635c88e484c73a7c1c691fd01fa0eac1e59159020a057c375828f226e3dc492a8c0d0366219476c8fad06ea3c0c13182ff160e35746ac856d11c9356637c86b11ab618143448d58a2b33a7c8ac80fca26f48cc06681a5226d48ce0248047058103f68fe81b301f94706362923681fb)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0639b92ff9dde3562652c6ed0c261b3a651c2b919464bf436c8ca4a5fb1bb47d54d2b8dda34aa97dc2b918053eae30885110d9d35662e68d58998710646614d5988323eaa15cc6ed0dd60ae46ac52558dde1bb41eb9254a5f301241208f69822a3da297bc6ef0aae0dcc2a68545199632fc1eb8f4499731b642788cb8a5eb00ac086808aa5e71bac80552e588ba0f8a81ec6ef0dd640f290ec6ef0dd61a245ff903d8486487267ac41920792dce3618b7299774b9465d86df19e94b9636e92e4a5e3337c977c6dd19594bb636e8ca8a5d7316c2058c5ea5d34ba42078415197d4ba6666840b1985205e21885130326205a973c6ef0dda06fc1ea85ed0b8d4b9636c8cb89d130e247444d2180da34824cac4b10c9a32ba4c9c995133619544c949958ca2193c4ca52e38d1618d41158658a5c30f2413e4f4f8bea3d3a96fcd0d041608146dd4e7b872e158473d52dd8cfa369296dc3950aee374a96cc3830c9e32ba924c31724914b5e2c183a903613c2e2258f0a9dcf176477342638572098a96ac2cd1f0544be017912ea5a709046df4d8184823602967c3a721794b2e220862ca52b36f46e881fd1a1d49d62b5847ea49741c485251b1a52a2e828c3c5770b221dbc8ad498fa30e263c2558992a30f12e42598bcaa26b4a8489a4e2f9c5e349469981fb1a5938be8c38207040238ba8c3ce3503fa392a88ed1b1094d41de2ba911c9dcf3b9c1f3498d896e12f44c6501b9672275c0418968962719445894f81829a0e6c11a4e898e1a1bf2741c28924f1097612e83ba9cf70df48a891290fce1fc475387ab23ba1b6c1db4e73851e0cdc83b481f903e4772728c37d0c9e42248fd45d38d2a138639787ea807f13844a4924b0dd6174c2c5803f0cca1c5c4a080d718f20dec4a28323215e440c4a7403f89c2252492591c5128a0de401f901a89c3492c72885d312a6138437584c72206252c30f863118c939464a786c309c2174c298858b098e254c7289025213a456c4a18947127a46642974e51a496174c2708953098e252c30f86c3071200fc2ae883b107a1cb439786e10d4a1eb638086430d31138692585d30aba13844a08ed70cca13c485644e18ba6492c9678949007e4b4c32187ad09c21bac32189530f5a440c4a7822907121b0c49f92750c42035c35c8e830da60f2414791868f5b2fc449f44e18ba6492c96986eb2206253c27084e70f5a109423486030b123942270c94f0ba6492c114855d259e25241c486b51e4a4a8427086291042180c7f18e5189421b0c7c044e18aba174c925803f259e2524969894f07121ad42af8407259610bc37c86c309c239ec7398e890baa0f7c3d78f371eb63ea472844e1a49615742e9860509c14b4e92592cf12920e242e9855d215a13c438052cf8ba60e5c01f924b259e250476b86b9128a0de419192d1a59a0ed2967c03f23f64b368ac87a8a597174c01f924b221e035c93ac945128224fc7bfcf7f0392370a80dc59308c649d2638c76f0b2500fe01f84a92496174c2ae84e1259d1986361894e89c3112c375884510920fa478e90ad0c86198432d8f0f0b8e138427c8c7109d2147c2958589129e4b2c495403fa03612a492585d325a219944a984b7129600fc28f894e807f1b0c01f860309423f8c7c0c0d920d624f201fc44b1e3a0fa4222803f0a563e0449592cd0ce14b4625485d30aba42b41f492cea037406c1fd92cea03712a492585d30aba406c967c94b096e254a80dc44b0dd6211442483e907f23c74856894f0c86198432d85c71e1e138480d8c710a56156c49592cd8b124b2e85b893ca5932524963c379064642ba226c65b08991ad633086b50e014b161d190809f5b0de47d652c38c423792107c1c9064e083a3cec2170f3a4092960c5730b1d48d60398f168a0b1b0c28242fba46a0bea95fc3a122514af60f981f10b5640fa8c1c1d903b6002c2d58fb0a03713e421184749fd3046c80d46838ac2460a229c0391fd103e607c84528c831a0c32052bb805e370a874c57d21d1453e363914e995f158465750cd80f243326bec5751afa163a95cc51325454ade87d8a90a56b0e0c37a52b3827a0754160500983824022958ce9d24294abe2af8a46a55b13c4162516b81be45aa955c6f710664aa63cf9150a54f0e548a34f7980ee3de28d4c0df23514a962a6855709454a8e03c8404a543005400580cca53f18542e350e38dee3a9c1cb90e2a53b15d46e951bda37a13e2838d071107d447688e85909f1b15d485242fb85f63e3486e529b8aea0e5c6e952998b26118c1dd527f88ba355a93ec3971b4949c61eb926f8a9a155c24e524b8ac22552148c561154d04ee007829102764742262c4e30989174e2af894c85270a4c2e9516d834245b2922c5750b21428e1be90a2a47f0dec85152378bba178416152339d4647ea918cee90de948b63628a8aa44743ec5155211a1f6251a894c5752251481e2b78478a4070e8c87551f1828a08d28f6c39f046946f678382c69c93031c01344c585221312716c561149d1dae2f3876a8d6715842af8aae8ba71acc2e9415f82be36f2713c00d0016040a6bfca47017628ea6a5c36306b20b22698c37b06fa298a680cd7b1bc604246a94cfb9a0233ec6ab81071a2933ee084810b19f5348e0378d2180860282680cd7f1a96043468042358aee08d40d44cff9a46) (ReplayFast.packedGroup 6 0x3a246fc0a90179218e30186870d9309b424f464587e2184c937460b8c2617be1f885571ee5130e22d810909850fde37786eb25150f96021819b0fd905260a48c5a82fb01847d741498c2602d41e7801d0dde1bb437581bf02fa00ec0a485d10c1617841f284571686238446f83e30b8e1ebc2f786030c0a2d04345864519e61afc3f943e58c1617840a485d102fa00ec309801d0d920f9415c87af0f6e32b479b873b10c62fe402184431f3218cc62383f719bd218e02d88628d9304cc622460b82fa04cc2a285532202182a32fc8bf1dc63042305c1490ba205f401d8613016a0f3c00e86ef0dda1bac0df865f19ae115c5a188e111be0f8c5a086450b8e1ebc34585ef0ee233943f98f550c16326c67486c91f05197e0a48613016a197c22b868f1681197e2f981490ba205f401d8613016a0f3c00e86ef0dda1bac0df8db30cbe3064344845d1876336c5a188e111be1ebc32285c70fe6182c35f8cde8cbf17442f9862710023bbc45f8c3b1831052630980b50dde1bac0a4928b19b105260be81330c2602d400e85450aa613e42f582b90292007432f851f0a3a2ccc59b84b11671197e15c85eb07e21bbc2ab86ed0a9a0da41b7865f0d7a1b0c47186c5164e0bfc7aa849c8cbf17ac37786eb0cbe090c337465f99c636c470c41498dde1bac2f9900d0d1a199c6788cb319da1c3c36e851d029238620bec613016a0fc400e85570a9a310c0be803708b22ccc47083e10a3e149c3d78eef167a2cfc3b888010d86302c60f8445165617cc27784bd0cbe259260fc6ef0dda1bac0df85e10b8e18143338e18981700746088c95165733a465286d325aa326a0becc4318160afc30980b507e2007461a8c971656115c59983df088a14ac7778801182205f460d4c118be61a3c7ff4b2b98222cac15b85e720aa090460e4c11857e307c61a8ca9049630cc6084ca999661b7c6714c1f99de092c60f4c978b9a17546734c35809a32542f08db3186932562f0801d0dde1bb437581bf08ae2ccc470851f0a4e171c59e86050d861c3c67c4c438c26318a0bec241023605f261dc03725c930d689e8c1c98671b7c60d4c0b8c2630cc60580b5003a15142a984f90bd630ec6218c349817115c22c8c370496302a61dcb330a3e2cf46d886c31875310e37786eb0be636cc60584ef0d1e199c61b4be38be637225f0c05b005a218e0c4808c8c274bcc63d423d841a080c62982bf0bd6007437786ed037e310c6028be1047a184c6528be30b8e147c290818510c531162a2855309f1310e21f81211a410886377826904412cb61028ca6965701348194b15a5e633c23cbd2f319d61b6467b4775967219f458a469ba5e6335200ed02b003902d62ab854508f6092c23c401d98ce02d400e8c5f08262f9a199c6eb0e1d01ae7a38bf90826333200ec0b5080e010c00e83331aba1ee434d8ccf25d21f8c036806b0f2e311234dc0b506661ee40218d5d0d360074035806d02421dd42058c668eeb101c1b4836f198a32546218fa30eea32a2199c01d00d2153405a85570666127a55fc47d1e0d1a6e974869a8667101c19987e382420292199c01d00d2153400d80b50dde155c37681bf06661f8c66785e11972171a3f1c01d00d602d4622806d0f2f325c1b4836f0eea066c65547758612080c16782fd0c3e2caa199c01d03020a641b480690a9a01ac0da806d0dd60dbc3f1840b1f560c2417e879706660d841b7877518851e5e1b0836f192a1dd60cb92ac86670b3c1018d71165a2afc3ba86dd07461e5c8ad833310820df48b74fab86c20dbc0cd8197255a32a23f1c7e318cd129e2a68557094d1f8e00e8069016a101c2ab854d0bc21f8a65cc603094d007602180b5080e028c050801d07aa16c42dc81df0242101c1b0836f25d24c547cb87f5999e1a6e662840919ad0076203804301421a6c00e80a306c20dbc0df8fd503361fd484a85a703b11fd602184070aae0dc4050909b0d37010c203836f0aa606fc65c40b5880e0dc42ab836f0aa606fc1eb869b0fea010c691806f0236045c05a8cb9804e04c67cc8fd502611a6e34d9309080e32e46628f071f5611f62ab854518fa4b4c23e4fab99724c24375900b19d532e634d841b0dd633247d586dd0db232e415c8cdd201633da7d5c54d07ae06fc2a286ef0aae0dcc2f68f450dd6337c8058cf899931bb44078fab1995203e36e86d919520ae466446598c6a1a2432c47f5837e1a6c5fa85ed0a9a0f5c2a286ef0aae0dcc7a28c0526122ff427886d918051a6e1eb86ef0dda06fc98985c7080606fc37686ef07ae4c4c2e3860d0bde15342a2855706e63d1494f930b082a10642e683cd080e4c5c5fc8bef180a30042458bdf04a6017c0dc921d207a2ffc31a86811016203c3fa87790d3607a4601820305722fca98bc1bf07ae0dc41b785530086348c0ee8f991faa04c4013909521254c567ea819b05894c4e98584150832101c2f5930f17f23374021806f0146066c36f8caca61f17ac2f385cd079a122c987805300f201ec0378be317de2ffc6018bdf0bea1224600863504a616a4988d2fd180916a60dc869b05ae16a43bc81eca61f16ac20285eb261a300c28886d918094c360908d22a617319c984c1bf0bc249526e3cfcb1b8e209267ac057030e33d2983cc730dbe315a982c031117d4a7e37786ed07ae4a7a981c5151949)) (q (ReplayFast.packedGroup 6 0x11ec240856f0cd1213e42785bf0b721a1c0d98673186636941d1886a909f213c42984b3124132461eb83d5099e1112427c4b1109d31f61be853492cb4a9c7518c16921325941eb83d51be237ec2058e0491df16fc010837504f2089a46bc90911ae07244774abf8ac20df496d498f87aa2afc6fc498d931e12c44c6481f86461aac35e881e988f118c1db4c45a21a2f92621c1c910e930ee83487e6986f45644194c35866a0f2a619c55f112d30a61d681632059309e1d891ca984315b476643db827e0f6a60fc5b90b62006c009827703ea09e431581dd19fd306e7618c1698030e1460043db87aa0f6c35c856d09f130666f08d0f0826379260ac40d1a2d304638b800698170e1419d90d106c609e48e84c0386fa3b42600c28f066a0b125fec28f066a0e9417e4abf87ae380c55f840b1c292fde48b84b11235213e25e884e97bf18843734bdd874235f25e6cd1d03fa37725e5c4b30b212ebe8f7850296834324425491d922e246c2df85b107b20f6c48e86670c9a31a4678855a91f302ec6ad48f591ea248432a88f891eb193432788f4967b00f47734b33875e3aaa596c58122292afe203886292cb0f5c1ea89651bde103c6f94965881210546fe48638b7216c4314480f8c46021434b81110ce603646604357837606f41ab47978c8a31846318e0d0e6b16742cc8ecc8db30e5c1db469b88b637d2322c59f18f2167c2cb859b18f63b32309c4410c61182e1728fec8bd716ac2da866a8ba30154085841b0115130602b84c08aa71a3c59c44ef8b9e189a260c02f030e081c046447d8706193c2b086f687ef41b487843e58ba230ea1b8c1271e7d023e204808f1fc9088625484a083d718dc93d8666829305245a4861f166d05263108625179902d62b48e88803b184c00e80b50dd62afc293870f19c102d600e8c7d016a31aa098c58b0e1d02d600e84a9157e149c00e84a9016a2afc37584390e1e302205ac4a9003a4b9c37580b5086e04c430792d308fa149c38781eb02922cb467541eb8d1e33aa0a4cb4108b63082098c01d016a108c254926e816b12a455f801d844212a4407801d224201ec322401d8292203c9848131044200740f58cc5193600c42e8845700b20f8c3d987b70fa21cec05a808b040232c437584c10b1633ac1e48714816b203c9848131044212a405a810b021a309c97c8c1a83d707ac664880e83d708840a4868f101e04c400e93051dde200484b81eb041a328c64941eb829208843478457095202d45a04149901e4c241eb8131044212a405a801d0dde1bb40df814909de331c671803108b2307402481eb19da18342e385eb19de0dc464e820500b24be41208c2903b2042c04587371dde40a436f8c37056e32ca1b8c4ef101e07ac67682b980f620da0f5c4ef0442203c0f58c9d224219cc254855283d713bc1108149198e116460e880f2612338c0988031095202d400e82051ea64be46144149844212a405a814907ee331a0a4c80f2612088425480b506e204c401882211e4e1ebc3b884ef0292203c09882b9193a17d402c81eb059a1b146958e188573203c0df929f0bd6182a0a4c80f0262088425480b5041a0fdc65982b90c1504c6098814926122fdc8248229197e178411084a9016a007437785570a9a06fc1fb8db319a230542e8845718761ecc40283e50d16218c66943e58dde1bb47dc8cd30c0624842e341318292317c11084a9016a04c434d83e507ee2ffa277c221095225921f2c149037e0f940218221095202d400e836906de10c47fb84ef0db23e647e5845918822ebc62982d718ed1b66635824b181d1a6e0988221095202d41b8c3f719c504c60988c6718b6010c1b4836f06e213bc7e54645906e154e13392a489df01bc2188ff701463e640cd83008987066c05143718442115c6298221095202d400e8371040610c4599437180de010c21880a30336315a098c13107ae1bbc37681bf17fa300430685c70bd6300c36c93108263088400e86350d1604c45fe8bf50b9217c422b837117ba13bc18287af0f6620143e8865709862f7c2a98bef04ce44822a9cbf5079a06e410187f317e61a9c97d44c38d16130a1b8c2210ce612a405a92f9254904c6037804307ae0dc41b78553037e10c40988d23004e08f608d90928443088411e81490d3508f611e930a8bdf1bac648423d847a0884407848918dd08f61108797101e1cd42f885ef0d12007411e842918ae083459c423d8bde172400e8bf30c8a200431386df0dba08f4601464597ea17bc2e4801d1dde30ec5ee86451b651e5e3cb880e96573ef489047978f2e4bf459547978572185c3cb4b2ba5e633e2407c14918bd1cd62168121087e010c33985570a9a4472322c429261d182e67786d925fa38622f7d03d162910b6216930c87cb331c2f3880f25ed08860a48ccd2612335c1108149199a4c2466b83d70dde155c1b9854d0a8a06fc2f58f4505724bc2110ccdd0db24bf466f41499886191439a8c5b0292115c22c8613016a0fc42ab854d07ee2cf460e41498c8a316c30980b502920fdc67185d1003a088464d85ef25f22cac60d41498c2602d41f8801d02922f2c22280430c1601a408b852b0139052632282210c2602d41fb814907e2155c2a6868f193a08141018bff19660f9424f4b3d809209047b4849e9657023c61d4965816a0fda471c0610212) (ReplayFast.packedGroup 6 0x12f46e9484d87fe3f9a39ac0a91f851916375871087eb072411840c1800a030472443db9b46343c0c18d8e87af0f5c4e6832313910f5e194832f163908860078f8e8233297c3288ab6800b0014290811880270cdc7df40058c8a229439a80130232001446292c71cf622ec1ed88ca800b0fd483580d90c8a22940098575214a20fc3cf800507ae08842c9484b86f2426239ac1190e6a068400981191cf622c4375856d1d9a161c44f92c707b621fa3cbc0ef21e9135e14790528233046445287970232229400284d68027004c44541198026222c08c8859065e22ac424c4bd2531046608c88488f63158463e479d8e2e443a364c4bd0b2516e61bc8321076d16c62c3884a8233046432288a489af12a459641198b1604640098717131d046644884d700261c5c08c80050b7216c43158e1f1c2a22ac34681211c19135e00284d7165917f61038d1e823316e42d885fc8027004c13c81188c5346fc3d84119823221222dfc3a30ebe451a1eac3a50d91046608c83d487fb0cd478943d58c8a229445584bd0b261f9474e887b03c315d4812411984e6004a068c4bd00c30e8496e40259bb638741298d82804315d45e5401ba0e24272009c3fd10920f541fe802110b2009443f80130b620784424801b013a21c40408c431a1500962df82990fd61cbc455811901a212a48e280610c86009208cc645114a0ff492d80d1095215d443a88b10ac216443f38ea7023237543218629112d16fe06884a90c8a491445243fd8c8a2294010885911560ff4448887501a212a42df85b10aea4b642c988b10fd20e24396861f0f3a132c335479d8ada4714380887f0d4a0ca437446c9866a40b2316c3a3228d170e69381fd041639521eccbcd1b9d04b6096837487ab19144528561020a034425483d907aa496c61988b11156164c77287eb0c861cbc012c6990c3e0092010c02101a2170c43885b90b6218ac00981dd00363e2c21f80a08b870ce419d83c90b72170c36880130b6207746e78e250d8a235a1fac6c3113d0a5e1d0879c82333a9c1fa88b0804b131c448402181a212a432288a507b20f540908277023e04641e48021183e23a446788d30aea41d432186511dca2382010c1190792006c0128013004209dc80480d1024216c40ee84a90c8a22942df85b90cd2213467f8e2f0c5a134c364411980360094009802104ee402406881210b62077425481190c8a22942dc862b052e23a446788d3109a15d483a83890c86194405388e0852f00942e18cff190a0ce419d829710a1213647488cf11d6234c327866f8aea41d21fec4cf01a30ff4295885901a20ff41ec800507ae10ec7f1889f216e21aa1fec89110c624221fac6f7070621d2068c645114a19bc06883f517ed03464298e070b7e0ff42df85b10cd6214c33783d707aa39e47388e81081603441eb8e7907aa39c420585b1004a006c009802104ee40240ee912711b9034648b88f1002600840688d6d1099214e45a866f1212214a45ac66f10c5214e47889170ca2246a337c3d507ae214c22285bf0b6219ac3378013004222d408d80d0916b225c1ea849e90a716e42d8862a8cdf0f5c00284a101b20f6424e85890c8a22946199203118612c446441198cde22d442985450dd60f641ea8119118216fc2d886689183496c23f466f90a616fc37585b10cde1b2458a48b58a9a00146604853800a49c2428c3bf078a09dc47746458c8a0014596484f9dba37523a3cd390e8e34ea425c0ef1665210e6b290c8901f116422b8d5a8f7b0e548fd47478816350a364c8f5125223f432889248c530f641ea92748bfb18ac648449f9be249fc703448d81923bea002c8ab0b7216fc343848d07ae0f642fe80050b7216fc343848d192e19cc24f88a48ba7174c2c9449f897a164c3f28e9d219221aa002c0050b7216fc343848d0ce6325c314849f109643242be883f0f3e1b2439ac52911491b2601f858e893f325c1eb83d901e6127c2c088a510d6432441f879f0a56164c25b88908c53325c1eb83d90c5203cc24f858510d6216485b889e8c530f641ea884b219220fc3b28629240e1994429462990960f5c1ec86290b0a127c06c912c8c53210c42585b9004a006c2e186cf10a205dc361814f189236e462587350e1d17f62c086c889370e8c6be43f5896e12ac49040058b72001420385b10c520014246890880c316fc2d8866b238a21fa002c5bf0b72203c2c088a509361614343824f0ce60f5c2e1884f020a30cc45a8d8522a2380c3f280611d3a1b3c71285fd07ea1ef43a390c9000922d62df85b9101e1604427868704ee1c5a427c80f0b02213c452480f8b7216fc343848d07ae0f64364448d8b7216c41eb801b00260f54246880f0b3e13342cd84c911821bac766835f0c523bc400188b49183166c2cf891d11823b342dc85b10c520f5c1ea92eb18cd23062dc85b107ae0f5487e92cb07ae0f54622480f8b7216fc34388a5122a1234339884f0952131c40748b5a1fa2362407c1b3114a164c3f287eb1d3a1d2c3978b41118206cc1eb83d921d2232440788b491830f5c1ec90e91181245624684a90ce6134445284cf099630cc64d8c210e2a263c48a4c2198661bac48a8c210b7216c41eb83d50c5243f248ad27d1229326e2df85b904ee1a1a64bc3d707b21624080849e992b199490348538b7e16c41ec83d524b6))) (q (q (ReplayFast.packedGroup 6 0x1324278920693270f0c38b498f832a0d124bcce171c121a3c708497390ee19f445349179f8e432240fc32d215d0f161e48ddc86b3427c3d04169838607146368c6f06e9058e456837d02c62154197839702d23adc44d41698a3a22b473d88a082c722b40b1888106fa148444d9249231a1e820b1c8ad02c6226c0b483c510ce0d6443e857b0a4a22821acc1c1038a06fc19b921f06b246822bdc56106fa0c8c60d8ee0878b058c87b889a82c722b40e081c5078a219c88d906d02c60eb419b88a1060e21f42b0881e878b15ec19b83c492273ba4960457b8af613ec456837d122e05141ca9197035123b648988ec923f15dc78d490d90aa219c88f8880920f15dc2b0858e91f715d4384485d842e19f416a4823876e208c373430b8616241c486832110b911ae273846a91ef247c47d88f711e7193447949278e121a2c2c849238b7616cc315491f923e249c3288922923f1954327891e9227244c327891092530ea41c48ed89193159c46440238382006401181c502ee46940bd4925a5be34346eb81fd1b8924866e08866923b193c45b491b915a193c439490b875649aa42fc8730176224a42dc8a7108a47e443b430b90b60c3c185885e90b7216c18a890a922f16ec0e085c50d9e0c0a48ac7a10a62400a36ac7171de1118e23183ba813b21bc36a809d020a004400f80cd038206fc6a78d5103f6354a36ac09d020a1b546078c0d123a0a1236ac1050022007c066409d813a21ba240c3931d890f16963887c813b120408285bb038217140e283c521ee0eb448a86d5013924560e08011003207140df8916878b2454082891b013b04140088019013a24841a383a5078a21540408be717ca3b62490c33523b524761d283c51db1246e19c8284922f4a5488d809c8dab058c3678306890321cc05d8893020a004400c81bf0382486c05080b7122e36ec1018dc51b1a358c22086d50901245e0088019037e070490d80a1016e07ec104822b1bae37646c68d6308821b5609286d484e30eac1384915816e04140e08011003206fc00f815f252a36346b180a11bbe11046808de30206116413686d511252426144928691fb1b144c448f5932625cc4bb864d12f123c62b08aba91df03f44b3412d8752160c8e192d722c20684375838921861c341e58fb302591136112844c91d7132c7f548e9829e08d2470c0f1203923761d780ef0359236638a8e1a91af0e543f887ab23f511ce259847291a712e42c948cf829e0e8c11a48cb84163852464c58109921682231c4630b1d23162bb91a891870df484483b891830e5c2dc48b58c864712458c397225122ae08d8cfe81570bac8bc4099a26224ba04ac099012a009a002c0ab008e0012452cdbf0ed61202445c18311491f3e2ec88a51ea21f3a43ac6370c1a129a429ce0b1b06042c68d48178afa0e8c7508e9d225a1c2406c867322ad183e30782690c1607ca002c0051d591fd6002918a8e4300148bf46bb800a484a358c005200d150e002854281f7001407d42db800a0b6a32fc005215503d600280f482db00140b64601800a1ac22f7c0052129171e0028f0e894f00142e34027800a009a1b4c4171fc90b461248f68854b1c3c00342a188963c1a048c04d1b9501ae300806720263bfc277406998f617bc152809100d24bcc44f801d0aae0d842a6836906de01ac25384a52572144c17f860d0946205c43a84f3058213c41508b1b05a22c7c20d86cb19bd129e035836906de0bf469584a709e2197c66f84151995197e32f841525dd197e27892ec894f01ac1b4836f05fa34ac65d406b86de01ac30b87f509e201141b48f9905fa32ec375870f0a3a1b4a1fbc5610aea44a42c78349246101a603485ef054a024444f854d06d20dbc6298c571d560fdc560883f074615f43b281a9028a222a1fbc5ef054a024444f80690a9a0da46298c571d56214c8ad8ac080d317bc1528091113e0074375806916760fdc59b85610aea163c3f28e9d18a62f9c6278c5700b2173c4299129257e1c0c1a48f4f0d120c021fbc5ef054a024444f806901b20da46298be718ae214c8358c7715820fdc4e786df031231cc27a8c2c86031584955406980d217bc00e836106de045c7e682c1189e315c616829f14f1024645585ef06020da41b7865f00da408404884a703261c8232fc5ef116a22c463d82a50cbe0a8435d930319751aee00e836f06c20b040ce8c4113e22f9c0c18c2c8cbf00741b7836105820c0430b86ed0dd64bcc35d84f10bc63e2c32f48bb89ea0b0a32fc01d18be313c5f38c5b18c631ac017865e916b17bc15284f5260d22c64558c7b0bde0a94180861711624bcc03548b186d20dbc036809103263db43f187f4915717bc180826904ce129a180c36f06d2185495c8dc68123024418081f0914b00bc02b808c913f0074452889f1905229600e8209040631fa44fc20903fe324a44bc897113e2d643268b5c913f19543278b9a912f2e745af865117490b46602801d17d62fcc1b4836f17de0bfc0fd82d0854b18c463342a1803a0a846418c8d054630ba150cc3905420a94618489180da3f52445c2fd164521fe01a8f5125e921ee02c912e8bdf17bc63d487590ea106c20a8bf490eb330c5fc487182363e8a3fad2e90fe90396072862690d73ffc7e9880090c7185495c48598b561b3a429c36906de1af417f8f3290a3) (ReplayFast.packedGroup 6 0x346c02c80530096357c2788e2108a61da43b6873925ea3f647058d8310c22c7a029c1b903be373421b8e1303fe0a8401c8d1b00a6357c2438059086e384c0ff8d9308a61da43b6873925ea382c21a84211659014e0dc81df1b9a10dc70981ff054200e468d80590b9e364c2788e2108a61da43b68f050ee21ce440081e910f6189c12781051c4a0f2482f8e190d1e382c2cf8d4c8073364c01c8045087213c47fe819b1eda028c43888db1c42360c6d580531abe114c05483708543077c6e684371c260a841e0cd1b008a0f02150c4371c2607fc0f180590826106c7008e0b09122cac3b48771054207a22a9c453090f13c4710442198ea31dc2108e19090e08a41158d5f0ff211c408f84678b56497c23384ed0a1b14342024487886e384c0ff8d930072078c3ea87690ee207a424482a1891600920efc4371c2631d463b804f03be101c27684e70782346c209841b1c020a842438e0a8783101c0cd80a30fc601bc705840f1c01077e027913d0bda077421b8e1303be081468d84391f46434c78341df809e17b40ee8c7503be21f41df913d1c3236cc6af903b1c4210dc7098d930782346c21c819b0fc6154c70543c18b9638945ac81f90e72200c313868f1c16167c1e04b598302060c1a282e71b550ae62fa85f11bb60ae470e4b419c1605f46c14b3b9eb6376a59ccf491c3910de21b8630966716047854b2d90c23802595c4f11b26114c7104b2389e21b7e36f8e20963f122c70048bf9c3a1a9e2448e0a8c7b122470e44bfa08237da15dc76d0f6a4102158c4bf0d4e388431e905905760ac46f58f9d0fa3083468d46a78be217341e686a70f8e06e45958dda897f0afc82a8e21056e1b7c6f543df88ae1a342f884150b9a0f7c31a87af0f66202440287d10d02195c25f83a10ac244a232cd0211c3a37ac1048dcd008611dc70c8439087e37dc70584570dbe388415f8fcf05760ac46c98f9d007608a445f8eeb0cb12c76036804308992c6e43f85fd1abe00160028d9288db0ce4369446588da11947a6417b801e002c0bd4b158c0644ea4f8c38321c524561ca91fb122a39424e4c6bb22a5264e1918872819f4abc1d880ce8a0b15e428246b7803a1ada4b9c575214d024600e809087cf00ec1f34929841a33d232cc5c90cb10c3e1878e8287fb0e941fe4921888622420bec40f02f91ad62b786b4922300747cf490d803a321a485c01d1915241600e8c8e853b0dfc14e49018732388a177c39905dd239e01d901889d70eb427548d58726438244dc37f24c9197e2dd865e90fb00747f84001840e0002226c01d2021033e716887d0f423a8474e80cf089921f61ca887d1dae1ae47d68a3e819f033c01f886f072a38b4375853103560364351c4cb220624bc0d281a30802030401383ed1e69157622584cb227111369628a48819f226c067844d149a12f45218a490ebe4a9a226ca4d255e226c71686eb097a06048818c61098e1f8c522808317c9033e7168389255e226c2ae86b5149a12f42c987e51d423a744628a3d019e42dc52440cf819e1bac26f912d24b243248ad80d9028a19cc35e9103089a21341b685c70d46129a450c4b9097a2ce244dc89b149214844cf489b949a224e25e888d8b2622063f28e9d258921f651d87bd148521ce623858e90b70c4442d48678dd64a3242dc2891d3d07162e085bb1ec1070e42d83c30b76216c2d988670c560e2437581c1038607140df83750792415c63248678712214437585c10b76070c0e2886706ea09dc34388e711a219f463648678786216e1c486eb0386071442d8c7906e9216e0e081bf10b637746e781fb077e37b2368c5c10b761a1c2d981c10b8a06fc368862b10ce1b147238e5903fe3a4a433c9010cfa3a4242dc85b10a209dc2e085bb0d0e219a185c8d111aa19f418548679c3e19f4468485b90a209dc1d289051222216c0f288e690b707046ee4855872a448c5834851819e21121bbc67d1c3d0c2e3688e9684e33aec865424d9da6376a067c87d0366214442d88a710ce12f4067824d10aa226a126c0b710b615dc45384bd10fa070c0df885f11260e3c2af915d049a45dc3f587f10c86036439787ab0d2a21bc339914904e22202067c10506161bac00881c3038a007c450837710aa033c606888d1ac12156428837b10e60ddc18586eb0b7616cc0e081bf221e264c42a8ed89143229c428885b097a226e966892090a32144443488d93260dd243ec30b10a217042dd868712e61c5c70f485b86162282428c8510dd60e241d38ed90b7616cc0e081bf10ab3134437862b227d214649488671252214443b81052512037c1e18d8490a30e2437585c10b763b64343897318d920d61bc885086172724446870d0a520c2c44388a710aa224c8a691110cca1e8404e8e9d10690c2e294888d0e1a04144e486eb06160e340e081c3110e229c42a914d072e1e8474e883522da219c485885a906b2204486853f036621da185c5bb0b8a20d41a086d1061627c46f54835813a0e3c44d90f7038606fc04e824d0c86221c0828397114e21f443384b5064609742be885b106a036433982709137221c43e92c7113527c636288809047187c41149cd8af241d2446c5290b0215a42d084cd020a004400c809f10aa22340418d1c84e307040e1827092530684375892893930414008801f019a033c3328ed70896)) (q (ReplayFast.packedGroup 6 0x1282047cd210086000470980391bee40847f487f7024238746af8d831c161a344714067804a00f66ed80379fd2448407c8265049e3f2c16686152002360c41284fb00da07040008e131122144c6c98dab024e017401b8deb1b8e061414a8159004e1d540218f051e42373201bcfe91abe02a401c8df7006e0f3463a8b1d1f46373408281b7001100960008e13004a3734021803d040637ac0338e0100de130a033c0391bee00946e680011c2600f423b8e1900ce357c1f287af1e6e080c6f58fa31ffa04845a040678002384c01e820310e237aa01ec0251b9a00f4029c4771c3100f60128dcd0002384c2fa80391bee173401e862710023bbc1f28d5f00a6380408d8d2280a700e46fb80011c2617d42e687ff007b00946e680430002384c01c8df70d1e382c21681211c02028401e8eef07ca357c12092a0807b019c3dd8fae804b000470985f5007237dc0ff803d1c0204244008fff004a38643478689117d00960008e1303fe00f4700806f0212014c710877303c63f546c9806b1bd63ff46c1805f004a1fec712406b8002384c01c8df705763c82029c0391bee38ec7ea8d92809b00e46fb8e2b0f7500f603380391bee0004709804d1c1604847d7803d03fe1eec3e08f050ef21f548228229049e09fa026c0391bee00f40008e1303fe173403589630236045c6af8d83060a3e840be403b92323872000c00103a6346a000c0391bee000420b901f1c1500060008ddb00b200e46fb8031007637340fe901f1c1621fc6af804d1c3a3d4c6c1811500a640547008ea9011e093c70c824904fd014e0008ddb0bf607f401c8df70bb200c40dc83cd0bb6177470c8e2106d2115c34586350f5e1ecc3db87f3100a1ca432b86a903a101360008ddb0076373480f8e0b007237dc0928e190c620da42178b2d0f5d00ee2f090151c0200ec6f590351b2617840008ddb00b200e46fb8d81203e357c705810d1e8238747ad80e90f761a2c77786311c32389481483c91e7a388201dc0011bb6016401c8df700620804026803b0eee1ce43df808d030e36ac28c811c809b014c6e680391bee101c2068e010c0e44ea01dc0011bb6080402c80391bee00c401d87af0f6e1cec04681871b561464596403b807638040298dcd0002376c1008059007237dc018807d009a360c01284891c16214c04580e11b5616940aa83e31b26115c6408e1881c300ec085404d807638040298dcd007237dc2458e0b1b02357c22c83e50e3a38646408d928077014c6e681bf0002376c1008059007237dc01887df208a3e0c6d5824f059a03843e0873b007602340458d9303020414026812b03be0b6c5e041df80a637340008ddb0402016403e8853004a10f458a40e180022cea029c05301c21cdc084ceef021104767ad8e00821300e425f40259bb63874012875081c300046ed8059007237dc02985fd1b26080401884c11b56146470080011bb638a481784f51c41014e0008ddb0402016401c8df70062101c20684171c02382c3038519091636ac7cb82cf1c4240bc3b4877103ce1224012403b881a2f82000d01f00a6364c01c8df701c2346c705841703be04746f580011b9a042401d8fb51b02360c6af805508b20224473873683bf3ed4429411d81c2346c78c8dab00ae00e46fb84170212014c6c9803b01121cdc77790291c4204746af82632082373208ec0391f2a37da084c0e11a36014c6c98189030637ac78c8daa81c300e46fb80531b2600ec63a891100da373478b824f01c2357c7da8d830152184c70584590212408470e811d017a08ac70c9119080e10cc39a8e00823b11642ec87410e7e201c3d992e3006a3864203911881c301b408e8fb501c10476220811c81c3360c70580e11c0210cc7f440e180a6364c30480e108863e5c71040e1807237dc20490290f5e3cdc2fc8091a0423872029c0531242346a029d01f1c1600e46fb8c7500fa00c420b80e11b56015c0298dcd206a024415f8deb00e638840c388530baa022439b8eef07c6115c22c8e190496357a029c0e11b56407c705807d0c1231d463b81df1bd63ed46c1805303e60b9416f8e2525c20ba46b441df807237dc20b8187040e1f3a070c0e10217146470040e198ea01dc0488dcd1e3237ac304919f03be00e46fb901f1c16105c018807d0382016c58d8853011638ac39b4053821600e46fb841704d2387402984571fca1a2c07041e980aa20620efcc7518ee081c6e6804d1e96357413282af1d8d014e7e28e18807313cc01c8deb086e2c8c7094039886e384c01c804f8be60ae47004039886e384c6c98c7518ee014c6ed81e91a3600e40168dcd009e17b480786b7089a36cc0ee8e0100e601dc6af82370826360c6d5860f020e060c59c403980a6376c0f48d1b086e384c2e7820b054220dc70e81df0072108c21a8e011c16016c45e41df886e384c0f48d1b0416364c0ef81f90ea900e60298ddb03d2346c15088371c3a10dc709820b0072357c23a8e190d12364c27781f910010a8621b8e130416364c03d80771c0236ac209888b0e6e07e6782855283d3011421c819b1fdd00e624380531bb610dc7098d9308a61da43a980390782077e20384131c023bb47e588251f6e36aa01ccd9308a61db439c81b700a6376c01c8d1b111607e47128dab03020f247ed4053886e384c6c981b903be37340ff82a10072) (ReplayFast.packedGroup 6 0x3b0c44d40598a8a151c76c40379d3a3a842be80370351014e25e92d8809f1b14000404d8d86000200fc01f114d01260a291a6803f007c42888ac808f0e5c461401f803e21440b18886803f214400f8387078e16cc2e086691236386a00fc8510b8216ec2d9804f00a6016402d8ed90d0e01a40238669003e22e48f088b6803f15342a2884500223aac00f8f6910be307432788f2803f004400f80cd22e1011e02785c10b760164343804711a219f40b4404780b2013c02d8ed90a9a014c02380690aae15142e085bb0d0e21440e08049113e00f402680650c9a1a2c033867d1205019e2ab854d0a8a131c24e8479084a335a026c5c10b6607040df86670492131c23d849d084a109c67f404987920122023c8b91166011c1e4804c80b70164029804f228a068445980471171016602988510b8216cc139866900b2068448e8c6880b321442d985c104e619a4029804f03823b6402c805b00ca193c0d988b680cb243464e81fb1965016e0d988b280b321442d985c104e619a41e4804d19e2193c466405390a216cc2e0805304e619a40278845013a016c76c8c7918d20f2432788ed00b2315202dc5b30b8209cc3348c7b18d60f2432788ed18ae016618d88cc80a7069c02788450b8216ec2d985c5067e21dc06f8c23184a3b62027c5c50b760e9c1d281c507861b44185404d8b7616cc0e08ca7120a07fc3158cea8093070400881a11db215346538905036207f40c88c08808f17042dd81c1037e1a1c33e803d1db232d464f81fb191100f64858cb703f6328201cc561118500de847915a804b0df42b08f86804715bc38040158d860b2c840400d85ee0bc41ba4009824e017438d400580ba02a40044001807237dc0008e13000a101c2058415083238047058d1b001a00dc216824c801b000470980391bee001420c8d1b082a382c2058e01001a10b46e6400d801a37ac0028407007237dc0008e13082a382c2058e010142106468d80150326065c6d58d931e421da43b88fd7007900560068deb000a101c01c8df70002384c20a8e0b0816380405084191a3601bc01b81211bb63f3404f8d93001e3c843b487711fae36ac289848b104d00360008e13007237dc00284191a361054705840703361f8a002c0391bee000470980151a3600c40248e0b008e37ac00287371dde3bdc982830508aa38646af8e25049219b437c86de800b011c6f58001007200540128049088a382c6fb8d1b0062003470985d11252360c6d5800500b2376c30a8267233d001600080250072005402484451a36011c6f58df71c2624a46d585130062003470585d11b06023497a81810312357c0118004808f00040128039002a01242228e0b1bee346c018800d1c26013c047804d1002200c77787391dee4c14182808b08aa38646af84b5008e214a026c0151a360004012803900921114047804f1c1637dc0068e131ffe1a3470e93010002009401c8015009211146fb8d1b00620034045849910a501260128429007237dc00a8d1b0002384c700803b80b63ebc01ad2ff0f75005600680391bee000470985cd002a386401a8e0b0d1e115c07280011c2617d42f880911bb500d621f8024802b11dc6e680151c3a40846ed804d004a10c408e4015807237dc23b8dcd001a000470985cd0be221ac0008e1300920092006c0250002384c00a8e19007638740068d1b006a0126346843f1c1500360248ddb0002384c63a8c77041a082c6f5800d1b9900d600a8e190092376c01280011c2600e46fb806d00a637341048deb086210fc0cd8e011c161fbc6af803511c61ebc6c18f3704ce3ebc05580651b55014e00a8052809300040248e1280770004709803b1bb6012610281ff1a3611dc6e6403b8002384c63a8c77007600348108dcd0416346a00ac025007237dc0008e130b9a00546ed820503fe080c68d8dcd1bd6010c0cd8431087e1fb47008e0b1b061a3c22b817d11c61eec6af8eef04823e241f382b71b25005601280391bee000470980151b9a082c68d9021087e38741ef8e0a802b009401d80391bee000470985cd18ea005441b8e1d0be21a2431a8b1d089a346c0248d5f07ca11743d787b30f6a3cdc40488051f72195c11482b100d500ee0008e131bd619643e840158002384c01c8df718ea31dc00a800b00e601b403d8d831a3638041068deb201e019c12082371abe183c01d83e480cf403c0ec81dd055616ac2d68f0303e6089c305400d8bce090c89e81db001a002c15a82ab03ee3c0c2da82270c1607c2023c0391bee000470982d1008e40346c94025804a346c01c8df70002384c97f80668143000470985f10c79019e0128d1b0002384c01c8df70f76202c033820d040a082c310861b1bd6376c6e6806b18ea31dc8909023049e09a411f82b51c3a42e434086351c31023e02c80571bb63bb46d540678e6e00e46fb80251a3600c471280670302023402c805700b6376c6d588631c0101ae6e48e00809f00040278e1280cf200439b80391bee000470985cd00ce189c2f985f11c0201ac70e40678e6e00047098c7518ee18640338e0100d638743468e0b0b3e14bc387856d206d01ae01c8df7004a346c01880011c2612646c185d10d4d019e3dd80391bee00946e48d1a804b00946ed80671c02023c6e6806d1faa364c050806b1bd502860128ddb2042019c0cd8ffd0fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x455a22bc08106fa2aa455990c1065e46220eec1dd0771111605b864311a9108619f84210992159c04083b102cb1c445cb411182ca0442004c165001100160b28004888305943c6443382ca1f1a216c1650f35109e0b28724884703640a2902688430204559842106fa0ee43d18ea721822aa2210c39314dd02064d78081152d10767fc81768813139c78543d1902e0f421f3c083241d0f4656c8b0315ea19f491442118a4e01a200cc019093d0206559833f07a210244a78a33102e1d6c3bd882907ce29741c1864f0de61a9488f821111362a2c0f18a7d18022ff45248133028a0204198818a8423292404083310c420842204c33f1566458406c81b314de19f42048a5d0706193c10b808d013e3e4c3c44409a2c2149c22585830342159c034855b0562139c0658efa87a32acc4a78aa90c9a0f4451983e71552253c52e866d01a623e21f3d20104e629ba1e8d16101b20f4433e83e58c9a12d46d38695069a0d2475743e381063bf21efc71111910f4e753853b1e7214dc14e43d1836629ba1e6c04f17690cfe55883cd03660cfa1e6cab5129e0f341e7c4bd15650f362b08ab300c229ba19fc94f067e0a8455a833f079a009419f8a96879b15d42b08aed06fa0e5c29a433f867e2ac21e0cbd901fa2e7c5eb8b6905522d121b4c3c91b790cfe19f836904e62ad42bb894f06e329740298ab286d3253c19f8b050aea09cc1b4433f929e28cc55a833f22f629ba19fcea1067d0da6567805316050d4e2b08c3b120d0d3e2b081fe867f1f94483430b9c9a4af471c430587aa3de41fe42f78ade3b5c22586650ab613dc8db42e9896e489a16fc3971d364092096c58307520e243868629025902f601980bc85b70cbc12342d3865e4a62168d15122d21fc20c9c1931e210b3e1c98dd2859b1fc43d5825085971f948ae404f8da6013a15fc58b23950aee0c990a285730cd426b42af816e190c47542658b1203c42658fba849b131c8ba42478c9e27c2103c217013d07fe61d858e82cb081c44e81ff11460f341e781650a3e14844478857097210742c987c30fd1059642381ff114605942b088af0dd6157c44a8207113a0f34115d10302d206940d18c5901da0932109c0f302d107ce33980f30ab905960ff88a30aea0f4c1e8816503e6084c12388688427069c13241f382ca22240ff88a30aea081c44e83cd07a60f3c1e885a30b1e0d4c0cf87e50fd635f44348e9d0f8a19cc8af8857083a223c0f98879204a22a20f9c19f10d20f341e781f3020232f421a84a082cb07fc4518575057221a4103889d07a60f4445885a3055e0594197885682cb161c0b28ebf187a0b4c4414207840e21a411582131a52220a109c57907a60f3c109422b8456215a15cc3d307a2091e0cf85a2845708ac0a7886902a2220c1d68246855f0f4c1e8858f055e1f941a7853c856f15844898ee085630ac478542b58f3e1b22157c3d307a221cc1a985a2845708ac15742ab8d860aaa158c4e3021108ae15884fb056a08ac44442b5879e0f4c2b985010fb21fa41d888a90d920992158c3cf07a615cc28087dd0ece4962157c1ff1145042e0a2810a85431c540034213873a1b2c1094263890613a20ffc1ff0a3a227443482078746081a0ffc2630542147496b8145113a07fc3ec883b0366485443c42ab86521b92150c51d0af22272135c61f0dc1098e131888884cb211c4448ea510d1098e28e822b84562272126c3ed004d065e2258567034216048a9810122ae065c34292a30a2e01a42ad423f8d560c8c2b18c02813b0b3404e422b872e081a04ec6d30139081e1e983cf040d084e3ed9080840f1b0c84085790fb507fe1e983cf0d86141a0fec37d182d07e6321917483ef1934461409b8136048a0f9c3f91139079e1be91dd0db6305a0efc1bf0fb220ec96241dd902e1e820e8c3851eb107167348d43040239520e1c1c31cea103473e41c38832104c73741c1899220b20dfc5330a621b0c27f41b98d2e2054864418d862e0c7418889ee80b3377c6f2840b1bc1006600c805882231884040833120fa1a5c0c681110426084437486e70c6a19e402e85d70b5106de397877d0e96188404090f9066241f411582128043157c0104197899219c20c9c7a90f3e1e8474e83970aea15844938038832320444098e9d1d4e35e20bec58109923f820b6c63724c5004600889c882d300443514095802202520b1c01110e9030600880c082ab004492a412b80221fd2092c0110d75047600886b0821b0044275410b8022150a07dc01101f5042600882da81eb004407a40e98022444a072c01102d903860088600819b00442f740ab8022171a050c011094d009e0088026813f0e8475a409d8d8e0002048c82f0122394c0fe8d408123082c0ff8d2c811f3c6c7518e98811b085c12d406586f2215202cc80f1aa90046008886e803f43044148e9d2195004600f85c10b660704046808f0236004404881c304f20f1c1e1866900b223ac47b8c6900ca3b62048c0110b7616cc31581c1037e057c19688868033127c407869a802302341e4801f011e045c09085c10b76004400c87110dd6066c051834708620e3449784a104d63b62047c1c1037e248c492408d838206fc4918dcf1c2a07fc6ee408b83f6395203dc3271f0901ce7348e4d03fe38e2035c5c31a4e38c41028e4280cf15d4029405b8776) (q (ReplayFast.packedGroup 6 0x463a122c489048915061cb85408b4b4b341dc4539894e375432a85390f9515365018a0b094e276217cc2f901e2452c2a682d3135a269c362855f09ed153617c80f122962a542af83c28a830df419792d089cb018454d44d7862e42741e8c3bd06f63cea1e1ca85003715d400d41639eee058a17cc28103e3139413981f085e719cc8c742f18aa20f420f8c52103e2135a11bc3a5186907c60f885c70b8a0bcc2c584e50e1e08dc28f8630846f16b487b858507860f2437583871f16090c11b91410a9a0be40e882f10b4a389c2a08fcf0e01171e0f884e50b8a0f2428f8631014a09ba2e2c96912c2170e1d0867d007e35f22a1c55f0a85170633e8bdc89871bbc91541f18a3e07c426145bb9a3a08146ee42f38a3e0292176c2ed04890bc62d6912105e60bc42dd41f189ca09cc0f844f58dd613d22ddc5ad1fce40b441b8f77207d13d62b68e3c83e3147c0f8449593ae07844e3429fa1b6293a0fdce9d11f507c62c584e503e2136422a83c900d208a43878ed703f613d488184f1185631546268c59053e2cf20fdc6650896090477291c50f7107c60fd84e507920f0c0f88e27245e18c4034858b0e1e12544c688a10cca3b5c7c591c51f9d12562c2863118c2378c7028d15041a137c2b684970ab637ec24a84130eea38220f8c5850c6213948af91c3036243dc05281f104de22846f18e050a2a1b7400041fb89ca07ec29080a4884f40846bb41fb8c620f241c382290b1633ec12082491f1622847028e071a2a370c2e492bb1e621db43da870f0ada356438084f11be105c653a8ee114c9057e2c2815f0942152428d86cd02e1057e1fc8ff48117057c04582032411022e6e281fb1bad01ce039808b0406082471841c5838a109c69a82051c99022e0458e428b6b061c68245b38b561c9a2d6cef5219e42140f890dd23d105c60b886868aaf155c21d80688b5315842af8b848b4b09bc7c59121003a08dc006851a8aa712f42598b828a9b00741c38237208d15161c08a9c8a8712c4030453d8ce64a4229dc58b0e3244da28cc4bd0cdd145e25e84b3155914062b08a9c89ef15d492544e58efe135e63d8c792206147c25fc58b097d130e2c5806918f2440c25fc98d1715127e24f84bf0816305225fcdfd0832344a24fcdef1be6104c68844998346139222bc341031a4752219c57722090636219818d065e0c8c4f64433831a27ec1948b90884f12640e2441f868a0b1a089c5930e9a044a0e1c1c30e8d0fce881917300d10f4624b851a879f0de494243c18fe20da63d58fac852b0a5443342ef8d8a0bba19cc6c51eca4272118c07f04e6253c2c5820f0102443c118420f810201fc3868ab106d201fc4a783c114ba2acc25e849f074a0ce452486211a5228cc2c983a30fca1fac01b90530efa078c147820f14f90f064a7836914ba2acc4d784bd0b261fac0db8a4886d301fc139807f01021c344a78ab1156629bc524867d03c212f4399428b83c212f4638423188ae2ac210dc32703920da20cbc5930ede07820acd0530fc9032e80290ac80ff2a5c4a7807f046202040ac80cb083e2972065c397089613242c085690dd63b5c3329111215a032c06185e90d5e13dc35c9175034614041dc87a10f4e1cbc1e886410cbe02820acc07f0462065c040823100fe0a0422585810ad21bac0d084c902b1065e293819682b33b5c3328f2281733a841bc83211d7101fe5598aa9129e2a5c05c807f072e226425a824f135e06cc519819f05161e843d38ea11d3a1cbc896925922b6135c06e80db028a1af491686bf0d8a004c2808a7d21921b0433a8433088229243ac907d02b2194410d428b87760cb4524407f929e0e5c44c807f078102e65598aa9129e2a5c1188a6f240228cc05c89af20da127a05cc39714de4804519867d113212d48a687a10f4e3a74397853f0e0a135c34a867b09861a5c54586bf0c86185c30f83ad08662a843df84cd07e63cac77c897880ff15f425a832f229a09743d087a701ba036c7508e9d0e961cbc92c870922b6135c0a386790cea1afc219842700fe02e4089421b84360a2c3cc4231929e304455983cf0102253c54b823114ba0e5c8fd82b50f5108c6118879d097d14061bc8a7c897f12f42808575072e4a6c2c883790fca1fc453e8e9d0f563e341dd86bd07823a840d49155028a004c54542318f3a115a0e6c64b039a08c20e5c1cb039a12fa27fc62120fa49a437143cf89fe253c1e78a968a0f04bc8ce42338176194411943cf879e0b4c4d745018abe2aa222bcaa90abe115a27fcc11129d13be331865d014113ae06582f689af18743248698898719dc323869489831b145d444878d8a2eda23ac6c5164d02060408ab488e7231475087e50aee11ca1b8c0d308ea3582040c3710a5202021e0c1b314650dc65588e7b090e2a5c4a7837104e60f021b8c273129e06cc1b88577146512fe2138432894f15842c88ee91ba9127e369922d00010c365458a7d061a292224cc20d1a5d121e4a782a5129e158422bc457156511e63628b7288eb2aa405d8a5c88bb15dc39888c488af2ac40688a6e836b03640da442180d21022040cab5010226ba027c04f13fd107e1cb845d23f507e61ee841e81030cfc040842108ae07e41cb837d077211763d08817146507e622e86730992112c0cb837d14920e5c19592390a6207e4461445d8202) (ReplayFast.packedGroup 6 0x4922055c0050b161c5c05580d705e502ae00280ab0297143c54a4005800a04c605589ac800b00140d980ab14620914098851f131904c62c585930fca3a840248131092a49641fc83c9014a052a223c9071dd211f2055c005036602aa0f3c37d132902ae0f380ab1339079e2bb80ab0abe11840f381f10a82111a0f3c0ab000a11443f28e9d219219cc0f384ab0962094c50841e788ba02ac22887e508c2162c38b81e718f23834024848309e9079e22887f10f5615dc2af854d0f7a079a230c0ab048a1504122855f0aee16443f5872f03e202ac4d089b30ca241f44cf44478b221fc43d5843393421ef44d441e7874615dc002859120ee1f9c3f88ea70f5609d42a681e713bd05c625984a6821f2b4c32a8b0a815710cc22384b30fd61cbc3a587e70f9205c42af858b0936043c24d800502e207c43f5874b0efa1cbc3f4875d0e5a02ac22384b3049e118224dc17103e21fac3a580ab088e12cc569912b158911860888abc888f02ac3f5872f02e207c44af89590962194483e8956821f02ec3288461021e1a54223853c826304c426c40ab81561f940b881f10b16034c74e8ea1225a432406c8673009249341fc8483014a33ea055c7e502e2162c0558717092b04c425f414b9bc6061c68a40ab8aee067c3f28e9d1d4205c42af8005049e13ec2c589530962496489690c922b605140a5814701b219cc35e8551109a49341fc84bf0e1e0e2405543c587563d621dbc4b10b2505c6122845d02e20f141db417188ba09140b883b7945a0cbc1db41fd8f7a294a0b8c00507561174122858b0e2e1144179828f01ae1f943368e1b02e20c2482941718fe21eac0b88a6303fa295a22ec275000910ce2ba843288a315dc219c55f0b1d0f1688f8a85065e15dc2af8f810b1e1fc43d58a850db20dec52a43b78aea157c2c787f10f5628b41cb83b706cf0dec51242f3868e37b4178c3d7064a3e12113c4b1044d0bb6397907c857312c4328907c853f19cc129c0f30b89091613b8004844f15d48388702832f12c4259898082e3194483340b38ada13d426180b2803700fc28b8197155900160028a6d000a2ab40f0883f0f3e164c25b851f153d001600d84b10966254c122801b096200141138171171e3754752883315ba1e7c4834245803612cc25584a90abe09140f8896d12e20e842c283f903e235f495f82f321f619cc35e895912de155c8c7843b1ece06840b982f0848b006c258822702e209e45aa41718036089c75283a1096212ac254855f146e0bcc552401b800a006c0b88253048a02ec14f8b8f0ca22e3c2af858b0b2643b43f385d301b21f243398461088e493214fc55f0a710916129817100360014122898284a705c400d81f114a105c61138005003605c2122cc371ba905c60f8855f0aea01842c887e71d4e091422e81710b0e29842af85910fd61d2c05d85ce848b266c6ea897682e32c2c6ea8ad28037173400d413187f2012200dc5930fca3a7400d8631044e04c4752855f0b7209141cf91ed0866051414f8e0d0b0a16b41e2825302e2387a14fce0d1bda04842d68d1d038a0ae2122c55f13463e0453341719056091200dc631044e04c475280050abe164c3f287e71d4e09e433685b9003647b40a28171066a383470a8e1b112e04842c28d1d05da3774102829e82e30e940b883ca8573061c24a401b8b261f9c75387e5074a16e415c801a85db4484176417186b6414a098c00502610176326865113bd00de326865115a9006e2af8170800b147c002898d0b16136400d81f101a617444a9401b8a3e00144c6858b09b207c42af806101a616a46ab40058a3e001425584b1154900162af85750b1e1f9475082271d4a147c0028a73074235f451b8049225a0ffc200825303ea0f1401b801b151d00162b6855f0aea163c3f28ea11d4a161408283890dd613ec03085b9033e126c8c3855124b244b433986bd07fe100495c805d01b207d44d18f81028e02ac27a8499227206941b68367023e009c1838c0d005223fc00240ab8ada157c2c787e70f92111c22885a301561a7438084dd0c861d247fd84608bab12c4259895280933a74750858521d24964024915a8aa315d42c887e51d421614874918724b201262a880488ba33c046ab45cf821e03647c845cd844e15d4267855f0b221f942728ea50b73157c51b8061144d16a64a180bb14a115161d089b68a8312c4259893a8a1f39ec5574339873a0ce20b1c50f02c507461d281d0813b13ec04e44f786f21512118c1f104610b4e18c8900844f0b4c113851f05f32a7c25b8aac85a319f46be422789ee0be42af82d0816702cc11344f785a612ac28f89aa89cb0e8c27242f9952a0b4c25582f889cb0fe42c28ea11d3a06ac0d480d9028a463c2a48673235a146a17cc51f15250bce8758d7d01b20bca070c38d01c21bf2169c2d309ca16e417c85a9134615042bb85910fce1fc427b8ea70f56079c53a45418a822b7a2dcc2d30b7217262af8a6c8b730b4c27285c9072a268c2bb85910fe21eac2dc82bf14c9172616982f9144d139653482d38b920b4c272855f1529057e1fc84cf125e057a2e4c5c90b97157c4d645c985f217242e58abf0b9a018451045cd8b920be42e585770b221fc43d583930b161c5c7d680d700c227e22e5c9bd0abe01844e145c99406157c0308a088b8f193401c45c5899e))) (q (q (ReplayFast.packedGroup 6 0x9a08cca99007a2adc08c8275053d03368a188e106ca05740b0811d019a424a0d7c7930f0e3a7433e902503ca0b542b8825906aa036416c8145035d0a7e211829f149629c454682e18cfa0946128853e853f44cc51a411982322ada129c39705c104661e6811923b2094c8cd8797065a2b0a129c1b3072e0ed43d3872f15a22b0c3288621215e365c3498b01053e2bda08cc3cd239e47641cb83b50f421e9c74e872f219219cc08c8252879b0f9453891d9156e0b7c2b885791d7e43cc1e64253a39e42bc6cb8ab104a62a8a211d1cf07f309c453843e594e22adc8ec82df0afa28d209ec563211504e609c813d004d026e267809a87a3087c84941bd8b8a18c20ddc1bb037a1e62156c57f0dd615a4156837682af0c440ab43bf874615121bbc5690e1a16821a6c1d5004d0bee427908085bb3e64091425b862e14fc42087ab107a1e2c41d87950d8a3cec1a6834b04b6108c16e426ba58a1b0c41d872d04d50bd6256861f0d210bbe29f831707a1094641e878b10761e5417742338f4248fa0b9d28304a1056e583867d02b500f601e89b0813f0a3c164403d807a05cc04f870d0ad22e5c2668232855b121428542338e1a02d4861823b04861f8c80f899f07121bac37d89251f16182c1df82ad0685027e4d990c3016a178c33586370e1a08cc04f837713c5027e119870d218602d42f1866b0c6e42fc069809f1ade19f44d14233935a1c3413b80d3013e35820b9c2f5136626a40b9823313c60e4c4ed837b247e1e843c38e9d042e19f416a9081219602344fe8a1323fa26f2119c9a102e60dec32889a3042e48fc46a82df0cfa1e8404f857d05aa267484389a682e726a44d682fb072e0f944ce915302e647ec4d04173828a0e5c3d087a31d3a1e4c3c1908100fe05cc4d0892b134e0dec11986c5062e3b021f2c397091e10ca17dd05d133a0e5426884330f421e9c74e872f210215f44d089af0ca213946cb89aa85eb26cc4d483e505ea26b417d89a307f20a0c24d88410f5646d44cf449b8726420429f8523137e421c4ff43f9934609c4196899e87cb26cc13a803d07ca280c4e88397236a0cb431087a11d3a1e4c8408a1309360fe44de449b843a06841d7928f22a6219c4fe8145050e41ba1fcca03072e24dc4e891b50f423a748408a1300920fe43188a0d014a021468b448f8f423a74840848e87cb0bd429382fa871f0e3c33185dd0e010bee17d89ab095a0f944d1861f0cfa1a5c4088e9d23e6123e28e807e87cb18c430f84d11c090bee13a863105f626ac30f859f1c090f5e2be82de85f712b425a8934852b08741d5829485eb00f42938569071e3bc483c82431b9e18c40528e151a3a082c10ac61f139d01ee03d83d683d70e8426e403d83d600f438741eb807a285450f8a1d0c9a493c01e8007127209e424d403d935a126c4d989b5007a19b410a864d03d508564d08dd510523a7413b89a32196130a0f5c0d31ab6027e49580bb134100f61c3827907ca285c27a89bd03420ea48b092d701b207ac24789e30cfa0f244e8851721ee284c2bc86c3013e000410a82fb0ffa0bd401e83748a2f27444f189fd219e47fa247c4f5036626f20f5c3e504f213d44de827313c6458450b867d03d6387c2478e0d0d1e3dd470a44f5926e285c139920113c50f964d989b504f213d413989a30cfa24ac1f2899d01b245820f5ce1b03d6387a27ac27304f2268c900892a89873a944ce44ab868a468a24dc9ad136626d42b1864d008e26a20a8c151029e2b9a231c55312f911461978462829715d41ce86cb093614cc894401b88a2006c0a5803b0b161c5c06b84c31529006e22884ab00762ab42ba8ea509ea14cc01f801b14da12f436185930fca1f5c385850289eb00ec5568ea525821f9474e81e10fd21cb43ae87eb0e5e1df43a5894d097a044452344a78ada2192230c33108c1052e359803b029600ec05584a709ea2abc01d92c10fce3a9c3f28e9d155a078423e8a5b04e629b227ac08117a22f3c7528bbf032606cc5bf44dd8cfa42d21cdc39b0d8e1bfa24dd06102a2126a261d2c714f512fe1c28c348957114401d90b71461129e228803b0d664b043f28ea10c5a28c2228c0ab00762aa20adc765107e056a21fc33501cd10f61a28da28447088c1e244358642212201dc03b0abe02ac214843522ca292221ac55f25521ea2214c6c311610a9e1bc81c924ce0d541534061856e2df201dc45100c2162c38b84bf1292101c2598e0d087a10a421a843f1c2a380c6fc803b1a39126e36590a0806b00d45f1406188a217541b8849b094e157c2ba858f0fd61d2c030912b0fce1e0c3f28e9d21020d441a48233149901862af85750b1e1fa4396875d0fd61cbc3be874b14c201840888a3a894f157c2ba858f1282254c32887eb0e5e41f449f449b8baa09cc1b8849b0aea157c2c687e90e5a1d743f5872f0efa1d2c3f28e9d242a29cc0888a3c893709cc2af895300c2250a24ac6a5212204cc82d8a3c86e302ac4a7820f04620dc2176c2ed0fd511863618bde88a311842288ea50ae6157c2c787e51d3a41848438bad03c206cc5b8446181562a5c75284518156157c24a84510abe233c51b84b108c112562af84510abe2acc258806104ee29ba230c55f119e09dc2dc445d8da60132228ca97119e28b21acc6c3257d04c61cf88e8815702ac098424586b2) (ReplayFast.packedGroup 6 0x2e62c58d3107721e8474e80b921020cfa05cc58b07621b5c0d09103015501b6365907680b70dec16f40478d561b9440d881d0fae3a9c8314009801202cc387822e80132a6453f80b300122ae2019c4cb212607940914009808e002401980c904ea15ac0b54033801200cc18f832100b603bc92b831280b7297c55b832100b60e4c788829b0f45016e0d383cd16e900ce55b805b14bd0026004827506f22adc2118a34801309f40198ab7072e28d41bc83b90f423a7402380b90012297a019c31f149500261bc83b90f46067c1ab878f0f061e847508247122a193c2988a4b07a60a9c1fa81ab043200cc00481270e9e04d2023c0b300da011c13c8277161e2d2c5908b3f162e2d241bf8f570afa3a945614047816604645d18b99172a158c22b8046823302cc08c806d027a09d45ea8b0f16962cc459f82f506fe0d6a09ec0b3023204f4036c0b303d601b413c827716da2d6c5b38b5316d60e047ab857d1d4a2b42036c0b302320bd40368ba317322e541be856308ae438a036c11905ea07ac059806d04ea2f545b68b6716c60e041ad406d82320bd40c080b30e2a09f403681c704860d54507823f210e0cf418582eb23e90d5608c82f501661c541fc8e6a80db046417a80b300da283c1bc86d90f4208fc843839705d62e045e981af17650bae1cb83790db21e8405982eb17b62e340d78bba847f283c1bc8481072e08fc1aa406d82320bd4059871507f239ac1fc8119030202cc2d9806c89032f6c5e38b0904e22e321aac35517a50bae3268ab683d702cc114866d17aa0bac13b8481090a2e8c5cc8b6f17420e0c0f58dd4890b02cc1148bd50cda07243878e4489033684827822f20a20f2410042eb816608a45ea866d02321c540c082f51cd60cf41758e4503922e8c5cc8b9516ae0d6e2b190e285d741548288da11b3e3a3c6a48183040a36dc1758e56864b0d6c7a14203801e002c0bf420189020804101820d1a59080672982011a8104f6192813c8903399469982051c95115e5d1864d17410c965a58b3f0c9a2d2217ac32505ea2cc2200c07902ed0f5e56883d715c10fe608c8181068d0c96192832b172904f65a58b3116422cfc58b839306fa0c8409e406d8c861c641fc890f0fc238e47348073041607d40368d3487f32d2c5988b2109022c5a1dad12119fd02ce05982790e2e035c1da827901650ed6059827508020ed40c08456876b0fe41da908715dd0ed61fc84010302243c55b8a7107761e8474e91f3076a4a0457043b586f228d487b83b487f3100454c8181121e0fe455b4401816609e4059879d02310a76064866505390ff6064866511d50f967ce819c86cb0e348e442f586422c82059c0b3156d0a762b788ea84a30cd414792370c563ea430283fc84670a3c25341bd8d4a0a743218022824b0fb409240b381663a941f2415f8662038631080148167297c070815f016608cc577827715b619f456191cd04a103860af80b3037a09dc1198b3103020464310856f071a1c5c15786fd0c86196c352891701c219cc079844b099644e49208bc304d62ef20dec15f01660f9419d91cd151a292c12c831b0d8a1884000906b1bca20ac06c81bc82bf0f942008a7f14960724193862120f502ce0598ad105ea08cc5b189dd244a09dc1d2828f066a414c40d89dd216e2da45a9867d219648ec41f81450eca0f5489686bd01b2057c5b2861f0dce0cc458742f584662d8c4ee827716b62d4c33e857d074608cc5b183890dd642dc1949225219648ec5b4883b107a20fc0a2872d0e5e1d9489680d902be2d9430f86e90d4a15b41b2870116ce190c17a425184a22ba2059ca3523720f94059847b851e0cd42534433828a20f45fe878b1ee10a5e33e8621209502ce1f2827707ca26c4219857d074a067c1178a7f07120f24194837f0dd631540598375050e0a5c538443387460e940cf8433042e19f4865923b107220f40a2814f0f162e7c12b926d045e078c14383c905f910ce85b8b8688030f2411743e5953208ce55b823314bd0d968a381ab06ca2da2179c3af04260f920b7c2af01f303c42c484cb01f105ae07884cb0b1223ac07ccfbb02c619c2008c0ef229616248a9844b0996128c0b7816b0ce203047ef80f91e4a0fac00842338466309c17943d783922b0a179c181076207ce38b82f2817302e42be81f286ab2bec1eb8b80855f0e3436a422da4ce0abc11642d588961002119c2d50762046411981b306a90f962c4843286ab0e5c8fd87a11d3a1bac8408213160108ce16a83b1023215bc8ec86eb06aa0f3411990f3072e47ec3d0847b072e0f9223dcb8710ba2ed21dac3b50af22ac2119c9e71402217411943cda3b244cc1e6435595b60e5c22582df23f615c42bc87a116021e1c24c808d01b20d521e6c3cd138215e48f144338342112c07881ad0996156c283854883e707cc38442d588660b541d881190dd6084a219c39507ca2ac2200c49906a90b5616a83b1023215bc375844b0996161424c835501d703ac076802701820fb423d43558b0a132c2ae867102c610041aa44238afa0ed216ad1d905aa0e541f2d27323f50f3616f89e6876b0b7c538436581b205a21aac0c11fd50b6610b923f0f0a499a05cc39514fe02e455842d585aa2e1a05cc0b9228d0b561eb8bd6853f1b0c832921484b31b4c8e080008233046455541e581da)) (q (ReplayFast.packedGroup 6 0x28cc1cf8ab314ba26bc10b911f0cfa0784545843324750306290833f0156162c2659137019a1c3c0d1837305aa03041154129870604a219fc1f104fd03b6395847c81830f7407680c11e690cf623e8ac68643006c509431f9cf62ad2146c0b722e504a610b839f0aee067c2c7823521f644a46be83010fca1b0435f867f0ca61e64216812905190c4e2b08a3886170d9c29a42eb8cfa245a158c2b105d62a5c15f802515690bd600d8a0485d70abc15f82eb05ea0bde73d8aba85eb162c38c91370d661702175ca9b055e2a7416dc5610b810b562c286eb0ade0b52158c0051466001415782bf145a28dc1c9853b1462171c51c42af826a29920cbc19708c504d615882af000a289c2bb813504f21584528858f0fce3a9c23e8a72826b00141578a270ac204d411882d191024b0209ac005026a0abc1588a51144e15dc2b0858f070a15843f287e71d3a3a9c95a86a51ce6423453342b1855e39ec53442af826a29d429091cd02390a9e0a9839a83cf09e4118413594ca001409a89a303ce289c153827905a10a9e00d856f07fa11ec88f8a6683cf289c2bb89a303ce164c2c782b1007d079e1d185770fca3a8474e891f0e0e496435e814507aa299a09ac00505060afc09a80ab055e006c4f289e913d6278c2b981e6826b162c15f8719026a032453489a3054e15dc1ca87b114e90a9e63c8adf054e15cc1f98ad8854f15842284135857e0a9c09a82d194a229cc2238a74854f2b5c5bd8b4f088e2df209acadf136e2b74564856105b502e62af810a800b001405c813514d2457c14dcd29023904d605c8005026a3a945344135800a299414d80050269019e0338a74826b04d44d182d1238e08c41538a7485a3250c07c82d10fca1f9c74e878314a2019c537909d14ea420453380d7238a0d441a4828f066a0d92168c593056312f4539406794e6019c52842af93c200ec5bb42a78ac24b043f4875d070a250c0a586c314ce0fdc19a84948537001405c8a68800b0a6c7528005017229da126c44b04990a6e00283a1053600fc168898685370a2c54042558c9e0c02123c10b13e908fe0d082b0844f268403389b2836b29540338a8e821312dc96c4005817200140848ea5036a43cc10fc6d3000205be36184c08213001405c810882171b0c894410982120ea4868833b0b1609fc38786b9238a090c8c84109929215d40858a950abe12cc08481f1047e2a5a084c4b30abe15d452b821707860cdc084410b9292162c08581f104322a5c90a883f0f3e15d454e85610b1a12f454d410b9292162c52b816f153a15bc08582ae82df087c54d410b848e2a6a084c3a1051e43d4614911b01b21af40f187071d620952002c0b9000a3a944d4801b0b1605bc00d8575153a158454d81e1107220fc753879f08fa163452b84b7019245cc549400581720424002892b136622d428c4109800a089c00d856f07521bac085895303c220f441f878b0f3e164c25484b7129616242258eab1d9e0364084808d07d632544a0410b803615bc07c857507520e3437581a10b12112c2ad84db0d72471406b84e30c86083c28c9215029620ec54786c30fb20a3c19a850324c2042a123c6430a3108fe8389214844f0afc002c00512922a742b080d11535087e3278518800b068410f8227019a0012113c081074215d449589b52102158441f879f0b1a12f44d9421f8342089c2ba81f10102485441d883f0e5a1e7c10f895308c224fa113c01b0b16089c066833e843f087c2c942278aea485441c883f1d4e1e7c2c9821f12a6255423e8940843f12f4478858e82df15bc0b7416b885a110439184490b4503e60d080cda206147c03440b98172033453240b9819a02e407c821f21e629ec2af8a8102d629f210fc0b9013603e606680b901f202ac00d89f313ea27e42af816b8d8605aa07cc39301f20ec42c58717221e26945408a53065e15d433e837b247107ee2ba867d0ca2431a07cc0f10b12132c7dd8a830ce615846be40cd819a03e209ac01b134504763698479000103e609a811c819b02e407c81fb019a065447041fb81f206d42c590f307621c5c04d80d71a6207ec52e881f147507ee1c984d715162a2417d8a90836b0eb41478337241503e61d8858b239603e20b5c67d044d0586361848681f303e400d8575136a0df40b040f982d603e4869416b872605ac055801b036905ae698816a836b26b44da89a105f626ba0b0c9b31eae26b2066c38b228603341b192b282bb087c227409ba1e603c42c488e102ba0584265867101823eec04d8fde82d7162407883930896132c2518673077207ec3d040b98172299405c816b036a08c41d8858b0432172421442198ade199415741b587620a020b5c0b9023b39ec53a40b9823a02e44a2411d817205ac10c823f0462047453d855f085104762c486eb0342162c88782f7027a2a0487380b7018612f408e81b521d908fe1d88a53247e1e843d48e9d0f3e08fc4b9807e847f1bac0d09103004229ea10cc9a5065e212454041eb8ac22a0a0b5c0b91cf62a0a09ec6eb09d502e605c813587620afa08cc79f258102e605c8e7b12a902e605c823102320e4c2b0857318f904661c99081107e1e7c3648aba817302e41c98d3107721e8474e852112e6020205cc3b1072602e40f880ef0232006c73d89b48233112c263917520be3c72077c58b0a5d) (ReplayFast.packedGroup 6 0x6cc8438a6714aa2a241d081fb151d025e04d90f3013a0e74007809714ba2aa453781fb1565025e2d888dd14fa051418882890671024e83083bd079d022655d84bd12a900b632884b105da1632009ca2d00b628da007c299001e00140168013062603041ac8134805b471432180130532003c00280310a5628bc51b84b70c3e164c2708698802700b400980890532003c09a80c10a0204dc91f92b10f4100b614c800f018215cc2c787f10f5604d40098089005a48fc54e8885025100b65318e7b14ad004e14c803106760e14044813f001e030427d80130ac200b414783a501ce14ac1f282911f3a36fc8668251093d004e14c803106760e140078135073e04fc11a8145002614ac09c83e500d2025c049836306d60db411e872080270a6400780c1026a0e7c11a814500620e1427d80131ce60f5413d8bfc81130a640188089238a190c8e686b9071a003c09a839f033e04fc06084fb036a049c10b923f06f60b643d08799038e47da093c34914a9022614c8031239a471435c800f000a0cec8c8847702b5015e3b2813080270e7c11a916b02a6251a007c0130366003c512837b00ae00c48e682451455015e73d8a38801f004c0d9800f04ee28b2016ca9106922ad2009c031005a05641ca8057239a34c404491fb0f423a842ca8145002614ac35e81270ac238b41488abb065a208a093c03100ae056401691cd024e022609b8a5d147602248da405782b20e54016817f00ae47ec3d087a31d423a9c19f81710ac239445838ab280af05640168a5500ae29720acc031001e09dc2bb81ed239a14042c7803103da0a3c19b83ab02b107b6016800f04ee06d65428349152d05fe2c5800f04ee472a0b8ca9108fa2a3a09cd1f10339049e1bd8f86819f15d4093400f8062003c067813f01ae471435c876b1ace0b1a09bc56114c5033e09b80cf001e06cc49e894912aa00c409f838506763e74147803f0aee163c3f38ea70fca3a844a0847d0a420204583898a826f00c409f80cf001e06cc09b838506763e74147813902fe2a4495b8533054e05c20bfc577006204fc1c2833b1f3a0a3c2b0858f0fca3a842908081160e06d20b8c521010104e60d98313001e00c409f80cf026e0e1419d8f9d051e488a09bc031027e01f42808a2d0aee2a742c787e70fd63a9c3e28a57070605c495a86f7152a290c35286430a5644d454992530c4a12e40fc40cf819e00b404040cf9a6215cc09b8f87103e033a09bc1b30626049e1cb830a801f003c016c5210061003e007802d1ace035a02bcb070ec21f648a7402d853200c4007833b00fe0cdc127858b0e261b4c68e80010302263c0cc8dad1b2a049c02b84fd005a380c7e58ddd05ae17fc09b81ec82330a3c0b380770271003e0d980310232003c0adc521027e471435c819d058e080c862400f823206cc018813f0a4214ac0ce80810c62003c2b98e2d0b1e1f943f38ea11d4e0cf45838a40823300c48e683ab0b160a141c28d7280ef0694111400f9f1609bc03b817f1f62003c7d340ef89e20c7a063c2bd056500c60188299004a09d414c80250062162c06382730dae3b2c38b8c78818f00c402ec31d046101566be912921d646bc11a40318062015400d866d0b1626cc4d6805d11b20154018801b0532009413b822680ab015415f408982321ea202ac03108f60a640128277063a0dc2027c31d009d00c614c802506ae00c40778c7b04260c12018c357060a101c0828299004a093c018811b022e110c2188d611b0a385488b8e0280630d5c182815b053200941f4851f1bf200c408a917280633474018840708aa0f843db873b0f5e3cdc13b84d3020a36140918055018e3d74044820903de38546c0842f07b2380c13485f91c3d08261a281791bda061c6d641ef98f20824102820b1bda37746e781ef08990d6e0678a4286af162c38b8299004a09dc1824355863a11d21a8c4d31e390cfe55a8b0715210c1618280d70532009489b833f075612fc142433f863a0202182c58b0e1e0c141e484a706da0a3c066831d041d0cf6562833d15790cd60c389ca863f36fc27982c6841308241068dcf1a3a046c4524185830a16d2113c22712550c7627d845c860b472c3894227844e26d2179c31f152d004600882f282b70a640d98025863a009406082af000a056c19a83a5070a162c6b9833506a20a3c1c284fb0d72471460082c30bce0c1413c833f0cd617ac2de86ce86a30d4449592011365056e18e80c1055e00140ad899c86a3270c49684bd18e247ca1a4cb0702a63a843f292c10a660e6a075c56b089603aa11bc385046d0c760608025000a42dc00d83850b160c741d283350692471c6b94349863a0cd41d2801b070a162c6b9833f866a0a3c472431d829628aa158c31d03cf36b41e48da2826320fc90a402581820abc00281e7057e04c44d482b1004a26d2158c3930ae61ec44e2413180360ac419f8131254e15847508abb0fca164c36484a9096e2554225829101923c7219fc31325821fc43d58f1114710ac62808131145908ae3d0916483cf03041578005057e079c4d489b3072626d42b08e511341079e0f3856106261404531839f24664a9a0f3c13125821f9c3f88ea70f56458c5788acb08fa2bca0adc9b302b6269a060c2b103ce0abc060822b1566078441f879f0b2614ac25b8aa08457001415782b10182)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac06f8473240241ac3618bce82cf02ac4a78167032e22320b3c03f073e02ac032407787160cdc03b8119051e039c0b3834c815702ac0f88012831b0adc118417f8c4228f20b8c231002505761a98a3282b7093405b90b082b31b0c9164137850e49b2060c30f14cd026e4d982df1345014e14c8ea509f600e402940938ae6163c3f887ab119e2304516405ba10e0c72027c09304ee00e402d804f007202ac16886c3111a077c83584a907e2036400087fd0941025e2af82d0812700e4027801b0746024c01c80310156006c04b89f3258e284a04bc04f074600e401880ab0036157c12383790abe3e1c0274093940602e40ac404f812609dc01c804f003626f42af80ab137e0efc08540938072013c00d8031137226ec05592c7137d016e055801b13ca286c2a18136809f00e4055801b210e013a029c58b210e1c5c1a0818d0d86497201cc01304f200e2028c0bf03c900e601c8a9b00a214040d7815c80a3004c0d78a690a860a7454a4039807201440298a3700b615ec55d405b80a2014c51b80390026025c2af829d1559014e0288039210e43cc54780931565014601c805100a615dc1bc81af05be0aec53a4053802615dc1bc81af053a014c166915c80a70b7c536405180b60144189809b0d65014602d855f007206bc0298a3100a2172202dc1af00b60e5c060809b210e43cc0b884b102fd030651381931471016e01c8379072e016c258929c80b700e40d78013053a28c4536805180b6078201cc03900a20e5417b8a8100260a74556855f035e042c060403982b600e2076c2bb150500e60768051035e0abc00983950a1e434c3218039149e0cb413840ed80a203b40adc1af0a860aba076c013053a29ec0d780c10692473454440518026014451b8a29035e03040768573036a0c4c51c837d059e12dc0ad41b5835e03042b98013053a28c48ae87f10f5646d451141af84ea004a0bfc01300a20de414c827502e2157c0bf8a8b14de292418683cf035e1e820bfc5730b1a1f943f88e9d0f56212c8128a3c82e3004c0288aa900b64184544415d8b8229a208cc3370231004604d801082b302ac17a41398b1208fa09bc0ab064104d600d85ca8213068c14a402585320092060c2990181030e061815c81db0a6409a403b88aa00ea05fc0bf07a1006e0c0801a80b70de442087ab250a421c5444053853a004a028c2750009004e0098a6100c628942958a59096e22342908a5c802714ac02d81090aee004c0288aa500a6252a009c013001e014453c8a45154a2a9c1c4856d0c6242cc089405180b60424007858b00a204e431880ed127e293425e861f026e22345244139801e162c5408a3f096e188c3188e15026e223410740ed839218946e240519f1241547af81d903b63684028800b0b56442a02dc139001e016c1bf817102b203b20b8caa504aa2a9a0acc139001e162c0ac8f5f03b241440ed8da1001616ac29084050e1e070a0acc00f002604e402d863102b1016e5408a83147e29e425b805a8273004c084800f071215b485986310ada04e40ac8a4d148a05c42908a4882e312dc30f8389258a09ac41e86a50e5e1eb20acc1c9064e044c55286251c66148455986c308da390209cca8114f2187c25b81b90cfa04e209bce0518ca04da084c10900c628da084c52b00c6162c31881590e1e459c0844159801e018c009863114520e242b690b30226288a09cc277055d04262ba8ac702122b0209bc0cd09b104c631881138c42072486b8e4281db15d45268a4f0212291205dc4b30b261fac39787e70f921e0c05d86510572117c8768113039a365c0f440eb864e13fa016c4cb01d5004e0098063145a03b44a48a9b097a00b406c875f225903b60318013145a295c0168a9b01b244b43b1878b01e60234534405b8c4603b2009c02d01b2003c0098577072a06ac75087a10f7a04c2009c063001e28a402d802d002615dc06c839503563a843d0800f247e04c67d68a52802715d4031802d144a004c0798a2680cb042c4a7402d805a0a1202dc521258e01fa016c05b153601942bb8131152a295c2af802d148504c602d8a9b026212dc2958a928263016c00784cb0261019602d80631459016e02d800f00ca04dc2af8a7b0272164c29582f8826f05c403240cf8abe28c2032c00f00c604dc514405b801e15ac03280cf072a016c0ac8a7314c22a0410b837b23f61e8c3c1822d03920d6a0acc065019e016c1ca85770b1e1fc41b4817e80b70e5402d837902720ee42c987a1096e3a748658a6b0a3e4b1c537405b8aee003c529805b055d033e0318065019e14c45128013144d01960ac817100ca158455d86eb001e2a0410992c7156501960da80650272164c25b852b14b1071e9638a5c80cb06d446b8593072a47ec3d08ea10b2a051425b84a91d3a3e3486486bd0ce63eec2ae84a10a562a8403291d31db62a1a0dac395001e07f43d087a91d3a1e7c2c984b714f2147c8408a7c82ff003c54041718aee163c3f887ab012e003c0fe415980c605640adc52b145d0566031800f080e01a40ac84b715c6084c9638b0282b3018c0078593059a28a2067c063019d054e321824c8263295c0988a7682730e541e0413780c628dc51882cd076d04c67bf8a4282530de42ba83971325025e1bc8f8680a30144828849e80c7025c0314127a592251204bc0970136) (ReplayFast.packedGroup 6 0xc042c787e71d4e1bd435686a90126020401d90f71459006e0098025258e006a010c4bd0b49006e15b8a9c8027006c009802100ba0c7401f8049213e1f942c988d3097a06d2024ca8f14aa12f42c987eb036e290201fc9a7213a20fc15a89b2804300fc9084013802607c4369804d0049006e02a8097000a01fc0248061003600849478ab28043001412784bd0b261fac3f4874b0efa1cbc3ae872d022200149478a488037008404b805500fe0124030801b071215b437590b300c629845598a4d09be0724626806680c712f42c987e90e5a1d743f5872f0efa1d2c3f28e9d1d4215d4002824f022229245118a3b10da137c1d181ab24b2456c86480dd01b6051c2fb86bf0cea019c0e58c4c80c3018403190b7146d018e25e85930b7e1fac51281b714450126010809700aa01fc00d856d000a26cc25e85930fca1fac3f4872f0e5a018c4d7928f1d3a3a844d083890aea26741d181ab219242cc4cf80d90ce6044c024842b1b31018e25e838900c6267a00dc01b135a268405d89b280ff09cc002405580420014495801b00fe253c02a928f127901560028021012e24ac00d82731282254c1c486b5007e15b41d18055216624fc7d4811280ff15d401f858f0fca1f5c74e80050fa601fc3399153020216240a28d7507e2141204bc0970509024e00281b30125025e01080b9003604d409489a8811b00fc0948948804300140098273004101fe01f82d11279008600980b900fe00949638025000a2a5401087e51d3a46649628a2c80ff049c012405780ae0012033c44b1ed500ee2ba858f0fca3a7475081810076067c1d1912d24b243248ad81bb01b6051c2fb863502d5018e36180ea80c306cc002405b85a2009202bc2730025014e258888c804b004c01c8230800b009402981a100ae006c0668a6f004a16242ba80570036016c03083a900a600140d080c114e612f42c987eb0e96018c0338a75070232bc321824d00d229ac78583e307ce02dc06c91b7035a030c092406380ae01840298025000a29cc25e85930fd6030400d810d14a206dc51e4061804a016c752819680b7015c00d8053004a00140d080cd14de016c539843514d1016e02d894280af014c4d1802500ae3a94029806303e20a6a02bc057004a04140d081cd00fe0014963808d004a014c03180b900c20012031c0631345023602985c90aea014c012800514d20e5c41a8a7280af014c02b815b130225ec15d898280af014c012800500ae016c0ec405780a6009402b8039009e03c416a89e480af014c0b8893080a7015c029809711a6006c01281a1019a02341d483a10aea00142c785930a6e158425e8abb15662a943758389049a45cc90a8665015a20e4530813706e9025e029801b004a068406687e51d3a078490a8ab2811b009402b8053000a006c2ba808d11a6163c2c98561097a2aec54d8aa5017209348b9844514c102363f287f11d3a1eac0f088c115350196856824d07da025a02bc02500ae3a940c9405780a6006c012800505320684066805700fe02341794057804a1624029801b0742001414c9215024e042c41d80f109961f6433883f1037d014e02b8053051626ca029c02500a6004c6948057020a08c48af845c80af014c1d0802503423a9401f805701360334032409b874202aa02bc053004a3a9401f81b880a7014c02b8025000a15d41bc809a80af26a4029c05300ae009400281050319015e08280130462009400292c700ae004c05c850101a22f2205cc58b0f39015e08280130462009400292c7020a004c11883a101722a52029c575004a00140d0805702720e040ae816700a6026c0668a0482cf015c495415d809e24aa09cc0570aea0094002813902ba0de449582650ce60c8c91c415d800a24cc505805301e20b5450241398742013c055c0ab0386253a04bc0690271015e1d0803902ce004a012c057144e025c0128561009e05a40ef402580ae025c01c8025145215d402b815d06f20b7c51b415d812e013c02b815d02d228e414e83a103be14dc5198a2d144a0e2410b921506520a7c0de883883bf015c1ac8a3282bb015c04b80391339015e04b805702ba013c0b490b714dd057602b809702b700e44d1405780ae025c01c802502b61584467804f02d229f42b088cf02b9076e0b489ae82b700e416d89b280af025c027805702b62ad40b4c0cd03460dcc016816882b7025c01c8025011b1bac027808d02d2076c066408d809e0a742258ab314fa29740f0867d06fe20e441e87830e5e0ba4550815b06a1015e046805720fd023691084fb073e067c01c8025009e26944d989b5134e078433e84cb053a20e441d883d108248ec4d0926d0fb21e2c3d58145042e0a1c0468257247e03640f189a9074a0c1c08587fd0e8606fa0edc1a3005906360c6801280db28c451584b300d9059e0b3823083b34b1c4bd41cd819a02aa0e1c01b017224da0dcc3a10385025e0dc8097146d070e009810b046106e60dc80970516289a0dcc097127906be3b2883f2101025e0d78a73037208c400981af055e025c1408a6f134603341948c79079231520dcc893032d06be0d78197118a480475087e50b2612e40dacab30a3e2a920d7c197118a1d9441f839f2101040e0d28102832f250c0c9c5c312a5059e01f810a812f059c0c981970156025c4468b7e812f02ac04b8a6e8327)) (q (ReplayFast.packedGroup 6 0x10647a90c30272033c32881568053451407f802904ee099c1398041074e02ec02681a306da06840bb8f7b0da501361af836d1e26018c04a800b00ba0db41af809500162fb491b862b0c620fec02684cd22610256818809480c706840d18175015a149c03140bb808209b41338277005215640d1835f0a9e0db42aa81a503420e9c05d8f1302ea146c03a848b004e10ec93083ff014a3e5c5f68063814a018a05dc5150a22099c1b68f7b04e609b413b80290ab20d7c2a7849d0176013405640bb8b3e436202ecfc91f390106133802903460db40d083a70082451417e82ff00e214540bb404184e609b413382770052068c0d0804102ea02b41a1805c815b068405b80ad1f3602aa02ec02904ee099c1368273008206840d181750a4e0172031cc5517ca314419a8c3e80bb029462a8be5187e061c4cf404180820d0c05285590a9e01342669124809b065c62a4041868607a2014c041067600a41e4800e8053013462e8041005218c4632826718a20654292819b033230fc2368be5185600041028756809b01042a7854709160f242d0404186be0e9c13b80410796167c06a827304ee010401484d901fe0134036854717e207a432180e9226a4392026c0ff0ab2068c1af854706da069409582c10b4e3c3423f8003037101060d281a301fe009c014835f06da099c139809900c603a489a8d2300823cd4160852900ba2fc4609804d017604c407e406381fe00a4139809900c614a402e406383d22fb409592471f49017602e806100c612ec63040298346093c13b826704da09cc01480fa812b2fa47a58bec8053068c0d28095080e0604014852d03d6001c1e48c5517ca31b40f28c5083d7151c03080cf02ae2fc4328864302720fac5e241e997d241445f641e58bf620320f1c36f003a0b020efc3c903bd07860ae820702d5077e6f38d19031236420ecc1d901b5076e009807683b30cbc04941cf850602cc38c41cd8e2a34744658dce8397051c044804b0d0607da0e1c52b04f202cc38c8148837f18ac7a09240829318c40a48e14837b1bac1c6916d0c764712002c005232502ce00280b2807b001401e41bb800a0a920dcc00511dd06de00288fc829300140a441b5800a46c20d6c005140d001e0028006835700145ea419f800a231a0cbc0050a95064e0029180831b001438f4171800a27020b5c00513b9059e002898882cb00144bf415d800a279a0adc0051719055e0028996829700145ed4147800a2ae209cc005132104de0028a8c826b00145c94129800a2eca093c005175504960028bba823f00145b44113800a2ac2088c00517b104360028a34821700144ae4109800a2f1a083c00516b503f60028b9881db00144c240eb800a27da06ec0051431036e00289b081a3001450f40cf800a25d2066c00516c1030e0028b6c8183001456840bb800a2d9a05cc00516c502de00289d4815b001456140ab800a2ca2050c0051661026e0028b4a812f001452f4093800a2a62046c005154502260028aaa80ff001453f4077800a2542036c0051495019e0028b3e80c700145a44061800a259a02ec005166d016e002893880af00144cc4055800a2e02029c00514e1013e0028b78809b00145e9404b800a2ada024c005177100fe0028b088077068409692d7055a458201cc4cd02c900c637686ef014100be0028258805700145388a8d1572055c53f40259a1e379462a8c570836306420c8de31bbe009481c8824804b343c6f2841b1bc63064012848b1af500961378dd11a1e379420c8ddf0836378c60c802b004a1dca015c7cd091237a2012cc5518ae1cf4782802b1b7a00bc01287d51bce08a423791070bca17ac33584ed001618e4286402ba5a636fc7838d5304521154083802b11bd009662a8c57005e073c3ea8d530452047c3fc804b08e2119a004c0050011008600283d6803700141504013800a03f2008c0051821003e1178005800a06cc0108e7b007600440078031000a09cc01c801300421584012895b15ca006c578403b80420044018856100b5004e0028011001e087401882730716162c009871518f231ec1e24021802200c40128039001e0014139858b004228e4516893d002608641cb80cf00d90086008800f00620014139858b004a488401082190e2a46ac5484021802200c4012922100422a240298a8e8043004401880250ae6003c00283ab051e0cdc009905315760b2c55740138dd6042403b401180260084540803b14ee00447528a288023004c00881eb004200e44d2804f119e05a453e403b802603b4008c01300420014008827714ed004600980050042013c13a8a530ade1bac01c89a5072e47ec3d080f300223a8474e8a2911f6451c339855d14f900860098021128a2a0425e8005049e164c3f587e90e961df4397875d0e5a015c4d28111147d00860098a77072e251454084bd0b2600843f2837b1d3a294c7c686c30461006e1ce86cb097a41da009c005002609dc00980390b1607cc009804f0072076c01c8005258e09dc4d440138026006c2ba834f007626d44aa8a910296020484e883f0f3e147c4698aa68077009415b8025013a2a4200dc01b0ac215d40ff401b8076004c00d807f14c626d44aa8abb0112164c3f581b7149d00ee02b801b802613dc046801b072e04a401088f08037006c0468575002613dc54e85011352) (ReplayFast.packedGroup 6 0xa7406485811df644442b3823b00aa00e477d83ed00d23bec2c080330346102202ac44b0996045c21c80451e5e028a001c2750996479c06480b104f201542c08efb22220d141218003086e33fc21c842080ab032405882790012434c2b582430f2213cc278841e809f013c02a851d02510156027806704ea16b413c80b1007a02f405484ab00a902a628e804e80cf1474033404f951202c40238279007a02a40bc804e815305440a68af8809f00f405e843c808f02c413c9087009e0314054803d008e02f605e832b06322e9a05ecb2f062a2c92023c279009e02f406280b111c2421c0bd80a9019a046c55680cf008e18c41a28024819f149c05e40cd89a203c447081230a4e3e62062c51d017902a60788589099603243388fbb024601bc2188fde809f013c0588455007a09d484388e1217603c405f8279068a02f4268832f0152046c06282410492039436981591cda0d142ce8711019a33fc8e28a3f14920c3c52040cd8c620e3c0df40a984f202f484380b108aa00f4027832f09a20d1447080f102463db428e86d302b202a205ec0b104f2421c050c3450166067c8ef404f8162238484380bf04f2028405e817b0a3a013a05ed087068a03c447080e50da605bc05e852709a20b7205ec0b3033e1c5473640a1a10e238405f8279018a039410f404f817e23840728275210e42ec07882790166002438a80a103aa013c091901f00d502a67308d6b08b2396a002c1170236048403e80b104ea09e411481050166033400281a7210e23840cf91790e2a05140278d611bba38346c283bb00be064c05487a30f4a038c1be8ea70eba1d148f5818b0e7a02f2027d179009e028491e8126800b09d4036805304f2024c06680cf000a05a4089400584ea001405981ca819f45943d08ea120fe0432066c0b101b5031e164828f068902c629481c2814f2bc45768aeb15ae12b44e640979536025c559409d8a3a2aca04bc105012e14a402540979366025c51b8395035e4a9a04bc953210e2a3c18a9279069642ba011c3290045011e0468047012e0e4c843825b150d025e7528a9280b7187c3108b34808f147482e908702390106059866d0e2a06ac70d40238af21b0c02340218082295c0108a25012e4b5c0a2800f0a3a297409680230af21b0c0238a628083003c04b851d038d003e0108a250366003c0208a62801f29440078a57072e294c04b8021144a160c375838d14c2096c52a83ad22da06f40588eaa8083003c02086f10e21012619790ae8083025c020907312810106082800f00424614512400f94a6003c52e85790d86012452a8a6100b6008451290250081016e04b8565004228940078a5d0af24b5c0a2838522c2160c41d87d90a06136c10881a122da156c130863f01610126007809d14b901060d98a5080470084512809706520c444d0906d14a9008601089a10a52025a010c00f216e2972007c51d012d00362be83a323ca06a2003c00f0376014c007802100da0104024805b0046001c1e386eb001a0c9c07d807e80b70124020802304e60c9c11980ea8093008c0068273014e036c01192c30a5618c2020c023001a09cc02080490636029a020c023001a09cc003801300820c9c083821b063604d2020cdbd00820724902813480834814066402180a6003c011800d04e60604020806d032e016c0098dbd020e03347968020814f004c0da8dbc80b706040368197002636f40e48135223e00860d980208083014c0078041000e0034139806d00fe086c04b4041804609cc119400f80a609dc0308041001e029c198805a814f010413b8023001a018405383890dd603ec19380ec801f014c020827704e6033c03081570046003402b800f078e031c19982a9066203b407d805a818f0184053c31b02cd003e01183a7217a003a020c0a700820f1c00740418082008c006827704e6033c03080a701da072471a83a70796033c03081c902ae435c2ed86310c56147c3028e37041d029e13b80610082055c011800d070a029c02d80c701ce0b1c35280fd0c424b3c37c81b701ea3f0470c40fd80464942063c277014e04fc02d40a784e600340118041070a03f405380c681fb0dbc37586ef1966490c16140c7804600341c282c70d4a09dc073816700c2055c3109083036615f408540a7870a09dc030804117e209cc011800d074e029c1ae82c303a20a1c0b381b7073a06cc085814d1eca456a053c06117e2031c11286b92486379a020c27704e6033c0ab800d0c86010432780a700ad03ee08c80e681eb059c0db90831cce15f436991b30215029e1c480a700c2055c8e280ed21ae0934318402384ee008a006c277001a008e1e4800700ed003613980f5217241640068007078e008c8eb92930355008e13980f521723684828806d1a32379c1068e0e801b09cc07a9059217209dc00680cf02ae010432780570712008a006c0f504ee03b4030827320b2368482a905121720074100918304be00347358d9f05463a52006cc69078e077c006819d00b503d613b81da81d30684130920d01e9035622584c90b0207040b184a2819713242b380cb222102ee2c085270992112c78a917d00d211aa032c5650a4e13240be92a300ca02b62d59218812b0684081406380c62d5432a8b8280c7193c3268b5080bb0f6c68481891b1500de01b8acd0c9e2bfa026c10f15f9))) (q (q (ReplayFast.packedGroup 6 0x12c0078009000e006c05987190a56052200dc04b00da1c6400d81490a3e00d470d80ad0fc2459a01ac0470096193c05c811f02d646540604009801202cc1278067070a00d401f870f209900fe1278067001200d419d813f0a5618c405982e300da1c3c19d8c0b00e6010c0e24035849e00d4033804b001e01f40338035007d01f60d6817900fa065c0f3407d82f206b405582b1016d00d60338009016600d201fc0070096003c1d080b3000600fc03e809b8706008203ec04b0cfa003c059816900da06ac34188430dee42d4060403f8136049401f82d301a1016e02d807d168d02fe02f8952817b01f402f8ac48023004403b40b1806618ca009c1050025006631180188153106400c4085810a0062053c4af0031028e25d80188143105c00c409f882a0062049c4130031023e2088018811b103c00c408b881a0062043c40b0031020e20d801880fb189400c405f8c3e0062012c05f004901be1b081e28037034400d809a80cf09f4001828280c3293c4218a22809b020c00c4037806e013202ec4ad0031016605981da80af162437583a9034215bc225855b09b62eba02ac08700310126294803c808b0e5c0ee403ba402001a017d0bf0165008e1ed818500b900660468023154e00bc3868a930076006453c92c70a4a2a8200cc019145e02340118aa7005e15f43868a93008a2a1c18b86c51d764292022c03b066e02340118aa7005e2a943868a93148a18c419692c2807700640228a2e805f0064517808d00462a9c0178a9300764354022c9ab00b242dc550403b808a0232017c02f011a29e4963851d154100be01180d7154d00660468023154e00ec549802f20da2a1c18b83910b0600648d983af154206c4129814506963a7a017c08d00462a9c01d8a9313560e5c86f8aa121ee2a1c0d980188047023402c802f0302015451780491526008c53c838525ae45841d4806900c229ac02b8aa480c303a4130916d02f5015e01780591542015c1d080e11489015e1988a44805f0154517808d00b226ac836802e80470124549808d00aa28bc96b814500b22a8401189ab20da216c543402380922a4c0468055145e4b5c0a2805900462a8202ac0591542023485b805480930164550805713561bc4764804880b3147404640578a52023202ac5291355011628e802f8da600043618bb0802700bc03b8013021a04dc03f804502e641ac04980df000d014e1c2843e80a315f4047404786fa0e0c05c40458d8a04da020c05f0ee20092017c017005d00e637881ba806b1c3c11b40338b5e2162015c02b00662c4c5a140338c9e1934586402b955a2c4432a8b4c8037042400d8111005600fc1ca80328057052c007802a8067451c750822a8037005c01f81090656052c019801b00ae09d4020810901860dec0a5832b0056003c01f8c170f423a744b281110b0a132c225803501e6485c251403582960424019c27102b500ae00d8056804b17ec7ee4017a1ee005c07c80250d061bc4019824f005500960d08025028e42a40444025806a43dc01c8101008a004401240458a42115401e8587075204dc8f780530732012c29f86c51ec6242201cc0250b0e3e440084035806601fa012c03300120092019c1db001e012a012c1b321ee05940b3806105c2254a00cca6b04b62a92007cea50126000c0048017210e003c1778136801f0a6400740178366014a002c38b013d000e058800509a20064001803d0192159c80b4003803216ac019827901620d1c0028003008e09d41788527006a00940fa919f002e002c0a183da804b18c41788347004900d61a384d1022e109c02a8f77094100660028039006609e40588347000a000c023827500320114246803d05e201640288ddf1bc200d4687405984f202c40198005008a123401e82f104ea011c0018019068e4484293802584de0094522404584f209d40588047000600140198019008a0a741ef40458a4e0d1c01e84f307de0bc41ed851d044100661a384d10236045c213805503820064022843907dd01562188ff700de0c0c05185130441006677d803d05e20d1c26881051bbe37446f080591aa600646f14051807a0bc41a38de4806709e4045803300a9013e6d48d1903063642019c08b04f200cc14e87108067090c001828f071600cc27990fe8067001428e8527016200f4121823b0492190c13c804f011619140338003051e0e2c14c84d1008e02fc13a822901423df41ba871119320a4c17382c909de13140998141004e01442018123094201f4339818f0eb61d7474e87a5077600cc86480a6814331646268c61181a116459e408ba0e60012027c06704f2013c02a8dec80cf001413c8309009e41cc02ad1c50e21013e001828f0716090c45d80e680671f4c5df4005800a000c004828f016602c413a8279039e07640a486d718f237b4267806d00660b9443e8239024648d40e6403384f209d40e78005001204140a483d91bba16ec20384cf0482090c0eb8e151c1a358470d901508b60634701401988b20632001c003016209e405040038006147436983550001000e01981d3023609e4058834504ea13448f38003009e149c04584771e0e0062019c27901620d1413a84d123ce00cc67f80398a4e18c2019c00304ea13448f3827901620d14019804f0482090c00c4033886e33fc2938f068007000c03680b104f2) (ReplayFast.packedGroup 6 0xa3c01282c9227a36fc00e806725a63b2c2ac8f14804b0d7c1b08070800b0094010800309e613c402f803f014a00f47838027068e0d1400280d30056010c67e80411afd010e01e802b014a24fc020c06b1a8634fc412808d00f900ae02a804d127d009e02f803f0006029401540258042000c27984f100be00fc05285df0c5e18cc30480251e0e36bc013802b800e01ec01c402780b20d1401d83250442015c0254025807e177c3178603084a01b200dc05b029e02f2008c02b001300240088d19011e381a004c0091bfd004600480110c62011c74780931cfd00460238d488013004431883dd0012009c6348bff00360184012848309d2012200dc04500f2021c03981810035009e0548e0e8013004401380091a79009e00880a11c0d00960218051215900466348011004e0094028807f1e3d00960088025004f338c66385df02a900966fa805d004a31a402c8f4c804b3c1c0088493092200844128027012213c42798e3f1b123a2c7298e8d1b3a009475e84528023004469b80410a2602242798049809e0122044c0410a122ffc634807080832ffc30b8c6900fe20946968bff18d23c1c2798d250122341c02c84f109ce017424b8d470ab6340c22984910ed201046a2401198d2020c044809700aa0264412808b1e0e13cc02c84f109ce01cc6cd8183002101ce02e848300e5004604183f118d233647278dc31d0e004424b84530c1a361c3b48e850ee21f32045cc690115026604b851309e6013a04bc08318d20124045c05119b201fa044c0831ce2011c73b408780a2012203fc4e700e101f673e80831a7501de02c806109ce01ce017855a803704bc2458f09104d001e00d80068093012400340719666001a036c17d000d019605a800680c7166400340618b2e001a02fc529000d01762c0800680b3159400340578b06001a028c4c9000d012e2d08006808f167c00340458b36001a021c567000d00fe2938006805f0844003402d972e001a010c51d000d003e0078021129900a6326896a804f20840058dae8043017400789528037159429384f309ce13c48de40178da61984000400f8146029c556400981423462001c027003600b4010802f1466003c014802d0042000c00b839707661e8474e8ea10012014412e925922b6432413880d9028a1af43398a8b14de13442508edb0a4e209201dc0c7068d00e601c8d351cc6023c0418e5f084a39a201ccd351cba02847314035814237ca017c029065e003e010802d001e2a5a016c029000600b41978017215d00b600d800f145a42dc014c0090a52003c4d4802d0052000c0048017008900b600d899c8053012400440278012003c28e809680431474004401b801e06cc033401786f60082009c01b1a29004673c92b91b69001e0048011004e004c00b8007016601dc025803b0219009e0048076802f00240144007800e005c08985791a52036c7528077009619f4812883b107a1f64396872f004e051c02c838900fe0aac36186a500ae15b40448701096a49da013cea5007201da00fc00f004e007c94b807702e200ec4d94027807a2324007820f003e26cc01e86c3004e205c835881101b2455c339892b133e3b54310891702a6028a013d2d71339007e007803d003e037422589b3005a1bac2b78579005e06841d481b30b12057475591c31d9e19f406c80f7004e04f40f0402f81ba15e40a28171074646ec962402d803e00a60dd8076803f00f42b3858109920ddc016801f036609dc01f91111df6405c0568f6f09ce00c47dd802908d1007e016803d099216041bb800f005e458400f80ca805f13242b3803f2222010c06a817d0b6e1002016c581007a13240078211005a442404c80710ce100b62c084091e5202ea00fcedf00c9006e70280a91be1005600a8d111a2e021c6894015802a37cc0458dfc802b024c0548dee801f018c00a801f0c42006c017864f005a3a9400782eb1461006e0318015005e193c1c1801f00124304418872f0a4e006a017c0030041007e0168063002a3a94007802f14460e0c00f8a46805f00bc001802d00560054752800f00122af4175852700bd00b60018021005a000c031809b005e0054752800f0c9e0e8433e81910d26017c0308531051a1e02016c0090ace135402383c9005e09dc0018035008600b201ac00909aa011c1e482770006045408d844b22ae070401a8f750769018e0048047079200bc00a8ea5001e09dc001806309aa159c52780211472085c2be86211d660bac06c86430896455c0e088eb006a3dd489088aa80c700bc00a8ea5001e00240018063158e2d0c015857d20ea149c02e4063805e0054752800f0006008451c8297155d00b60368008802b00242948ea5002a027400440159366002400790b7005a0e8400a8527017900b64e183311589003e13b8a7304ee0024023870d001e00b429489ea805b0024023870d04ee003c7528adf07462c640af851d1711003e752800904ee000c0168063144e0e8c53680211baa0bec4188a6f0e5e148c007402d800600847528277144e193c02383c9078e09dc0018009147a05fc154891714ca19cc09d802d22ad01b60be90430012135413b800322ae045c0be844b224200d467f4047a0e60022021cedf1fd500fe11092a1083900d66df869f04963bca00dc05d00321a62007c05d00be1a62004c0b30006)) (q (ReplayFast.packedGroup 4 0xf4632801b187d001e01f805f000602940028d110c62345c04f8013008e3472002c03f000a011c02f8003014a001c01e800f1a2a18c402680bf1c09001e001805f007e001c00480bf009a021410a89b28013139c01f80690c623194038400789ce000c01f80690c62017c052800717f601c2003c00500c6000c01f8069008e017c05280bf09ce0fb401f805917ca3454003808d19f6125c689400789ce01642ad846b015d001600280590059001602f8021000a007c01f8003014a0184017800708ca18c4603804d017e3192003c05f0042001400f84f3007e000c052800700120e941d4834302f2008a004c03f0006017c052800509e201947838011061201840108081003e003413980170012441c2f285b30016199c202863902da025403b4017814a347402a804d203600a44a6400d84fe19b40d98009006e23d40a7804d001900461e58631070e3e2c3368010800f00fc783805f0042001400f84f30006029402986d3203e005c000804d02c20d5400c8d16800b13cc278805f007e000c01780051e0e001c1a383450076352c147835f1fe50016002802f00c231e4232400780be001c03d8dec800b000c02f803f000a0d1c03d80a50071001600284f309ce13c402f801d068a03bc037838b058a0db4038401d800a0fb427984e709e2) (ReplayFast.packedGroup 2 0x300be008401f8007000a0004330804d010a1b0c4e94005800e001402f803f0006029401080590da600cc0588015094a18440188fd1080a1b3c03a90ef0d4213e40048013010600d2004c05d000a00fc02f8003014a0054010805104c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27629 : (runProg 6 (evenMask 217) (s27629,get4 s27629 0) p27629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h78 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z4997,Z997,Z997⟩,⟨(R u103 Z1809 103),Z6016,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z158,(R (R Z4142 u14 14) u78 78),Z158,Z158⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R (R Z5123 u14 14) u78 78) u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R Z2810 u39 39),Z7803,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z4374,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R Z2211 u44 44),(R (R Z6733 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3209⟩,⟨⟨Z565,(R Z4822 u120 120),Z565,Z565⟩,⟨(R u29 Z1507 29),Z5554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5052 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R Z6100 u64 64),Z1845,Z1845⟩,⟨(R u60 Z2646 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4170 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1322,(R (R Z5151 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u103 Z2026 103),Z6436,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u88 Z398 88),(R Z4608 u120 120),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1425,(R Z5347 u84 84),Z1425,Z1425⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6795,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4906 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5643 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2485 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1133 88),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1863,(R (R Z6236 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2731,Z7555,Z2731,Z2731⟩⟩,⟨⟨Z277,Z4216,Z277,Z277⟩,⟨Z1354,(R Z5198 u84 84),Z1354,Z1354⟩,⟨(R Z2052 u39 39),Z6538,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u106 Z505 106),(R (R Z4753 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1462 u124 124),(R (R Z5386 u84 84) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5720,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1177 88),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,(R (R Z6318 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2777,Z7710,Z2777,Z2777⟩⟩,⟨⟨Z314,(R Z4280 u84 84),Z314,Z314⟩,⟨Z1389,Z5242,Z1389,Z1389⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6628 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z543,(R Z4785 u84 84),Z543,Z543⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨Z934,Z4968,Z934,Z934⟩,⟨(R Z1734 u42 42),Z5964,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2552 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5008 u120 120),Z1004,Z1004⟩,⟨Z1819,(R Z6028 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,(R (R Z4147 u14 14) u78 78),Z163,Z163⟩,⟨(R u29 Z1255 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2009 103),Z6386,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,Z7815,Z2841,Z2841⟩⟩,⟨⟨Z357,Z4424,Z357,Z357⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨(R u108 Z2217 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z579,Z4844,Z579,Z579⟩,⟨(R u93 Z1530 93),Z5575,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7158,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3538⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1095,(R (R Z5060 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u108 Z1849 108),Z6152,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7491,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,(R (R Z5159 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,Z2953⟩,⟨⟨(R u1 Z420 1),(R Z4716 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1429 60),(R Z5358 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6807,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3328⟩,⟨⟨(R Z747 u16 16),(R (R Z4910 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5657,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1894 u39 39),Z6286,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2746,Z7582,Z2746,Z2746⟩⟩,⟨⟨Z289,(R Z4240 u120 120),Z289,Z289⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z6560,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u63 Z3012 63)⟩,⟨⟨Z516,(R (R Z4757 u14 14) u78 78),Z516,Z516⟩,⟨(R u29 Z1468 29),(R (R Z5408 u84 84) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z6877 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3390⟩,⟨⟨Z894,(R Z4939 u84 84),Z894,Z894⟩,⟨(R u88 Z1650 88),(R Z5748 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4123 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1181 88),(R (R Z5104 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,(R (R Z6330 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z7722 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4300 u84 84) u120 120),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6668,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z548,(R (R Z4795 u84 84) u120 120),Z548,Z548⟩,⟨(R u93 Z1492 93),Z5494,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6953,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3488⟩,⟨⟨Z959,(R Z4975 u120 120),Z959,Z959⟩,⟨(R u106 Z1749 106),Z5974,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2556 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),(R Z5017 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z167,(R (R Z4152 u14 14) u78 78),Z167,Z167⟩,⟨(R u93 Z1286 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),Z6406,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2861 u64 64),(R Z7839 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4498 u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),(R (R Z5323 u84 84) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2223 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨(R u29 Z1554 29),Z5587,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7197 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),(R (R Z5064 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1853 108),Z6192,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7500 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4184 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5178 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2044,Z6512,Z2044,Z2044⟩,Z2979⟩,⟨⟨Z455,Z4737,Z455,Z455⟩,⟨(R u60 Z1433 60),(R Z5368 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2297 45),Z6833,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨(R Z773 u80 80),(R (R Z4916 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5666,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z7314,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,⟨Z1161,(R (R Z5088 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z7610,Z2750,Z2750⟩⟩,⟨⟨Z296,(R Z4258 u84 84),Z296,Z296⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨(R u103 Z2065 103),Z6584,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z522,(R (R Z4763 u14 14) u78 78),Z522,Z522⟩,⟨(R u29 Z1474 29),Z5422,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨Z907,(R Z4943 u84 84),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5805,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z5110 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1963,(R (R Z6338 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z7743,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4332,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1400,(R Z5264 u120 120),Z1400,Z1400⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6688 u64 64),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3158⟩,⟨⟨Z556,Z4803,Z556,Z556⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R (R Z7053 u16 16) u80 80),Z2382,Z2382⟩,Z3498⟩,⟨⟨(R Z983 u84 84),Z4981,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),Z5042,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R u60 Z2633 60),(R (R Z7481 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z182,(R (R Z4165 u14 14) u78 78),Z182,Z182⟩,⟨Z1307,(R (R Z5143 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u103 Z2022 103),Z6426,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u88 Z389 88),Z4567,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1421,(R Z5338 u84 84),Z1421,Z1421⟩,⟨Z2235,(R (R Z6788 u16 16) u80 80),Z2235,Z2235⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u108 Z607 108),Z4896,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1564 29),Z5620,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),Z7209,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1124 88),(R (R Z5071 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1859 108),Z6224,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2713 113),(R Z7521 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z260,Z4198,Z260,Z260⟩,⟨Z1348,(R (R Z5185 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2048,Z6524,Z2048,Z2048⟩,(R u106 Z2991 106)⟩,⟨⟨Z488,Z4746,Z488,Z488⟩,⟨Z1445,(R (R Z5378 u84 84) u120 120),Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z6847 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4924,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5698 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7397 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4052 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1171 u24 24),(R (R Z5092 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,(R (R Z6310 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2757,(R Z7632 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z300,(R Z4274 u84 84),Z300,Z300⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨(R Z2082 u120 120),Z6612,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z536,Z4769,Z536,Z536⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3428⟩,⟨⟨(R Z930 u84 84),Z4955,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5855,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4135 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1241 88),(R (R Z5117 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1971,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1971,Z1971⟩,⟨(R u63 Z2792 63),Z7771,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4356 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1404,Z5279,Z1404,Z1404⟩,⟨(R u106 Z2187 106),(R Z6712 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3195⟩,⟨⟨Z561,Z4811,Z561,Z561⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩,⟨⟨Z988,(R Z4987 u120 120),Z988,Z988⟩,⟨(R u103 Z1796 103),Z6000,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,Z5003,Z998,Z998⟩,⟨(R u103 Z1810 103),Z6020,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z159,(R (R Z4143 u14 14) u78 78),Z159,Z159⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R Z5125 u14 14) u78 78),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨(R u103 Z2004 103),Z6360,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),Z7806,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z347,Z4386,Z347,Z347⟩,⟨Z1410,(R Z5299 u120 120),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z6743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z567,Z4824,Z567,Z567⟩,⟨(R u29 Z1509 29),(R Z5555 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1846 108),(R (R Z6110 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2647,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4171 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1323,(R (R Z5152 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u103 Z2027 103),Z6440,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2942⟩,⟨⟨(R Z401 u80 80),Z4614,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5353 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2273 108),Z6800,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4907 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5645,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1864 108),Z6256,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,(R Z7556 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z283,Z4220,Z283,Z283⟩,⟨Z1355,(R Z5203 u84 84),Z1355,Z1355⟩,⟨(R Z2053 u39 39),Z6540,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z506 u78 78),(R (R Z4754 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5388 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6873 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1641 88),Z5738,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1178 88),(R (R Z5100 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1950,(R (R Z6320 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2778,(R Z7711 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z322 u39 39),(R Z4292 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1390,(R Z5243 u120 120),Z1390,Z1390⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6656,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z544,(R Z4789 u84 84),Z544,Z544⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6946,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨Z936,Z4970,Z936,Z936⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5010,Z1005,Z1005⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,(R (R Z4148 u14 14) u78 78),Z164,Z164⟩,⟨(R u29 Z1260 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2010 103),Z6388,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2843,Z7833,Z2843,Z2843⟩⟩,⟨⟨Z360,Z4426,Z360,Z360⟩,⟨Z1414,(R Z5308 u120 120),Z1414,Z1414⟩,⟨(R u108 Z2219 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z586 u16 16),(R Z4845 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5577 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5061 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1850,(R (R Z6174 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7492,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R (R Z5160 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2041,Z6500,Z2041,Z2041⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4733 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,(R (R Z5359 u84 84) u120 120),Z1430,Z1430⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6812,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3331⟩,⟨⟨(R Z748 u16 16),(R (R Z4911 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6288,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2747,Z7583,Z2747,Z2747⟩⟩,⟨⟨Z292,Z4248,Z292,Z292⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R u103 Z2060 103),Z6564,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z517,(R (R Z4758 u14 14) u78 78),Z517,Z517⟩,⟨(R u29 Z1469 29),(R Z5410 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩,⟨⟨Z900,(R Z4940 u84 84),Z900,Z900⟩,⟨(R Z1655 u80 80),(R Z5757 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4124 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1183 88),(R (R Z5105 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1957,(R (R Z6332 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2783 u120 120),(R Z7726 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4308 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1394,Z5258,Z1394,Z1394⟩,⟨(R u106 Z2170 106),(R Z6672 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z550,(R Z4797 u84 84),Z550,Z550⟩,⟨(R u93 Z1493 93),(R Z5499 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6990,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3489⟩,⟨⟨Z960,Z4977,Z960,Z960⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),Z5023,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,Z6062,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,(R (R Z4154 u14 14) u78 78),Z172,Z172⟩,⟨(R u93 Z1287 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),Z6408,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7842 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4506,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1418,(R Z5325 u84 84),Z1418,Z1418⟩,⟨(R u108 Z2224 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u108 Z600 108),(R Z4872 u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1555 29),Z5593,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7200 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R (R Z5067 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z6204,Z1854,Z1854⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7516,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4190 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1343,Z1343⟩,⟨Z2045,Z6516,Z2045,Z2045⟩,(R u106 Z2982 106)⟩,⟨⟨Z459,Z4740,Z459,Z459⟩,⟨Z1434,(R Z5373 u84 84),Z1434,Z1434⟩,⟨(R u45 Z2298 45),Z6834,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3341⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4917 u14 14) u78 78) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5675,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),Z7318,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z4036 u120 120),Z88,Z88⟩,⟨Z1167,(R (R Z5089 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,Z7618,Z2752,Z2752⟩⟩,⟨⟨(R Z297 u78 78),(R Z4260 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R Z5218 u120 120),Z1370,Z1370⟩,⟨Z2069,Z6588,Z2069,Z2069⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z531,(R (R (R Z4764 u14 14) u78 78) u120 120),Z531,Z531⟩,⟨(R u29 Z1475 29),Z5426,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422⟩,⟨⟨Z908,(R Z4946 u84 84),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5807 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4130 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1967,(R (R Z6340 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2787,Z7746,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4334,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6696,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z557,Z4804,Z557,Z557⟩,⟨(R u93 Z1498 93),Z5526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z7057,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩,⟨⟨(R Z984 u84 84),Z4982,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),Z5988,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R Z5043 u120 120),Z1065,Z1065⟩,⟨Z1837,Z6080,Z1837,Z1837⟩,⟨(R u60 Z2637 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z185,(R (R Z4166 u14 14) u78 78),Z185,Z185⟩,⟨Z1309,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1309,Z1309⟩,⟨(R u103 Z2023 103),Z6428,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u88 Z391 88),(R Z4576 u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u60 Z1422 60),(R Z5340 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2241,(R (R Z6791 u16 16) u80 80),Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u108 Z611 108),(R Z4899 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1565 29),(R Z5621 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z7267,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z6228,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z7522,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z4204,Z263,Z263⟩,⟨Z1351,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1351,Z1351⟩,⟨Z2049,Z6528,Z2049,Z2049⟩,(R Z2994 u124 124)⟩,⟨⟨(R u106 Z495 106),(R Z4747 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1451,(R Z5380 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R Z6855 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5700,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R (R Z5093 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,(R (R Z6312 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2768,Z7695,Z2768,Z2768⟩⟩,⟨⟨Z302,(R Z4275 u84 84),Z302,Z302⟩,⟨Z1382,Z5230,Z1382,Z1382⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,(R u60 Z3056 60)⟩,⟨⟨Z537,Z4773,Z537,Z537⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨(R Z931 u84 84),Z4957,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5864 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4136 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z5118 u14 14) u78 78),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1972,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1972,Z1972⟩,⟨Z2794,Z7774,Z2794,Z2794⟩⟩,⟨⟨Z343,Z4362,Z343,Z343⟩,⟨Z1406,Z5280,Z1406,Z1406⟩,⟨Z2189,(R (R Z6716 u16 16) u80 80),Z2189,Z2189⟩,Z3206⟩,⟨⟨Z562,Z4815,Z562,Z562⟩,⟨(R u29 Z1502 29),(R Z5538 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3508⟩,⟨⟨Z991,Z4991,Z991,Z991⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,Z5006,Z999,Z999⟩,⟨Z1815,Z6024,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z160,(R (R Z4145 u14 14) u78 78),Z160,Z160⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R Z5127 u14 14) u78 78),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨(R u103 Z2007 103),Z6378,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),Z7808,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,(R Z4406 u120 120),Z353,Z353⟩,⟨Z1411,Z5301,Z1411,Z1411⟩,⟨(R Z2214 u44 44),(R (R Z6749 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z568,Z4833,Z568,Z568⟩,⟨(R u93 Z1527 93),Z5557,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z6112 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4172 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1327,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1327,Z1327⟩,⟨(R u103 Z2028 103),Z6444,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2946⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨Z1427,(R Z5354 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2275 108),Z6801,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4908 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5648 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3978 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1867,Z6260,Z1867,Z1867⟩,⟨Z2736,(R Z7560 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z285,Z4232,Z285,Z285⟩,⟨Z1356,(R (R Z5204 u84 84) u120 120),Z1356,Z1356⟩,⟨(R Z2055 u39 39),Z6548,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z512,(R (R Z4755 u14 14) u78 78),Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6874,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1643 88),(R Z5743 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1179 88),(R (R Z5102 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1951,(R (R Z6326 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2780,Z7718,Z2780,Z2780⟩⟩,⟨⟨(R Z323 u39 39),(R Z4296 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1391,Z5247,Z1391,Z1391⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z545,(R Z4790 u84 84),Z545,Z545⟩,⟨(R u93 Z1490 93),Z5468,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6949,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3465⟩,⟨⟨Z941,Z4973,Z941,Z941⟩,⟨(R Z1736 u42 42),(R (R Z5970 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2554 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z5012,Z1009,Z1009⟩,⟨Z1822,(R (R Z6042 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,(R (R Z4150 u14 14) u78 78),Z165,Z165⟩,⟨Z1278,(R (R Z5133 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u103 Z2011 103),Z6392,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2846,Z7834,Z2846,Z2846⟩⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨Z1415,(R Z5318 u84 84),Z1415,Z1415⟩,⟨(R u108 Z2220 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3306⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4859,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1533 93),Z5579,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R (R Z5062 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,(R (R Z6176 u16 16) u80 80),Z1851,Z1851⟩,⟨(R (R Z2677 u84 84) u120 120),Z7495,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4182 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1337,Z1337⟩,⟨Z2042,Z6504,Z2042,Z2042⟩,Z2964⟩,⟨⟨(R u65 Z446 65),Z4734,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1431 60),(R Z5361 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2286 108),Z6813,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3333⟩,⟨⟨(R Z771 u80 80),(R (R Z4912 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5659 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z6294 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z7587 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z294 u78 78),(R Z4254 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z6572,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3045⟩,⟨⟨Z518,(R (R Z4759 u14 14) u78 78),Z518,Z518⟩,⟨(R u29 Z1470 29),(R (R Z5413 u84 84) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6903,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩,⟨⟨Z901,(R Z4941 u84 84),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5779 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1184 88),(R (R Z5106 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,(R (R Z6334 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2784 u120 120),(R Z7732 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4322,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1395,Z5262,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6676,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z551,Z4799,Z551,Z551⟩,⟨(R u93 Z1494 93),Z5501,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7011,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3495⟩,⟨⟨Z962,Z4979,Z962,Z962⟩,⟨(R u106 Z1756 106),Z5978,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2558 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5024,Z1042,Z1042⟩,⟨Z1830,Z6068,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z176,(R (R Z4155 u14 14) u78 78),Z176,Z176⟩,⟨(R u93 Z1292 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z6412,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7847 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4516,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1419,(R Z5330 u84 84),Z1419,Z1419⟩,⟨(R u108 Z2225 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u108 Z601 108),Z4874,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),(R (R Z5068 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1855 108),Z6212,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z7517,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,(R Z4192 u84 84),Z244,Z244⟩,⟨Z1344,(R (R Z5181 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2046,Z6518,Z2046,Z2046⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4741,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1440,(R Z5376 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R Z6838 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3351⟩,⟨⟨Z776,(R (R Z4919 u14 14) u78 78),Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),Z5693,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7372,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4050 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),(R (R Z5090 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,(R (R Z6306 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2754,(R Z7622 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R Z4266 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨Z2071,(R Z6600 u64 64),Z2071,Z2071⟩,(R Z3049 u124 124)⟩,⟨⟨Z533,(R (R Z4766 u14 14) u78 78),Z533,Z533⟩,⟨(R u29 Z1477 29),(R Z5427 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩,⟨⟨Z926,(R Z4947 u84 84),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5809,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4132 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1230 88),(R (R Z5113 u14 14) u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1968,(R (R Z6342 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u63 Z2789 63),(R Z7758 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z340,Z4336,Z340,Z340⟩,⟨Z1402,Z5271,Z1402,Z1402⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6704,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z559,Z4808,Z559,Z559⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7062,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3503⟩,⟨⟨(R Z985 u84 84),Z4985,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),Z5992,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z5047 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u44 44),Z6084,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u60 Z2639 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4167 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1316,(R (R Z5146 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u103 Z2024 103),Z6432,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u49 Z2907 49)⟩,⟨⟨Z392,Z4584,Z392,Z392⟩,⟨(R u60 Z1423 60),(R Z5341 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3318⟩,⟨⟨(R Z612 u80 80),(R (R Z4904 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5623,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 Z2473 108),Z7278,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1131,Z1131⟩,⟨(R u108 Z1861 108),(R (R Z6233 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2719 113),Z7533,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z270,Z4213,Z270,Z270⟩,⟨Z1352,(R Z5193 u84 84),Z1352,Z1352⟩,⟨Z2050,Z6533,Z2050,Z2050⟩,Z2999⟩,⟨⟨Z499,(R (R Z4751 u14 14) u78 78),Z499,Z499⟩,⟨(R Z1460 u84 84),(R Z5384 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6858,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5712,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),(R (R Z5096 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R (R Z6314 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2769,(R Z7696 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z305,(R Z4276 u84 84),Z305,Z305⟩,⟨Z1383,(R Z5231 u120 120),Z1383,Z1383⟩,⟨(R Z2107 u42 42),Z6620,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u60 Z3061 60)⟩,⟨⟨Z539,Z4779,Z539,Z539⟩,⟨(R u93 Z1486 93),(R Z5439 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z6942 u16 16) u80 80),Z2329,Z2329⟩,Z3434⟩,⟨⟨(R Z932 u84 84),Z4961,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3724⟩⟩,⟨⟨⟨Z141,(R (R Z4138 u14 14) u78 78),Z141,Z141⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z5121 u14 14) u78 78),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R u63 Z2796 63),(R Z7786 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4364,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1407,(R Z5281 u120 120),Z1407,Z1407⟩,⟨Z2209,(R Z6730 u64 64),Z2209,Z2209⟩,Z3207⟩,⟨⟨Z563,Z4817,Z563,Z563⟩,⟨(R u29 Z1504 29),Z5540,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7073 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3512⟩,⟨⟨Z992,Z4993,Z992,Z992⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z5007,Z1003,Z1003⟩,⟨Z1818,(R Z6026 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z161,(R (R Z4146 u14 14) u78 78),Z161,Z161⟩,⟨Z1254,(R (R Z5128 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u103 Z2008 103),Z6384,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7809,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨Z1412,(R Z5303 u120 120),Z1412,Z1412⟩,⟨Z2215,Z6759,Z2215,Z2215⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z573,(R Z4834 u120 120),Z573,Z573⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z7147,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R Z5059 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨Z2651,Z7490,Z2651,Z2651⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1328,(R (R Z5155 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u103 Z2029 103),(R Z6448 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u1 Z408 1),(R Z4714 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1428 60),(R Z5357 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6805 u64 64),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3327⟩,⟨⟨Z724,(R (R Z4909 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5654,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2737,(R Z7566 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z286,Z4236,Z286,Z286⟩,⟨Z1357,(R Z5206 u84 84),Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z6552,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z513,(R (R Z4756 u14 14) u78 78),Z513,Z513⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5404 u84 84) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6875,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3385⟩,⟨⟨Z883,(R Z4938 u84 84),Z883,Z883⟩,⟨(R u88 Z1647 88),Z5745,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2521 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4122 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1180 88),(R (R Z5103 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,(R (R Z6328 u16 16) u80 80),Z1954,Z1954⟩,⟨(R Z2781 u120 120),Z7721,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4298 u84 84) u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1392,Z5249,Z1392,Z1392⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6664,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z546,(R Z4794 u84 84),Z546,Z546⟩,⟨(R u93 Z1491 93),Z5476,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6950,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨Z957,Z4974,Z957,Z957⟩,⟨(R Z1737 u42 42),(R (R Z5972 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),Z5016,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,(R (R Z6044 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z166,(R (R Z4151 u14 14) u78 78),Z166,Z166⟩,⟨(R u93 Z1281 93),(R (R (R Z5134 u14 14) u78 78) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R Z6400 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,(R Z7836 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4496,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1416,(R Z5322 u84 84),Z1416,Z1416⟩,⟨(R u108 Z2222 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4864 u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1535 93),(R Z5582 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R (R Z5063 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1852 108),Z6180,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7496,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4183 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5163 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2043,Z6510,Z2043,Z2043⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z447 65),(R Z4735 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),(R Z5364 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6817 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3335⟩,⟨⟨(R Z772 u80 80),(R (R Z4915 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5663,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z7309,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z6296 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z7607,Z2749,Z2749⟩⟩,⟨⟨(R Z295 u78 78),(R Z4256 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1368,Z5216,Z1368,Z1368⟩,⟨(R u103 Z2063 103),Z6580,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z519,(R (R Z4762 u14 14) u78 78),Z519,Z519⟩,⟨(R u29 Z1471 29),Z5420,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3412⟩,⟨⟨Z906,(R Z4942 u84 84),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5803 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,(R (R Z5109 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1962,(R (R Z6336 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2785,(R Z7740 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z334,Z4324,Z334,Z334⟩,⟨Z1396,Z5263,Z1396,Z1396⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6680,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z555,Z4801,Z555,Z555⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R Z7033 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3496⟩,⟨⟨Z979,Z4980,Z979,Z979⟩,⟨Z1761,Z5980,Z1761,Z1761⟩,⟨Z2575,(R (R Z7444 u16 16) u80 80),Z2575,Z2575⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z5025 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6070,Z1831,Z1831⟩,⟨Z2628,(R (R Z7479 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z178,(R (R Z4156 u14 14) u78 78),Z178,Z178⟩,⟨Z1304,(R (R Z5142 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u103 Z2021 103),Z6416,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7851 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4556,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u60 Z1420 60),(R Z5335 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R (R Z6787 u16 16) u80 80),Z2230,Z2230⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u108 Z606 108),(R Z4894 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5606,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u108 Z2466 108),Z7205,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1858 108),Z6216,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2708 113),Z7520,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4194,Z247,Z247⟩,⟨Z1347,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1347,Z1347⟩,⟨Z2047,Z6520,Z2047,Z2047⟩,Z2990⟩,⟨⟨(R Z483 u42 42),Z4742,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1442,(R Z5377 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4923,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5694 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7391 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4051 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1170 u24 24),(R (R Z5091 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,(R (R Z6308 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2755,(R Z7626 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R Z299 u78 78),(R Z4268 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2074,Z6608,Z2074,Z2074⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z535,(R Z4768 u84 84),Z535,Z535⟩,⟨(R (R u29 Z1483 29) u61 61),Z5432,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3427⟩,⟨⟨Z927,(R (R Z4948 u84 84) u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5853 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4134 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1235 88),(R (R Z5116 u14 14) u78 78),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1969,(R (R Z6344 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2791,(R Z7762 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u103 Z341 103),(R Z4354 u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R u106 Z2179 106),(R Z6708 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z560,(R Z4809 u120 120),Z560,Z560⟩,⟨Z1500,Z5533,Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨(R Z986 u84 84),Z4986,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5049,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u44 44),Z6092,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u60 Z2645 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z189,(R (R Z4168 u14 14) u78 78),Z189,Z189⟩,⟨Z1321,(R (R Z5148 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u103 Z2025 103),Z6434,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u88 Z395 88),(R Z4606 u120 120),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1424,(R Z5346 u84 84),Z1424,Z1424⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6793,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5638,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2478 108),(R Z7286 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1862 108),(R (R Z6234 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2726 113),Z7552,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,Z4215,Z276,Z276⟩,⟨Z1353,(R Z5196 u84 84),Z1353,Z1353⟩,⟨(R Z2051 u39 39),Z6536,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5385 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R Z6862 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1637 88),Z5719,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1175 88),(R (R Z5097 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,(R (R Z6316 u16 16) u80 80),Z1947,Z1947⟩,⟨Z2770,(R Z7704 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z308,(R Z4277 u84 84),Z308,Z308⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6624,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z541,(R Z4780 u120 120),Z541,Z541⟩,⟨(R u93 Z1487 93),Z5441,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨(R Z933 u84 84),Z4964,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1733 u42 42),Z5960,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2551 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩,⟨⟨⟨Z152,(R (R Z4140 u14 14) u78 78),Z152,Z152⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z5122 u14 14) u78 78),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,⟨(R u63 Z2802 63),(R Z7790 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z345 103),Z4373,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1408,Z5283,Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z6732,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3208⟩,⟨⟨Z564,Z4821,Z564,Z564⟩,⟨(R u29 Z1505 29),Z5553,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3521⟩,⟨⟨Z993,Z4996,Z993,Z993⟩,⟨(R u103 Z1808 103),Z6012,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27629 ok27629)
