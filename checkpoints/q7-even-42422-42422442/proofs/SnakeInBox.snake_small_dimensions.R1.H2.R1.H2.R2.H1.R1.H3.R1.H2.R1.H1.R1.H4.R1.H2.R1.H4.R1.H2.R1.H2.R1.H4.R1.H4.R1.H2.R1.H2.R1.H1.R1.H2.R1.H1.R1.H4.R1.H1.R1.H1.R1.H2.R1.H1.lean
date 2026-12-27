import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 7305739396888977145876) (lf 57349)) (node (lf 1269787) (lf 112161125466188) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 900806794409476126) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 936833943771676680) (lf 16980353229) (lf 16980353229))) (node (node (lf 40133315338247) (lf 3473729) (lf 129756331606096) (lf 40133315338247)) (node (lf 1035927981531652258) (lf 79170474868752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 8264925065921484406828) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 13154607172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 8560226106682844512324) (lf 7527046286980976582794)) (node (lf 12819226767) (lf 900803493190172696) (lf 12819226767) (lf 12819226767)) (node (lf 44535388872717) (lf 819754093865517108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1098986071620747332) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840614172431630340) (lf 13087522846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 900805694897848348) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 138546787287104) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 7305793433487435923464) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1597587) (lf 3293463) (lf 7305739397988488773654) (lf 1597587)) (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 9298122870339612098590) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 1130511268005314572) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 684626317392527492) (lf 3391821) (lf 17181868148) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 7379400274593406222360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 16846340214) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 10939924496) (lf 9003074085033454960744) (lf 96217938927759)) (node (lf 7717937171) (lf 138548666662936) (lf 7717937171) (lf 7717937171)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 1130538760359821392) (lf 16040935598) (lf 16040935598))) (node (node (lf 17044108140551) (lf 810742501865848876) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272537) (lf 963880278936961096) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 9003074032256896827400) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 17181212708) (lf 13221568645)) (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 1135006070465789992) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 891797947900542990) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3490145) (lf 9076680879959936892964) (lf 1155085)) (node (lf 33538124849165) (lf 918817891967893528) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 9298167914032467279916) (lf 7047028805) (lf 7047028805)) (node (lf 15638249700) (lf 891803996086911014) (lf 15638249700) (lf 15638249700))) (node (node (lf 1225023080250834952) (lf 89620398899224) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93089501971846011145191444) (lf 810733698323644444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750363153) (lf 963870381587300406) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 12080144436) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 94568603549726) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 14362001492) (lf 778267) (lf 778267)) (node (lf 210014640652350) (lf 135249326424076) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 17181376568) (lf 4764917767)) (node (lf 125906229502117) (lf 7379409277394614468624) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 13690830888) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130531059751780372) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3244399) (lf 8560181064089500958776) (lf 112709673787531)) (node (lf 15906218125) (lf 95667712540696) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035209) (lf 112161863598126) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722662989) (lf 1044936279022436408) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 89620667334684) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 7527082315773431414812) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718215763) (lf 1008906379606097974) (lf 7718215763) (lf 7718215763)) (node (lf 139104664461493) (lf 130851011411976) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 1135007169977540662) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717040857240) (lf 8264952079822667284510) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 698134917183275016) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 129751902421006) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 90170020102166) (lf 1138821)) (node (lf 1286299) (lf 112161125695564) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 918821192918990878) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130533257969762312) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 129757942218856) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 900799095949033488) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 7896017206044386557996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 13959913552) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3539325) (lf 1153049061109858372) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 963853888912883736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 12080119860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1130517868967493702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 963857187447791646) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 8265060165114212745244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1135030259721961536) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 1153029265873731592) (lf 974965) (lf 974965)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 8707908120375079010326) (lf 1409359877)) (node (lf 34636696838159) (lf 917571) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 810742494416699432) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1130531059214909452) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803498022609030) (lf 3211601) (lf 8707610890496253411364) (lf 900803498022609030)) (node (lf 3020251147) (lf 711652306692849688) (lf 3020251147) (lf 3020251147)) (node (lf 4899528773) (lf 8265060173910305767468) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 79170474893328) (lf 1153056760107286632) (lf 711647915559436422)) (node (lf 12282388627) (lf 1134990677303263256) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 12080513076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 1130537662458789992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 94568939421740) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1134992876326748188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 117661435084876) (lf 794709) (lf 794709)) (node (lf 1711436585662906428) (lf 81373255860236) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 127554489745446) (lf 11074183301)) (node (lf 1368227) (lf 7379382255796850196496) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 112155286831144) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559941) (lf 3195235) (lf 1153049058962374692) (lf 15944059559941)) (node (lf 11068532865973856059428) (lf 6420241640352802766872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416009) (lf 8264952088618760306734) (lf 5436416009) (lf 5436416009)) (node (lf 15638233288) (lf 1130533259983028262) (lf 15638233288) (lf 15638233288))) (node (node (lf 114908697059465) (lf 734173611149213724) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 10469310492) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226405969936) (lf 918834385179476022) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 1008905283517022260) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 9297933719155262193694) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 123159664394326) (lf 1810643) (lf 1810643)) (node (lf 2105596) (lf 8707601870102859120652) (lf 2105596) (lf 2105596)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 129755526299716) (lf 11208302727)) (node (lf 1026919682161262724) (lf 819734300642836496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 14362001448) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 10403102742) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3457393) (lf 9076689898154307928120) (lf 95117487743109)) (node (lf 61026049810447) (lf 9297942723055982067736) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044945627757707400) (lf 123156980039726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429645) (lf 1130537659237564472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9297969746852769595420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 109958679560256) (lf 7852433477) (lf 7852433477)) (node (lf 134706416615604) (lf 6789140484234552836104) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677893641) (lf 548928) (lf 1677893641) (lf 1677893641)) (node (lf 499763) (lf 819741999237611550) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 698139315229851656) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 1153022669206519822) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 108861718052886) (lf 1138823)) (node (lf 1286173) (lf 688163) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1130537656016338952) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 17181769832) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 117657408552976) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 819749695819005996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 15838961772) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750407) (lf 3441023) (lf 1153035867104346182) (lf 25840603750407)) (node (lf 11678351504) (lf 112160387203096) (lf 11678351504) (lf 11678351504)) (node (lf 114912724082885) (lf 109963242962996) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 1071965573368102982) (lf 7584211047) (lf 7584211047))) (node (node (lf 6641530511650192507012) (lf 94568939094056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108003719927611542) (lf 117661166649416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974905) (lf 1153030365385375752) (lf 974905) (lf 974905)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 107763145932836) (lf 2483134469)) (node (lf 105014031999119) (lf 16913031292) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 1135001672419213352) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3359067) (lf 7231952429390097743908) (lf 2885787659)) (node (lf 15772000427) (lf 711652309645639704) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 138550008840236) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 1071946881670430756) (lf 7047258185) (lf 7047258185))) (node (node (lf 783713206178758790) (lf 1134986279256612880) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 711654505716105244) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171728) (lf 140754334580840) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 87421443301523) (lf 95668450885678) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 10603528222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794697) (lf 963882476215369804) (lf 794697) (lf 794697)) (node (lf 141304224719037) (lf 101164465455116) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1006706695) (lf 3375401) (lf 107764488110136) (lf 1006706695)) (node (lf 29140078370853) (lf 684626315713904656) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015575691422) (lf 123151745286184) (lf 105015575691422) (lf 105015575691422)) (node (lf 1990851) (lf 10403086356) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3178857) (lf 1153022670817132582) (lf 42334217707533)) (node (lf 11611234469) (lf 94568200896536) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1107976778201088038) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940557) (lf 783712101566103580) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 117659958689846) (lf 123709085556881) (lf 123709085556881)) (node (lf 64329148440629) (lf 1153003977105915912) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7895918115861830975622) (lf 12215148598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 783713202218582046) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 138553498501216) (lf 1827027) (lf 1827027)) (node (lf 17249042656) (lf 1153049057351761932) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 114362497499206) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 94567664025616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 123151745450024) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1044920335768289302) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3277173) (lf 9076870042139403075640) (lf 112711552868493)) (node (lf 11142328850567594852390) (lf 810731501447970840) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 1008901980485746734) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 891820488761327684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 774708756708950046) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 8264961085922410414108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 688192) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 1153011673687425032) (lf 974963) (lf 974963))) (node (node (lf 101715094462613) (lf 13422362659) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 86867056263198) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 738675560167014408) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 130851950936086) (lf 1204363)) (node (lf 10478164998020038606860) (lf 14362001443) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1008893184392724510) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432581) (lf 3227975) (lf 134156391448686) (lf 84122371432581)) (node (lf 57727112224777) (lf 1008885487811330064) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 963864884029161516) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 16846274670) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 98966985793588) (lf 1153049061244076102) (lf 87420906365067)) (node (lf 1466419) (lf 10201235480) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 918833285667848244) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666995246) (lf 1130538759688732742) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733704834072708) (lf 112163272884264) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 963856087936303132) (lf 101717107859607) (lf 101717107859607)) (node (lf 712789) (lf 1008916274136907848) (lf 712789) (lf 712789)) (node (lf 860217) (lf 8707908112678497615880) (lf 860217) (lf 860217)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 129753378816036) (lf 4630814725)) (node (lf 999903581552459918) (lf 123151745450051) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 98960341893160) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130494775464869902) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3318163) (lf 7305793448880598712356) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 810731499300388888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1135001672419541036) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 828753601303609382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 810737553325326360) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 9298167918430513791028) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 1099009161364930670) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985504407) (lf 1008901980485435427) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 963882477960216652) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 127552744914956) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 129754720993336) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 711647908646338576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 109956800512040) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 828747553519894548) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 1153049059096592422) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 6641611576436974796824) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 95663149285422) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 774704905331245084) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159329734800) (lf 1008906378532257846) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329300533) (lf 107761266884616) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7896026205551422750854) (lf 963870381587324982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825541145) (lf 7527082316872943042590) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 1008923971792142422) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 101164599672846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 134153707094086) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 123152819290152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1107970730551590934) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3187075) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 16040452267) (lf 7527091320773662916632) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 1008901981559586862) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1044942876092203076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 89620801388574) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 1008892084880932892) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 16912449600) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 9002758780282980319240) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122707067016) (lf 13690830883) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548459) (lf 1134993975837982750) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1130504670667014152) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 130851816718356) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3211535) (lf 1153022669609173012) (lf 548871)) (node (lf 237595) (lf 112155823800387) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 9298059819944828796958) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1130517864806744072) (lf 14832738461) (lf 14832738461))) (node (node (lf 13745036271621) (lf 3506497) (lf 130855843250256) (lf 13745036271621)) (node (lf 1035923583015338118) (lf 1008885487811166224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878649893058) (lf 810742495222071340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 1153035866970128452) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 918817891968090136) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162573) (lf 7896026217641687826484) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1130537660042870852) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657363) (lf 89620801552414) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 112160655638556) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 1008923970718318656) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 7674728314962298044424) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 9076626829067826954262) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 1008893185466564638) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 1130512367516958732) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 17181884534) (lf 7379382255801213173892)) (node (lf 10920940896786378424328) (lf 7526974227183351070744) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035945575395639430) (lf 7896107278036934131756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 2097179) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 9664225296) (lf 1153051262549065832) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 963853888913047576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960629957) (lf 12080283700) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 1130533264412213352) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650343447) (lf 94568939257900) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 963856089681149980) (lf 105015642742935) (lf 105015642742935)) (node (lf 712777) (lf 1008916275210747976) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 101166210285606) (lf 10000375941)) (node (lf 352291) (lf 684626310882066448) (lf 352291) (lf 352291)) (node (lf 516151) (lf 900819985864507432) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1130512367651176462) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3514795) (lf 8560181053094384680996) (lf 15944059559947)) (node (lf 59927477723173) (lf 10200875032) (lf 59927477723173) (lf 59927477723173)) (node (lf 4899512329) (lf 6715425586424339398702) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542600) (lf 1130512369261789222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79724190736521) (lf 107212584943640) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 819740897712603164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843385361) (lf 1008906378532094006) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 98966985932852) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 774706002963824670) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 15033172052) (lf 680011) (lf 680011)) (node (lf 210014640521278) (lf 17181016076) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 108864805060676) (lf 4765048839)) (node (lf 810742502000967812) (lf 7526983229984559317008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 1008918473160097832) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130534358286712852) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3285391) (lf 8707755016679445807160) (lf 95118293049483)) (node (lf 130303739076749) (lf 783709903683698712) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 8265060175009817395246) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930637) (lf 1130531062167699512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 85767544659996) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 98966515908636) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 13422362688) (lf 16309215443) (lf 16309215443)) (node (lf 138554908754148) (lf 135249057988616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677910025) (lf 112161125400640) (lf 1677910025) (lf 1677910025)) (node (lf 12416630936) (lf 810734801861902366) (lf 12416630936) (lf 12416630936)) (node (lf 9224371956932425629850) (lf 1130480481410842632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 91269531746326) (lf 1204357)) (node (lf 1302683) (lf 112163273179212) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 9298077834343338311710) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 1071941932593037320) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 130857453863016) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 900799097828081680) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 810742498443296812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 16846028880) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204103) (lf 3359103) (lf 9003074065242245660740) (lf 17043571204103)) (node (lf 11745468561) (lf 1008889885857677336) (lf 11745468561) (lf 11745468561)) (node (lf 100344827885064449117683724) (lf 98961684168756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 1044943975603830854) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339658901) (lf 1008895937332641822) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 918820093407363100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 138546787516480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913337) (lf 7674737322161552801800) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 1153051257046138902) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 1597552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 918828887084204072) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1130533258238197772) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803498022609028) (lf 3244369) (lf 9002758795676143108132) (lf 900803498022609028)) (node (lf 90068884478223274941366282) (lf 7379409281792660979736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 11543412780) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 882795697320525860) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 107212048072720) (lf 1153055660864077932) (lf 783705509597364358)) (node (lf 16308953267) (lf 8265105198911463276568) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 138550545711156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1108013062084804712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517438318590189256710) (lf 963864884028997667) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 810734797835272222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256153) (lf 123158993305676) (lf 6510256153) (lf 6510256153)) (node (lf 1711436585126035516) (lf 82472767504396) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 130853024677926) (lf 13221666949)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 524328) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1098963530759962638) (lf 1990891) (lf 1990891))) (node (node (lf 42332338626565) (lf 3228003) (lf 1153051257985663012) (lf 42332338626565)) (node (lf 11068532857727317475340) (lf 6715389545532692463640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 9297969756748374245422) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1071947981182058534) (lf 1925227) (lf 1925227))) (node (node (lf 14026940559) (lf 711654507528044572) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 85767544438812) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078722576) (lf 7896125297933001785398) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389566579) (lf 1153002877594271752) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 783713200876404766) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 14362214486) (lf 1810635) (lf 1810635)) (node (lf 17249042656) (lf 8781388846397831544844) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 130855037943876) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 79169132494864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 15033172008) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 738672804676984854) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3482023) (lf 9003056044246666379320) (lf 112709673787525)) (node (lf 34637770711055) (lf 6715425574329711493144) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249747592) (lf 11677859886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 59930162339885) (lf 1130538758749208632) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1220629) (lf 89620667564060) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 13690830912) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980596) (lf 8560027915313891016712) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410069) (lf 10939433024) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1130484879457419272) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 114359276273686) (lf 1204359)) (node (lf 10478020865789331144716) (lf 1335380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 10604118046) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 1107970729612066824) (lf 778271) (lf 778271))) (node (node (lf 84122371432583) (lf 3342661) (lf 130857722298476) (lf 84122371432583)) (node (lf 57727112241161) (lf 123154966773776) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 8264961094718503436332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 16846258284) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961376916589078724614) (lf 3473791) (lf 8707908146763358076998) (lf 9961376916589078724614)) (node (lf 11678351504) (lf 918817892505059352) (lf 11678351504) (lf 11678351504)) (node (lf 114912724082829) (lf 900818887158333492) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1130534361642156102) (lf 7584210991) (lf 7584210991))) (node (node (lf 702645114753925252) (lf 95668450738216) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 123155772080156) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553853078) (lf 123158724870216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958569) (lf 8560226073697495678984) (lf 958569) (lf 958569)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 108862657576996) (lf 4630618117)) (node (lf 855771350710796430) (lf 117653516222499) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091037) (lf 900815587817930792) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 698139315632504846) (lf 827427) (lf 827427))) (node (node (lf 9597722763) (lf 3391835) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 11745452171) (lf 8264852997332330070040) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 963864884029325356) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 1098968479434702884) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187857) (lf 734172511369134104) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 6346391615862070296604) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 963869283820683316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662138960) (lf 1130534364192292972) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615582834835) (lf 918829992434565166) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 86867056066590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794649) (lf 1008918473160163404) (lf 794649) (lf 794649)) (node (lf 141304224653501) (lf 107761535320076) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 108863999754296) (lf 1543577607)) (node (lf 55528357437477) (lf 5829873768000938803216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441187619047702584) (lf 7516717096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 738675560972320788) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888517) (lf 3211625) (lf 8560181054193896308774) (lf 24740957888517)) (node (lf 11611234445) (lf 7895981166252251250712) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1130538757541249062) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940553) (lf 810737553593761820) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573461) (lf 94568469331996) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 90169080578056) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551489900690) (lf 12214362166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953443865) (lf 8264925058224903012382) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 16912449648) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 1153051256375050252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 127556637229126) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 95667175669776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 55531042086981) (lf 7516880936) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 1130531059885998102) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3252619) (lf 1153052358839484472) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 8264952076524132401176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 95665028497454) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 1130512371275055172) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 918820090991345692) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 14362001472) (lf 5839151175) (lf 5839151175)) (node (lf 974951) (lf 6789149491433807593480) (lf 974951) (lf 974951))) (node (node (lf 101715094462601) (lf 13422362691) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 963857187447767070) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 747682759421771784) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 134150485868566) (lf 1335435)) (node (lf 103914386137229) (lf 14362632278) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 86868935475230) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499205) (lf 3260743) (lf 135255903092846) (lf 110510650499205)) (node (lf 57728185999369) (lf 9298167898639304491024) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 1008900880973955116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 16375832692) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 10939662403) (lf 8707908152260916215888) (lf 96216999387275)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935654) (lf 1044949473161969744) (lf 16040935654) (lf 16040935654))) (node (node (lf 810733705035423876) (lf 1335336) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669479) (lf 1008892084881096732) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 109958679658568) (lf 5839167513) (lf 5839167513)) (node (lf 1693418338862825528) (lf 8781695088973470040072) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 130852890460196) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 7516880931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 98961684070440) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3375457) (lf 8560172045895129923620) (lf 13624270987)) (node (lf 1417261) (lf 819738698689347608) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 963864885774172204) (lf 5436416069) (lf 5436416069)) (node (lf 7047028777) (lf 1130504672680280102) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 711654508668895260) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1135006070466281524) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896947) (lf 1130537662861443182) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171548823) (lf 1008901984982138926) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 774706001621647390) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 9298122895628379537484) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 129751768203276) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 130854232637496) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 6346391609265000529936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 963880277192015912) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 1130504671472320532) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 1153051258119880742) (lf 81000834017446539126980612)) (node (lf 15906218149) (lf 6715398552731947221016) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 1008901980485582894) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1130512370469748792) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329702032) (lf 8265105215404137693238) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329169461) (lf 108860778528776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 1008906378532012067) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 9298167937122211463254) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3375425) (lf 135253218738246) (lf 1122313)) (node (lf 100617059360903) (lf 8264952072126085890064) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1135030259721961512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 11007123492) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 8560181070686570725444) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 100065759117336) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 9298167915131978907694) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 1130531062973005892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509573) (lf 918823944785068062) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 85769423683612) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 117653516222528) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 1153012773199069192) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640532) (lf 13690830915) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548443) (lf 7527172388865490616350) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 134150351650836) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 8707908119275567382548) (lf 77978150488493595035746308)) (node (lf 253979) (lf 112163272949836) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 112160789856286) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1044920334828765192) (lf 16980353181) (lf 16980353181))) (node (node (lf 22541666230281) (lf 3522881) (lf 135253889826896) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 7527172381168909221904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 918844288368394372) (lf 7527082324569524437036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 13288824902) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 8707908145663846449220) (lf 7527046286980976582788)) (node (lf 16040452239) (lf 10201071640) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 8264961099116549947444) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1107993270875504708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190675) (lf 86867056287774) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 918820091528314908) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 117655261069376) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805122822326) (lf 8560172030501967134728) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1153022669743390742) (lf 1089541)) (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 936833944040112140) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900799099506311300) (lf 3490125) (lf 6789149506826970382372) (lf 900799099506311300)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 112161729380396) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 2097307) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 13087408144) (lf 1153052362060709992) (lf 96217938911367)) (node (lf 12282405043) (lf 1008889885857841176) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 117659824472116) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 1071984265065775208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 918828892922937388) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 1008892085954936860) (lf 135802505322663) (lf 135802505322663)) (node (lf 712729) (lf 9298167929425630068808) (lf 712729) (lf 712729)) (node (lf 1711436585663037532) (lf 1153052355618258952) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 108862791794726) (lf 11074117765)) (node (lf 417827) (lf 6420151563962208682000) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 1008906378532012072) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 936833944174329870) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3539297) (lf 8707908128071660404772) (lf 24740957888523)) (node (lf 59926403915789) (lf 963853888912687128) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 98967723868206) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1044926383417786406) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956877) (lf 963853888912908312) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 85766202261532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 109963377180726) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 76974940848136) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 963869282075574307) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 8264916051025648255006) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955020955674) (lf 917588) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014103650366) (lf 6789140486433576091660) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 114362363281476) (lf 9597689991)) (node (lf 1026919682631049378) (lf 86871082516496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 1135019264605519912) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1130537656821645332) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3375473) (lf 8781541992974418231352) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 7895990173451506008088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 11677630510) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 1071957876786708536) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 107212853379100) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 109956800512064) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 17180983304) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410071) (lf 524323) (lf 3825410071) (lf 3825410071)) (node (lf 12416614552) (lf 9297969747952281223198) (lf 12416614552) (lf 12416614552)) (node (lf 1810525) (lf 698136016694919176) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 101165136543766) (lf 1335429)) (node (lf 1269907) (lf 1135019267223158860) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 10603888670) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130534357481406472) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 134155988795496) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 112159850332176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3383707) (lf 1153052359644790852) (lf 25840603766799)) (node (lf 11678351504) (lf 1134990677303099416) (lf 11678351504) (lf 11678351504)) (node (lf 100344827939109294114947084) (lf 1008905279020466228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 1134996726899245086) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 9298077833243826683932) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 112163608428616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974953) (lf 8560181037701221892104) (lf 974953) (lf 974953)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 91270471270436) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 16912769148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 1008900880973791272) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668560) (lf 1130537656284774412) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1138699) (lf 3211609) (lf 9076545771971115532324) (lf 1138699)) (node (lf 11745468587) (lf 7526983234382605828120) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 117659287601196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 891802896575283236) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206245908618) (lf 1008895936393117712) (lf 1153056760509939822) (lf 783713206245908618)) (node (lf 1482805) (lf 963853890657894424) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 963869282075836468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695761) (lf 1130538761970434152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 1008900880973791267) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 900806791724859422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696393) (lf 13691125836) (lf 696393) (lf 696393)) (node (lf 14020088509751603462204) (lf 90169349013516) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 135251071254566) (lf 13221798021)) (node (lf 1466531) (lf 684626313834856464) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 5637668904) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130537656418992142) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3309923) (lf 7305739406784581795878) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 774702703086764056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047028745) (lf 819750793988456494) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 1098969578946330662) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940489) (lf 774708756574732316) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 1008892084880736284) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 8265060179407863906358) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679253) (lf 82472499068936) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145159) (lf 100066497396790) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638497305) (lf 7527055295275178770462) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 138552827412566) (lf 2056413) (lf 2056413)) (node (lf 17249042656) (lf 9076536751577721241612) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 135253084520516) (lf 10134610055)) (node (lf 1368103) (lf 900799095143464976) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 917544) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 747682760361295894) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293082253) (lf 3391859) (lf 9076843020541638803512) (lf 95118293082253)) (node (lf 61027123585063) (lf 810731500105793560) (lf 61027123585063) (lf 61027123585063)) (node (lf 1044949476249731208) (lf 138550143057966) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 140749837656120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496403) (lf 1134992876326379548) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 819740899725983772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 112155823800384) (lf 7852433429) (lf 7852433429)) (node (lf 138554908639412) (lf 8707601867903835865096) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3825410057) (lf 5637693504) (lf 3825410057) (lf 3825410057)) (node (lf 516147) (lf 918821190502973470) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 698140414741495816) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 8560172033800502018062) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 127553416003606) (lf 1335431)) (node (lf 10478164980977407000588) (lf 688195) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130538755527983112) (lf 15101321431) (lf 15101321431))) (node (node (lf 110510650499207) (lf 3162439) (lf 135255768875116) (lf 110510650499207)) (node (lf 31338833158153) (lf 9664593936) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 918828887084367916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 15972810779) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 3506559) (lf 8781695123058330501190) (lf 9961448974183116652550)) (node (lf 1425552) (lf 7896125281440327368728) (lf 1425552) (lf 1425552)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 1130537660177088582) (lf 7449960495) (lf 7449960495))) (node (node (lf 810733705035423890) (lf 10939269160) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105015777091735) (lf 10469900316) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 13422690376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597305) (lf 8707800026287440527368) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 114360215797796) (lf 2483200005)) (node (lf 999886538786652302) (lf 117658683621460) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 11677319208) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 698140415144149006) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3473755) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 15772016811) (lf 774702701744554008) (lf 15772016811) (lf 15772016811)) (node (lf 7047028807) (lf 1008900880974118956) (lf 7047028807) (lf 7047028807)) (node (lf 7584161865) (lf 1107975678689460260) (lf 7584161865) (lf 7584161865))) (node (node (lf 9346855575561) (lf 702645109250031640) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 711654507326717980) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 1657386792527921232) (lf 1130537662727225452) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118207768879251) (lf 11678277678) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 1008893184392364062) (lf 1515577) (lf 1515577)) (node (lf 598041) (lf 112157702914124) (lf 598041) (lf 598041)) (node (lf 139104664527037) (lf 108861046964236) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 114361557975096) (lf 2617319431)) (node (lf 55528894308389) (lf 702640709391581200) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441187619047702584) (lf 918844280247222312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 747682760227078164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932933) (lf 3309929) (lf 8707908129171172032550) (lf 42333143932933)) (node (lf 15906218155) (lf 8264916047727113371672) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 900815587818078254) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 140748629696550) (lf 15906726059) (lf 15906726059))) (node (node (lf 936828446616682632) (lf 819740898585133084) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447589) (lf 7895981168451274506268) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 12214730806) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566517) (lf 91268592222216) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026202252887867526) (lf 100066497560630) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543145) (lf 783713204097630238) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 1135024762163740756) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 82472901722126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 129755660517446) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 783705505637187600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 138546787287080) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1071941933532561430) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 3424633) (lf 9076897063737167347768) (lf 112710479093893)) (node (lf 11745452199) (lf 9297969744653746339864) (lf 11745452199) (lf 11745452199)) (node (lf 15772246155) (lf 8265105211006091182126) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 936856485035114564) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190542357) (lf 810737553727979550) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 10469507100) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376054855) (lf 15033172032) (lf 6376054855) (lf 6376054855)) (node (lf 974935) (lf 8560036922513145774088) (lf 974935) (lf 974935))) (node (node (lf 101715094446217) (lf 13423370312) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 1008893184392560670) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130494775062216712) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 114359142055956) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3211543) (lf 135249997512726) (lf 1597579)) (node (lf 846763051944411276) (lf 14362001475) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 1134993975838146590) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 1130494775330652172) (lf 6510321745) (lf 6510321745))) (node (node (lf 110511187370117) (lf 3293511) (lf 17181818990) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 702645107438092312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 963880284776317062) (lf 94565516705836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 16509747227) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 711647910458277904) (lf 1153049061915164752) (lf 87420906365063)) (node (lf 3557187603) (lf 123155503644696) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1130531063778312272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 10939662376) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 85769423847452) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 1135017065582329928) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 9003056017858387312648) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 134151425392676) (lf 10000343173)) (node (lf 1335331) (lf 13087146068) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 1008905279020367912) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3408225) (lf 8707745998485074772004) (lf 13624500363)) (node (lf 24741897609229) (lf 83567179005976) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250851340) (lf 10201096216) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 12214337590) (lf 53331750395921) (lf 53331750395921)) (node (lf 13651122103080490516530) (lf 1108016360619688046) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 100615582834823) (lf 95668451278894) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558569) (lf 7379472335485979164702) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 1008918474234003532) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 130851279847436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 134152767569976) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 6641539514444890226704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011896) (lf 1008916274136809512) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 1130512368053829652) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3309933) (lf 7305793459875714990136) (lf 86321394720907)) (node (lf 12684992653) (lf 783709902341521432) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 7527172397661583638574) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 936849887965347896) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 10469531676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229187940496) (lf 963870383332311094) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434676543674628493180980) (lf 127552476479496) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 1008906378532118582) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717040857240) (lf 810734799982854174) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 1135024762163953750) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 114358739402766) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 17181491270) (lf 13745036271623)) (node (lf 127005875364007) (lf 100065222246416) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 138546787516456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 11141341222) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 8707755023276515573828) (lf 7526974222789667537028)) (node (lf 11745419407) (lf 8264961083723387158552) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140421) (lf 819754092523339828) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 1134992876326354972) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 123151745450048) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 8560117987306438590472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101165338640520) (lf 13691805772) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1130511267736879112) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 135249863294996) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1106053) (lf 3293455) (lf 1153051256911921172) (lf 1106053)) (node (lf 221203) (lf 1008918473160097859) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 918821191039942686) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 17181573200) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 109960827043856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 98967589650476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 16845946950) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3506557) (lf 8781695121958818873412) (lf 1171471)) (node (lf 131403384971431) (lf 83568521379864) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 918833285130879028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1130538759554515012) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626131) (lf 963857187447529502) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7896125283639350624284) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 123152819290176) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913385) (lf 8707745983091911983112) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8560181045397803286550) (lf 872488965)) (node (lf 1302559) (lf 1335408) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1134993975838375966) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095056) (lf 1044920335097200652) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900803497552822404) (lf 3178833) (lf 8560036937906308562980) (lf 900803497552822404)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 7896125292435443646508) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 2097403) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 89619862028304) (lf 9076897090125446414440) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 83570400591896) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650327059) (lf 11544059948) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 9298167905236374257692) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 13690896460) (lf 6510256201) (lf 6510256201)) (node (lf 1711436585663037500) (lf 1153056753664835592) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 114360350015526) (lf 13221601413)) (node (lf 1351843) (lf 684626312492679184) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 109955995140136) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3162467) (lf 9003056033251550101540) (lf 42333143932939)) (node (lf 11068316684945203691532) (lf 1008889885857480728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047094345) (lf 7896017207143898185774) (lf 7047094345) (lf 7047094345)) (node (lf 15638249672) (lf 1130531060959739942) (lf 15638249672) (lf 15638249672))) (node (node (lf 9731956873) (lf 1134990677303123992) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 900805692213231644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632368042000) (lf 112162400469046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056519836713138) (lf 81372987424776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 963869287243235380) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 774706004842872862) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 16912449620) (lf 1827037) (lf 1827037)) (node (lf 17249042656) (lf 7231862344203410636812) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 127556503011396) (lf 10134560903)) (node (lf 1026915284114751620) (lf 711647911599128592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 688168) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1107970730417373204) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720901) (lf 3408241) (lf 9002902921859335503928) (lf 86321394720901)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 117659421818926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 1130534360702631992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 963856087935901724) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 810733702350274588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771729391762) (lf 963880277192015936) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554908754100) (lf 6125057697579801018376) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 31337759285257) (lf 1335360) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 100066161770526) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130481580922486792) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 17181032462) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 107762206408726) (lf 1597573)) (node (lf 1269899) (lf 1135019264605519939) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 117658348077086) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1098963530357309448) (lf 778327) (lf 778327))) (node (node (lf 79791760605869320014209030) (lf 3260741) (lf 135255500439656) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 9664364560) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 100067101294636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 3408255) (lf 8560226107782356140102) (lf 25840603750411)) (node (lf 1425580) (lf 109961363914776) (lf 1425580) (lf 1425580)) (node (lf 100344827939109294114897932) (lf 1135006070465888308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211051) (lf 1130533262130511942) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339626117) (lf 1134993975838007326) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 10469670940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 13422461000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986815033) (lf 8707754990291166740488) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 101166076067876) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 16912449603) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 94565516541992) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1107970729880502284) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1006739467) (lf 3277145) (lf 1153012775078117412) (lf 1006739467)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 123156845821996) (lf 5436416071) (lf 5436416071)) (node (lf 7584161893) (lf 1044925283906158628) (lf 7584161893) (lf 7584161893))) (node (node (lf 783713206245908614) (lf 1134996725959720976) (lf 1153056760912593012) (lf 783713206245908614)) (node (lf 31339638579237) (lf 1008889886931681304) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 98963563380788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662171752) (lf 140753058881640) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84023517546408279848181766) (lf 1135001675037114412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 918821190502776862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696345) (lf 138552156323916) (lf 696345) (lf 696345)) (node (lf 141304224719085) (lf 91268860657676) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3326247) (lf 17181229094) (lf 1105927)) (node (lf 1351717) (lf 7895891089861657165840) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 117653516058664) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1107970730014720014) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 3342691) (lf 8560118003799113007142) (lf 42333143965709)) (node (lf 11068532865973856010252) (lf 7527046284777389129752) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 100067235512366) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 1130537658029604902) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 85769423487004) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 12214501430) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 8707538817509052563464) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6715326495144419672198) (lf 918834390481076278) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 95668115193886) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 15033303136) (lf 1810587) (lf 1810587)) (node (lf 2105568) (lf 1153022669072302092) (lf 2105568) (lf 2105568)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 17181474884) (lf 11208351879)) (node (lf 30239724216359) (lf 9664004112) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 117653516222504) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 3539315) (lf 1153051259327840312) (lf 112710479126669)) (node (lf 61026049777679) (lf 98966247473176) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 963865983540953134) (lf 7181279307) (lf 7181279307)) (node (lf 110016824881924623630630988) (lf 140754334187576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7896026204447548293148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1008918473160097856) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9002749773083725561864) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 10939662400) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 10603724830) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 10402988040) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 129752439291926) (lf 1597575)) (node (lf 10478164998020038606868) (lf 1597524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 963857187447930910) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 140747891343368) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370119) (lf 3211591) (lf 17181802604) (lf 110511187370119)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 11543248940) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 15973179502) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3539327) (lf 9003056051943247773766) (lf 9961448981879698046982)) (node (lf 1409168) (lf 8265060162915189489688) (lf 1409168) (lf 1409168)) (node (lf 112713566560397) (lf 112162266251316) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1107994370387132486) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 109955994943523) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505339063) (lf 138548935098396) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272597) (lf 138551887888456) (lf 6510272597) (lf 6510272597)) (node (lf 958521) (lf 1153035862943596552) (lf 958521) (lf 958521)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 127554355527716) (lf 4630683653)) (node (lf 999903581552459926) (lf 117653516222531) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 1008901980485435432) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 10403037198) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3539291) (lf 1153022670682914852) (lf 13624254603)) (node (lf 15771984011) (lf 783709901133512728) (lf 15771984011) (lf 15771984011)) (node (lf 4899528713) (lf 94565516869676) (lf 4899528713) (lf 4899528713)) (node (lf 7584161833) (lf 140748495478820) (lf 7584161833) (lf 7584161833))) (node (node (lf 44531361898509) (lf 734173610880778264) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286629) (lf 7526983236581629083676) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395977) (lf 1008905280094470196) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 140754334613612) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 11677491246) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 86868935114782) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792315561036808216) (lf 1135019264605585484) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9445872513900345131196) (lf 114358605185036) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 127555697705016) (lf 4764803079)) (node (lf 55528894341157) (lf 85771570872336) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 13422362664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3342697) (lf 9003056034351061729318) (lf 42334217805837)) (node (lf 12684992677) (lf 9297933715856727310360) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 11677466670) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 882806692436803640) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 89620667170844) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 963870381587464246) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852433461) (lf 101164197019656) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551489900678) (lf 963870386754863158) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 810734798640676894) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 123152819290196) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 130855172161606) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 8264925050528321617936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 1008923970718318632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1130537656955863062) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3449251) (lf 1153056756886061112) (lf 112711552835717)) (node (lf 11745452175) (lf 819738699360550936) (lf 11745452175) (lf 11745452175)) (node (lf 1053954476615417994) (lf 9298122879135705120814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1130517868833275972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 819744752982736926) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 85767544635420) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986667591) (lf 917568) (lf 7986667591) (lf 7986667591)) (node (lf 974903) (lf 8707610875103090622472) (lf 974903) (lf 974903))) (node (node (lf 828746454143238280) (lf 109956800512067) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 86868935311390) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 828747552714588168) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 127553281785876) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 17181098006) (lf 1335443)) (node (lf 990878240020267148) (lf 14362894422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 963857189192777758) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 828747552983023628) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187435657) (lf 3342663) (lf 135256305746036) (lf 110511187435657)) (node (lf 10920940896786378440740) (lf 6420169582758764707864) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1035937878814244998) (lf 1135001672419377196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 16510050422) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 918841536031588368) (lf 1153051260938453072) (lf 96216999387271)) (node (lf 7717953587) (lf 10201464856) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 918833287546896436) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130537660848177232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140563) (lf 783720904101576748) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617327796375) (lf 1134992876326518812) (lf 100617327796375) (lf 100617327796375)) (node (lf 794711) (lf 8265105225299742343240) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 1153049057083326472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 135250937036836) (lf 11074084997)) (node (lf 303139) (lf 138549404860500) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 98963563118632) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130511268139532302) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 8781532974780047196196) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 900803493189976088) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 1008900882047959084) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1130511269750145062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1225023080250851336) (lf 13087473688) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 100061195796534) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 98966985769012) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 7527046288075924013086) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 9298167931624653324364) (lf 778315) (lf 778315)) (node (lf 7986864223) (lf 134149814779916) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 135252279214136) (lf 2617434119)) (node (lf 99517413499013) (lf 711647910256951312) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 109958679560232) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1044920335634071572) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3162479) (lf 1153029269094957112) (lf 95117487743115)) (node (lf 15906349229) (lf 7527055291976643887128) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 109962840309806) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 1130517868027969592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8264925057125391384604) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 9298122883533751631926) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 129751499767816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910037) (lf 1135007172595253302) (lf 1677910037) (lf 1677910037)) (node (lf 12416630964) (lf 7896017198347805163550) (lf 12416630964) (lf 12416630964)) (node (lf 2056395) (lf 1135030259722092640) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541129293831) (lf 3440961) (lf 127557308317776) (lf 22541129293831)) (node (lf 819750800901554310) (lf 9664200720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 95669054717996) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 12349300792) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 1153030369411907652) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 9297978751853001097240) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 100067638165556) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130534361507938372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83417800140907063963435012) (lf 10603749406) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 109961632350236) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 7516880960) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 1153022668803866632) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101165338624136) (lf 112155823800355) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 900806792530427934) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130512367248523272) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 17181081620) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p29512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c2908c3250821483e1b783e4a41b012c0c9520b908a1fc2904c08b107720ec903c8fb0fe5481642288d0a40747dc453520188c2124404591ff912a23e43f851fd8caa1e7c3a285e2a3f708fc018865f04b947e634b86c091eb10e422a47e78fce23d23d3c41b0f4d11ee22f847aa3ef23e444a51f58b9e178429551f3847e09628f8c6970d7d45d63cf9174a3df1ebc3e451ed9d3e1e3474651e388be197425e847aa3bf1ff441e51dd85aa10428bac7410bc53f7e0af8192820b08dc22787208203040400481049fbb11348ba41a3840a11040d1822c9fb710e48f147bb884a1bb43d545bb8c3e1164287c8c11186220a11bc20b046d142e28585bb0a1d066e30087ba832b0654005819a8157091c01f867d06ba09a2054c0ab000e02a27eac06701511f6602584848faf1fcc36bc0050fb21f5a251c6d709ed0a1e30f87c5025f451445d40818ce2120a03ec05300aa015c028804f00fa3f6c808904505fa09248f5907301021a9c83d878f20a60e6413f4081a3d641cc12491e7050e414c1d3878f20f501fe32f825880fb04cc029805500a2013c234807d1cd23f5480582fd0d5204bc25191bd0c32113411b407d82760154028804f00fa3f7482382fd0d5247ac8f3907f0f32415203ec07f00fa0204099805500a2013c8ee86a923ce477c8f791eb23da3f7a8efc6a923ce0bf48ef91ed8f323f628f3c24923d9477e12486a905fa3f7c26a91df23cd47be8de86a908d204bc0e584a2a3db0e6414251dfa3be0a128f5c2490d3a0a0a8f4c66f0d81479e23484d50d3612828f2c3250755478e20d8458a3c30aec18951df83822afa8eec04f23aa412423491df09461a948ee51df809e4754824858923bb1e3482651db89a2474a40bc8fb102d237e47c88dea3b319fc0268486912322e444851d791f620ea8eac4d523a71a6c8e8484382c210423f1c7e3108502fe10780be85eb0bec17a8410915f238c457449d88d212728e8c469093d473623491cc8fdb20dc30f87ed1189473e00c81d8a39b1aa424f51cb8d4e0a128e4c15f039d471e2a68626a27717fc89d51c58d4a470e23484a2a38346b430f51bf88d21aa425151bd84921aa414351bb8bf6153429547fd91e61ff28dcc88f1033238c40c48db91e6236a8dbc79d0f7546d647d888aa3671aa414251b191b623cc44651afa31a22f242ec90110b946b68a788bca2d708248b551ab912222e442048ad911623ec456513d8c0644f28b6c86b11ee209a8b5c6052355458e44588fb11a53356105820f025107362a8854d0c4245ac0e68d950bf61f2466a9163041645b28b1d163150d45b66b189f50f3a08dc11c806d0256006427985e30626465c8b687410396159a8d5c4330445335621e844719a946a63aa84210f51469e36887028e63242c39851a58d321afa8d1c6390f011b263c9879720ad1b1e36386390d91468682e87992119467e322864b0e35467631c863b0e35464e415890691ff1a7c3c047e591fe1b943f288e70e69242e485890d11c9461e34b86c691d345a437289050e621fa63f488e8a2d3108c8c348538f861fbe8a288fc8a43243c289d14f0427107c8c941cd8f9245ac2a8854d0c4217ec1098d63039a08245bf41cd8f3a14d48c48b7f227a10cc111822110a62094060851301ca14842f187bd0e82058c2b38023150e0734083806d00ca04f440687e911020f9c1da83d703fa2c3a0e6c239087a32845fe841722d2184c22c827b039a21ec3f7890b0f861f143b7870d23370ecc8ccc4070611214e07a8222904b092c1268410842715341098d628f7f467422b42138bf618842a6855122d61f248cc87b10f5e14d48cd8317055a365420c8a8718ae10f41ea86b708b221f443f88810fca1f9c3f4882510a623d440688e90f361ccc3ba87770f7e36446a2821301820b9412782a3010a04d4587914d22ea2ff2109c203042605040b5807b03d22c3c0e081f8a33b44fc3e2519b8e92466618b91978f3a10c437f87bca32b019405280090251464e2fc87550f5146463f4880d0279463e43e918d92022092407d17d08a91fae3f5880ea317049411c416782ce08da434c90110d14626235846d0bc503de07b825f05c9461e2fc86e50f5546161929183855a10a42085181840617e410b517f87961d5422a87a722fb453c43e517b8856062c11051798446087c2158196a2ef17e43d45175841606e411b51738cde1afa8b8c67b091145be41c884591f221128b5c5510a9a2a1c21a8d6322d611342278d9522db337c6a287130eee0f048b287c0a2d710d46ca916308962ff48b4cd450c26459e3bb83c10f86459689f83e6a2c704b43908bfd19be1c8e08687131fc51c8639086430e4504b60968011025d458648b915f88aa22163f68884918f1c4c3bb87c08fab1f544638636a2bb113c189515b837a07f28acc2f3122621964758864a2af1c4c8aac6130f8921864868860a2a7057c0115151841608e28a7c90111fd4536102843b08b208bc8a5c87b105f24344175149922a20d64618834a28f20248a2c90d1215450e31b88d111f2231a8a0c459227f242c486887aa27b082407c913b885e088a89cc439226f10641018459019a220c10c882b8fd620aa22ec13d08b72094480880a8443082411043e788ba0f9c22d5135840617b420c8216a2670814306843b045944c61df843708b5) (ReplayFast.packedGroup 6 0x17495a53318bfe48b2943c063250d1a4625b869086e311a41b8524d848e493212cc66504b1487e031921e894711ac251419b8f3a066a3ecc4670fb102062338080a277082489d4169841a05a23a3c79f0e8d0ae612582b885070924141428184920a0227bc46b09ed0876104821c843f082410f422584120892135c24704d509a6123826884cb091c1324267848e099a13fc24904fd121623384848917119c24546d98f421b623dcc79d0f711ede3ce87b6894311a4250456788da159a131c24704c508d610582348477082c11d4233841608ca3dec79d0f7945de2139176890f119c243448388ce120a1d3c073074d4bbe35292eea3cf01cc8f352b384964aca95dc06f257546f603b91bca3b3119c8ec51978c02465a997c51f090d4cb6011864705053f560a38fd4a65706c40115329828e0292993c14d01414c9608c8022a6470d4c208527b82be49ea990c4d323a14c7e0a380a0a4c701ac8e1526180be0904979926124c549be260926ea63b00dc937531b80d64c6635091d08a4b19dc29251858896461298bc32d032d4c56034929c909f21e442752c385224b0a989c38d08214c4634f877ea40b481435e44918d0e12428e5c77715f50a1e30582868923118424843a784920e9c8e55275a4ea1af2987c6d7112d0a16124828505060e3417a529d84924a72937c45f0cba49ba986d18f08a54c062309300a61700640cc51bf80ee46fa23ec45f08f909de1208276a587090434492c2a5671b549595309885a1042983c39907c54a1612092b505de4a12982c1350115481e33a9206a36709248d95303805207a404653018af2124a8d9c39923654bfe03891c2a5fb1cfc33d92a0a5f70dcc3c1529d8d4e4a7297cc73f0d4e1dfa46bc7f711ae1af297bc8d70fed4bd6445808ca5e705640ef81aca5d707d497552f1a416021a95bc585256d4bbe23480750b121282976c69b093f11a4035849e900323e440048e191e62382975c03d014d21c6486887107e54ba60ac81df0ad600dc0c052e78c861b02972c2dd02a94b8e214836ea5c30b9c18652dfa5924ad296ed2d901114b3e2bc92cea5b719b404746318c62486a96cc7f710f2227c247c461091d4b3e230828f259d06be08681aea59f1a549678379250d4b5e39f8780a5ab11a434d84d9093d4b4e12491b2a5a307bc053448988ce1222967c89d09254b3617792cba4364b2608a880511314b1e33792a8a58b1a7426f86c4903700dc2b5815908fa06b444488f910354b0e1bc82768a4b119c0238524a5830d7c1f2435786ae0d2c20852bf8d9a1bc295ec15903594aee17e91eaa573191c3248022a4f30b9c095489da4f22272292c527090d145e29285170bc54ade2bf85e2a56b1a3490d52b385ee0b5405c82b8a56307040fe469180ae1a42957c74308214ab61d083a50821477616f91dc919323ec46486368f6b1c0438287b523b94aae33692a98d321b02953c24905094a9634d84d10d8b19c436252a391160222950c35f0ed14a7e059814502550dee04487f710f2227c90f409184820154349837a811f1b443824001811e0004048529d87360a1294dc45f005a11f294cc6970e3d4a5e34a9200a52b49c438052078e7e1ebc3b1488ba40e222a949c21b03314a460168592a51f19bc944528d84821a4c1c38276a5171cfc3bf52898d3a1b02943c2410d2a09da8f3c69d23cd4a1644e927904e91a4623086910aee124a941c2ff23d54a062b88782a4ff0dcc1f142dd85ba0b4c208527da36a225a93dc35f032d49e645c884ca4ef0b8429380fea4eb47dc468524b85ba086c92552738e0649c632587628b27117c333856908f916462c885d10b25473603b91cca4df15ac23e517188ce45c2936c461092606ac40f889a8feb02341d8c8b90fe90ebe1d783ff076149ae01d8143246d49a6120926290932124402c8f31009499e0058007039d4996120828f04ea482c04652638d12017c13b449b88d2126a930c84b103f238c40f437180e2127a1b6c37107ee0db292fc6150c4d46ce03b91b2a4bb06ec30c858e9907497468784251905497620d8415082e323292dc03b0142004407f41d783da07a47f941d383ae004c0e95259878e1db292bd25724b240dc14a9056a4b30a6414d902ea4af3d747ab82971ea54956123804504c51db61ec83d515d91d9e3b38ff303ca3fba3b3c1eb03be4032385c76d0c7a1d9a383c70b0c761c1a929c90510bf23ac42f52518eaa1d5c6c0524f8f9218b2926c67f04d5492e05980fa84730fec1fa8617047149262fe87c8a48f0e5c1c88410a48b112c1d4524382be0742920c639247f18ec38e489580c6118435e849191a223e444a8490a47b151429f8daa91af21e446b4259847e00c4162825891ff1cfc47f523b82be065a91cc0b3025548de05980fe8f0b1e743e547838f0619143c241678416059c2f1462f88ce17ec245462d8c5e171c316487787e6221c43b486f91ee21ba91ac4670cf6122a919c6390e3948c63c0877f074e1632917c39d0b19088e1048222a45b185c313522b841e082407e5229816604a20c8c34b0321489e12582af004548963c48e0ea403015c90052238d2e1c6a1bdc37b04ed488600a8654a43f1a5490d521d85fe1a8c38f521b88c2124290cc3030e3943d63c9879921e9485e0fa83e4a42b1a8438d521388c2018c24948f191c6)) (q (ReplayFast.packedGroup 6 0xa4c981452d8a5a172c2994fcb908a3f1c943801926993f2601b935c9f8f1a54031884524f209d27e2c15f264a490a454d0b1259d229e03093008c6300cc28085491152229c8da91f70c6139ae192836691e71a9c1414851856a19520d7c1af11e64c5481f88510f1239aa479c1af205e23cc3cb8e6ba51e40f2479d02f206e1e3c3ca903f25f240f2475d27d256921663d8870a90a340dc860878d262a40fa2d0d19d23f115d634b88b489fb222427dd1f7243d06be7eb902d0aea23cc25290352066487c44b91b5215a137c0d7814d09f616a48188fad0066499227dc133243e227c4278899100a1a5402d920309f613f428084ff1f9219b48fc8fcb05de49fc13c44fd80b63f1c0578503022a42f4177866d23f242fa27dd0311f8a140427f8fcc835f15d447984a5206a40cc90f8897236a42b426f84d90b4206bc27d903120124a1427e8ff110a240fc34c9035163616bc36086570cda11dc27f903890a31e24960903c89fb1a54230805b048205640ef84fc89f740d42d088f309be1aac252807b09f640c20d7d21f113e213c44d881f0d2a016c8179009250a06ba2d0c0670b424c9c936457591e6027c0ed84a52066487c44b869508c2016c12090ad09be1364355807b258e07cc0fa903109f63fc4804928502b213f601b86d7021223aa27dc3b5246240d49018a6f09fa13ec1518851152215e42ba85731cd62162963d0ad205e1e5c3c8903d258e40fa7e6cfc90f2219b49548fcca06723cc85684d92065478e27f91e2a5f7478c85dd3290a9142b685690bb11e611bc27190370f261e3481f9351207942b6856902d11e6123427184a525f54bf635b8ac2a5f740dc860878d0f2640fc81e92fd243e226c40f848d00ba40dc3c69009250a3fc481f92fb25e548c62cf8a90a15b4d8491890a70f321e34852935f215948c681a8067264e49b423088f3094a487c44b8899100a48c29b0c1f3218340dc3cc902ea17723cc9b084e3217601ac3c691c521814d8647984d320654d7e1ce83e2a407487c9018546a6bb15ac23c535b85c2496a9acd18507c548c602d82411f5a02bc089822703a2490c0ab92311fe14d5e1fc8222835f07941bc8a4f035e09e29aac67709154b0e02f92c28b43028400581d103aa11348a88a911496185c2d08a92a64f00ec99353538d42470a9a8c6a5251549d690d872b24e94d3e2fd8528a69b0dcc0ea52cf80664b3a9a5c66708f91f6e3ed8114a69301043388486a68f174c315523f86f248fa9a2c32702d14d0e33891f0a683339c0d48ccea67f01a4052533d94f20f2c53f533b865205a2319c88d0c6611ea3edc8050fb54ce60198687259e4cde93e8492a66b174c313532f80d223ea994c8ab111920de41b85c491e7467c47948f98c2e08d2479c8f311f24a146c8531f815e1b5a942d0330af24022859d0c30f3242ca8cfc06b093923be03588ee91e723cc035919e91e723cc477919fa33e40d2479d035250a01ac4795285a50a40d28d0c4f3017d466e225919aa173140423d46318c6211ea47cd0b900ce468400581d503a2113447c803b00824cba85cc8f9234200ec98f903491f3019c85c88ef2342010447c9034a1734ca403391a1001607540e8844d206a010401d90b9265f40d48a885c70ba614ac6c690310a023eb2994d0352342010401d90b9263f0264543926d9fae04dc7d650b980ce42e2858d16326213f1685885011f8942e624e926d218612f485c51a180ce468405381f3205d4c76343921aa623197435e454ba406152a91fd21f113b227494351a1a06a4684033849d1fae467c819805d1b2215dc81f8699014a0e9c099902d243e2264402814d1f5a02bc08a82e705de40ec91f91f0a59f14048f15285893a23ca936c4b1094e42ea932c50108f1492e33b8486a46300bc36b51a18f3240da8cfc4af2065462e06e8022a2f3467c988490d8c2e4542480c5ff043d212608a884904e923ee17f86a3050523e625d84af217123de40c800491e7131c25790c289431aa425048ef8d3612823dac6750f69206e0ef881a91db1a9c91848eb80c249b2471c05524c9233e1049178919b1a3494248cb8d1a1c62461c063259d1b2636491a09183119c99748b980de4ca245bc065263d22d633686c083230514925416182c2064203fc23f00fd085e1018216845f0814117425d847e097212dc23f04b508661018218842b080c10a447788be11da23cc45f08f108b6102822c845708141154279848209e2138c24104e1124e230849284eb090413a4273848209ca459c44f231512562308494910f130498e4837910e20da416c88710592046443881082bb230c0ae48a59186230243cc8c311491f8643c87e08fef21e43fb47df91721f7a410c8b91041201e45c88068fff22e43ff48a391d6228a42ac8eb10a92036475880c90d723dc43548b1920222c242bc90110ad204e4808812914324044504859921a2162191c8e306451f7647987dc915723cc45547fb91f61fea3e9c8f90fa51cf6477873c916323b439e4637919e18da43ac8cd0c6d21ce46586368b8b22dc2e24867916a171242cc8b10b89215e45985c487e721d41f9481390e60fca191c86706450aae42c82aa8fbb215c155415d90260572002c7dd00091f6e3ed80048fa71f4c00247df8fbe00123f0c7e1000949ce3d7867524e54cce350849aa56b) (ReplayFast.packedGroup 6 0x37ec01f8eaaa57b014c0ee92bca94b10ec22b527f8d5201dc93f54a386ba0992a50c0d70431527e8b58043218907260e281c90045527630582030bda215aa43c365290d526e233846b0a51450e3af87610ca91bae37586df228552662268619039608daa4bc6450c721da2a4ac4ed09ca1a6c8e154938bda51faa48c44d037208caa47c619037608d2a46c619037608daa45c44d038e08ca8d7c5ed28fe46bc30f5489827a204446242cf8cf64e7424480f504490b2e16783eb059551fe21180cd0431450e8a186bca8bb10cc3dc545b8c0a516a862c60528fd42a620b945c9edb3db486282932151521e33e826aa9071814a41546d885651b2a23c611288d171644285c4a90b17fc8bd5483831651faa40c0ef22d551fe2198220a8fb44fc3e1547b8aa2493aa3cc0ef043d51de3e486289b3b1d543ab8d9ca8eb1a9c14054738bd646a2a38c56502d145562249154a2af11148ab546f883a09441e78346a8db062c10e47318a761cc2a35c67904cd50660b59418a79319d49e48704a8d317d43d5546782c651963a28566a8c70e6403991c890b721c442d82c8a8c301cc13f434387e20d0aa2fc16b0439517615382cc8f5b1bb42fa87aca8b710cc8db47bb8bea1eeaa2cc27b2489515e21e8454a8ab10f4a12c60f2849514e3ba9451887a1f0aa27c9092805513630593fca89710bc076821d030606249f885cb0126008c9138147017d51263089145288f1124a1248538c2211243ba8853280551162a885fb0c4d037e07480dea8870f1c22a54418e261f1206fc0df004550fe192836aa87b154407886ff282950ee2e9852ea87319dc24454378836203c3d454358eb6240aa19c61327f950c622a942fa2fa1eaa43cc5fd0f71141e43c8506a85b17fc89d82210086038c0c1802292071084481483190de20c2a15c5ff044150a64648896a7ff110430987770f864ffc3cd5423885e508aa13c5510c4d50963ba87c2a84717fc9f84903868a21ac48187a8a8431adc39a541fa2d6181417091b6a83b1fa4399541b81da45aaa0cc74906d50e261378388a82f03b410e5415a66a14baa09c7770d6e1e6aa08c5f123511cc639887c4a81f185c7ee53f9889e4fe2a06c4490f864524117540b8d4a126a8bad1750ed150260b98216a80f243c8a791a8a80b17c43a987a88b7f16fc28654038ea645da5d4c6ed175150063f787a8a7ff1f9c488477b8ef61f0a9fec4430eee1f0a9fdc6150c51228e4518508a7f3048448648a3914620a29fbc6a5093d21e643c8906a7eb19f413253f389ee178a9f8c0ed04454fbe33a87650c961c029f6c04904c54fae0ce876f07594fa62a986c6a7cf19cc13253e58bfe088a9f1c07509394f8602a84b70d2a02348ff8492a7bf07bc92153dd8ce600fc13353db91de13640e080a691df136447753d980724e4c8d58592a2a701b48a953d78d2a09d2984c7690ec60c9498453d58cbe00ac3f987f123ae211403f825b1f9a1074153886280fb023403e800090c71a2402a8fcd04ee0c6c21f881310c60bca9e1c53f27854f4e0389318a7a300b40f692f5a5ea164a937c0292606222c937534b8ade4d2a9e7c4fb0fe14f3633791f8a7970cb412d529380864a4c0cc882523154f263258768a78f00a426192f8a78b011413353c389fa11ea9d5c67f27554f0633991f8a77f20ec12d539b80924e6a7ebc66b1fad4a4e0219292a4ff19fc026927ea77b012433e836504d14eee02384848b0f161c8e153b98cfe013424553b790fa115a9dac02d01194ece0b18566a763192c31d8768a7170bf49c55305804e014498253af82be0d6c0cb53ad86ba09a29d5c04d09114ea601386850276235e39588d701154e9e28885e2a74b0bf494f53a385de3f329d0c1ed000149d63429274918319c426d88c0a73f0134960539d809645c2460c0471181219e4518866a73719cc9ccc35b04d14e4e19d9392a72f01d48e953958cd611ea9bdc69b26f54dfe3478027026a4dfa9c9c66904b542e633590b8a723136c36144f189e21b629c7c69b0d854e3619283aca717052c1885389894a1b1a9c3c68f04e94e161d7837918854e0e03b8284a7031a3c02a813926ff0bbc045920b04e94df60a88316a6f713541b8537980e64b029bbd375050a18e4134826706920b4417a8411072609fa9bac2d706aa098a9b9c6a905054dc61688410a6df0c0418a536d804e04d49b553698d1a015c013813b26d2486a9b5c051256a4da68ff8088a6cf1f4c3fc80daa2c711ec8b186bc828701940a180b31f8d4d9601b833904b54d8e02f837904ed4d8633e8268a6bf0c9422583aca6bb171c2c753518c7247429a6c1b502d14ca603381f3014d4c9601f806925814c3e3398266a603174431352f98ad611f2963c66b23e646ac23e52c18d3a19cc93fd2a7050609a48c28266a4f319fc134526d80821374052526b8cfe099a932c2d904cd48c603381f30141480e230930f114d430601f8262a17f00dc22f815911ee4ba285ec7e1113e1252858d1d70776096a856c069014140f603584d9014940e603592d4a06b010426f80a4a0670ed40fd5031831610ac3018220a01300e432f86bd11a646d48eb847b23e613e415d926a9fe30c1494f4fd780724c5c12d4fcd8d120a4c13a43318fe61fc48eb884504b647cc13a8277083a0cc4153843f102621b41c5453380aa))) (q (q (ReplayFast.packedGroup 6 0x1e2479c4201809a3af20d7c201035e19b436086450ec61ebc70b4201835e19b495492251c25009674881af07f639b433c82db294600941008e050f26383a100ce8d052639f2012ce911cda19e416d8265065a0feca518ebd009a01240038045049e06bc2eb85dd0812535494e858f004a11e41008e471c66392c71e84cd04524a4223cce710f1a39e2100c2010af63cac7828e670cba4f1c114d1b925d108061008209041611e412182451356259c4c384230452216a23cc5e11cce11e471745e18bc21e3472f45e188f21e34713447980a202bc85f8ef90f263c02012c5d70bba163c01294a71bd237846f68de51c26117c974856b02b202bc02c857b102a28cc3e94409841a175c2ee820b00e60e9c1cc91b30b1607621fdc1af07f610247278e68881337dc6f88e0487f706bc4fc824f0cf23af416d8049008a0094026826508f24e2c6f785e100a210247708e271df2397c26181ed026a02243fb88931f9213e41fd870688130144266829b1cb2387c76b81e9110e04d495143fb87f610241b587af1e5e0a6c776447993f2001c47d802529aa11e24fcce531c0a37cc1488df688f337ec23c8edd05363c6a23cc4790bc3391c14d8e3a88f338642f085cf0a5608240288e0b1dc2389c77c8e5f015e140422f84bf03ce27e45c1808908f21fca705ce190bc2173c29582090536387c0aa8e249bf738640128e01294e378470585011c0a1cac6fd92fa9cff3b2c1458eb09ceb3adc1458ed4964b19b49738b249cdf04c40aa4e6d835e39b46f74e558f9e1ee2729ce531ca939b673d82991d1939a677082991d51393e14d8e4e9cab3b841498eb89ca70a6c1478ec49be30a5c14d8df09c9f381414a8eae9c8307040fd4e358d3a532a37cc1ef0141074633c82e304cd06be0e881af164e39f20d7c1af1cfe0a2437c41d1835e39fc74682970df106be0e881af253a47b4593c69d116906be0e881af164e19b4363809d25721b020e8c1af03e6025c032806900d60744593cead0df322dc73d41d18bae17742c6840b080610243368575234a0c241d981d11cfa1be47208f171e220bbc1c3857b19a11be674b820b0df2393c2bc83871aa11be61779341179d07462eb840b08060c242ee858d1c6a39b47378e751cf215dc1778ce6835f22dc0d7820d041639a403381d1039e0e741cc8e7b0df23ab245bc03f1d791be636385d70bba13642c541af835e0094020803f007600f445b863b0c86394c15d86f90dee386c73d8e810cd62c9c74485011caa09744208891272a4b3c25286c31d193956728832d067e4fbc74d4e53835e00ec01e803f00822c9c2f085cf0a561c1c1fd84091c3639ec7408e511d12140475287af06de537474d4b2782a63b040544b258cda1c12526c66d271d22de0d78e551ca602a401d803d007e010445b8e511d023aac26b856b03be3a245268b270a8a2c9245bc5e107f610248dd88b69ca7395472983149d83135c755c5d70bba06742c68e851d0253b47284e53835e00f401f8041033a100c20483e304fa0ecc35286991ca539560d78007007600f401f80410bc2173c0a9809b0a56395436383e31d561a9494e8e529d570674201840907661aa474694c71d123a1470d8e8100c215e499c4e55835e00f401f83fb081222de45b8675241d394e7298e54916f0fec2048701241e0034007914307c906be0ce85e10b9e3aac75e88b71e16029c99380a125724b340d7852b28d61c1418586c125720a0c760546b841a083ca6241af8bae177426f94c309a6163412481aea59b0834107864d0c9e008a785cf0b0152129445b8eab00d23af420584031d8215d4184831105c23a240358069259a386c09b8e369e1701a475e80950d8e3b067568e7a835f06bc756ce7d051a3a32755c153296a02a405084e109ae01a4a5d8e551d7a394e2ee85d7033a16347298eab29da3c2c1468eac9d573aac1468ef89ca7397c1468e529d7b0b6ca354e558bba175c0ce858d1d823af472a94ed8af215ac0ef8b22a9d7222c98153ad8cfa4eb2a74c88905ce211413a54e78ce61b0a8b7d16f23e5486e256921aa9cb0c2418854e3829e00ec05252098cd600e490491f2a9c30c1409640018536078400054d585fa5352a6fc28b0115537619f856f1a312126177868f1091536e309822ea9b3001c09854d78cb20a4c35e54d5841e082c0378130a9a717e421387aaa9a3452c22b52cd9c6e386c7428e971cfa02bc346805d25994dce03b9372a753132c32f82992751533e42f88809c8b17e4a184e2594ae29c406b8a8c9c3338647128135026e3802712cde10272389270ccde51c3204ec72254cd8c2650cc8a481a291ef23dc0c054cb8cda1b0a461c4b7118553260f1857927c1531ea6484c1298d532677884b51df1531e2548f0aa98b18fc3208022a96b19dc02084dd29694a663689298a987083410784670082008a23cd1b50dae05c423c54c18d1a48028efd1df01b5521e2a78cd49deb0124a434dfb9bf613142658ef49bf7380425e8dfaa97f19dca5f52cb80ba4b2aa5fc51d011d124e02b8492a97b0d940cc54bb841a08240c954b98cee52d2a5bc39b0f0152d628e8486a963015c14a94b0a9670a3ca58c1ed01194ae6106820f257152be1778ce0a95b1ddc13b54ab84b221041d8807ca95311ec445808a9d671e2475954a7a94e01340208df0a94f) (ReplayFast.packedGroup 6 0x5036067845ca7d7106417152b98be60862061c0c3076a106c21e8457237321f48a78e1f1b853fa62e4858c9c973a9c412437d80ca01b40fc40c386fa030c20d843d08b221f48a78caf0f7640c46d549dd837e12642c849dba29208b2403ce4f27d608b21bec0c306f91b3e2e485d90a610df621e841b08b221f48c691b8849f0f541f34117849a4d92061c0c3087a106c22c84290316464443e914f083636ac8dd8dce81871e8c3e68ea528fe528421e841b08b221f48c6887b228a20bc3d187cd08520aeca3f82e7022e418412783bd1ac22dc45f589db13ba17e4a208e19042e184ca6d9155005e030c116810b0e1e0aac0ac87de849f31141be8bb4822f106c21e845910fa10a4725841b18d610f422c887b228a21f48a792b9281a220442a918d055a10a415d82e7049a0c9c5c985f9288238643d586cf0182030c36d82e50556093c4038a25044e0b9c092938f1fd204d408b805b053952867539184a90f1eac8c98e18a877171ca1d547f82660c5295cc7490f5245dc2dc93fd16e1392e7258b928b83184c95c42f18b820bc209fc7eb027d4cae0db932aa5db106c9768458a8d701940525469a71e41829a5c6e5054e0b228c8c0f9269520ce8c88832a37332bc8dc8b92a8c7452c116545d83fe07ec03380a4a88321f443d82031c9650f618c8870a85b1114117541fa29e1eaaa0cd0311add5026106832723054e0e2fc84272812085a092c1252705503612f818d06d948960868445244950268c991769053217c4144d4d96e20b8c6a6540596be09bc5a65295a2a202cc94a53f180e60a0a8d8d1b10de14fbe0c3818f00454f7e1eb83c115f94f5e8c78458a787452c22c53a5a72a11629d1c3d517694e568a5822ea7230f541eb8ac697a710e421d8bd2a71f354c1de8c6aa71742748488727212d4e0e0918022a6ff0614011537186d20dac0248266a6d31b946545365864e008a9a5c60304494d260d7836e8fd71fac441534185660c2299cc04709d92146412885108214bee21d843717d54be6022930ea58f10e496352ed90fa453c70f52e780e213a296fc2230442010c91b52cda31e0f9a963c43719a54ae6086822e97372e6c1718db2880f101c1b752ab91b620f2951c411104a0ac432a529d98c60b8c5a65295846e4544036812aa52310a41a49370a4ef011c2455275803207523a2c7450ca949be0608140a4c713b493184e2a4d701a413f526587e20bc2926c3d720c142fe37690bea44b18441175221887608ba90dd18d05c5483e4428458a0a311342084fb19f621414828520587ae115a8fac44f061147b60229264a383184411651bb8dc651a28dcc5f928fd45fe1e983e6880f101c17250f585ca0ab418a50bf81a20b3285cc42b0441150e2a193c28923129c2484631894e18c2709c4ab1c25383e01a8e0e9bd313846f449f9896227e2424c05b10913f5e34494d69f9b0154a594f3d896e52c279cc03129553cae260926e9e2f17f4a1e4f118d524e0a785c05d25bd3c162589274915312f44544f0180b64dfa167c67b059d3be622394409ddb015c90d4ee58c265032770c431283d3b7620f940880fb009c03e4533899a14ca76bc4b326d13b5633893909da301549d14ecd806242e2765c039258d3b1601b92f8840f011c93b415d840e0572191c24506450aae12182aa8fbb090c3ee4e678846399a727c6131c9d1dee221877a9c33109c70c4ec180de4e926fdc06b1bf53ae601c93949d6f018c9eb4eb58cfa528a759c4c325213ac601b934a8b0f1a842c34eaf83e2518a755c06727bd1eb621287ac9d5310bc9f8419180860642744c41b22fd39fe3c690f49167082c459426b8cf209aa6f9c67b1be539e6026926a9ceb1814a2e4e7189be4d22250c077094139b6026924c9cd3112441791450c26393c116876f033a163a1a1c5e90a76187a163c343058d399e2fb94a09cbf17dc22b918f29413966111949f01fd394e4428fda9c9f11243e14e4b884e17e48c6914f042e50648bb477b8c1e1dea723c60f087a1dd4a3e8e2e9c7b105c22946eb8dce1baa167c4830c060b3a71dc5f328fd0df6309882f228a08b41be87c285c717dc1714e37885e50b2719c0ed28d938be1eb83e68b8345143e287c10b820e0443848f7815e00bc47b4e278c220694116412f825e1f0a712c1b9089a0ea270fc41b280938662fc82188a47180c111419b8dfe066a171c0cf043109ae02282e304d5145628a85230bc5384e016865d0d0e384c04687f30fe246d48fb847d0b32124a709c687005a19742d785a5266e11f2707c56d067e0602705c0551f9937ee26b94e29bef475c7eb4df38096122a6f8c4df25d937b601c866b08f937a634e86c29bcb019c0af81ef03a9378633a92949467386c09a8e3693f3018c93a49aba40a09d24c3ce8109523a122f0c66b00721782466c0631199216e01c866b23e51fd600b92208bc311ec8d591f288f3136ca5c44098812079c3fa8840881319ac9b244038cba11ea0e8c4cf03a108a68e087aa83a314748ec41af808a0742012ce91004a06bc5938229080647bc73a4403a55606bc593822908060a2c76687891da1100e7598eb487f739ec1458e7c84534aac114870d164e19b416d8ebd000e0804022840b080622d4321870523ea1b1c2a7948729c908a62ba8b27035e19b47658e7f1e7a0a3c16d8ee52946)) (q (ReplayFast.packedGroup 6 0x4da2a84d509197d066e218819a95e72c2c1eb8af2aa5b1564a969086aaf710c42084513883e144a7fdc17d1ff555e633d8768aaef19e4380516d883e45b4aa155758b72085a093c01b002a049aab9c019002604aaab8c3b9071554462139510aa9f55c4aa78d0caae30f2c1dd8d428f7f10f43df40a389ae028aab7c6490c9e1c6aab6c01901f955ae3ad85f102ee240aab4c60f1b91389620a8e24aacf106422c54a38832528aaa5c4192a95559643e914f04263742ab1d18d2a855586aa1919328213b761e4930d1db90cf619e887ca8d30cf4a34516d82fa45b2aafcce90e26373a8c0c5f92301551eaa3887a9c4b10f4712555d90f64514a125557905e4514a6d9155020e555aaadc4b70d2a238aaacc4a50ab52c2e1e583d11615555e3868308aaab1b6c3a487bc958f524456348b18ee222c44878e4eaaa705f43ab8344aaa31a6c32a554f87823412aa6c1070477113411d554b887a144e289887d1c4b0f2c22b433d884e0cf23f0c16f02f21f826bed491037235f471255498ce609a2aa3c82f29b55516109953f8fde50928c0d53f04250cf68c6914f23020cf48bb5543883e17cc0be8216a86b17e40be9434aa2354448c991baa4f317e4a0394329063013493c41a9835218441c5883104595506032812aa2db45b41a2553f920e20ac76e553d8016004c050553b808a4d82a9cc01b001a03f2a8cd51920ad54de2e9852aaa171ddca8555359f6e21eaa99c41705915396a9594e501fd54c620b82ccaa5f001c0c951b9885a46e43de552da47a373aa95c011000e03faa94c613089208b2a93c03b267d536e22494daaa4b10aca925371a6e200fc1b3552583164f14a3640c381865102a91c66f0ec6548632286c0aa3f191c34f9341004554263768dbca9f70acc07291a0a9eb10dc22954ab818205ac112537186ce4dc41334f55a99a324a0e3c6790e05070e0e381c300450e0e22186131c9e0e0c1164f539eba3d541468f52a8ff001c09550a9a1524ffaa0cc5650bc54ffe20b8458a78b4dc49e28366900f184c224882f228a201a9b8c3670cfa0daa828c32520a1494e09983128f5b1eb4a0c51b986d219e49b85159807a064a85fc915106a389a7dbd1451c9d0bc6223886105e13ebe8c6887d1f5b10f422c4f759c8e37227b9c459231e54027b3d17d22ed3d16389844722b23be2756c4ff1d7139f6223871305e539ee0ba944e8f5b10943d69253217d08ee30c81cb0475394635287808faf1f5c0464d7da9f60eb258bcf731ece0a5c7ba48f3875223cc1d64635a9ea3d5c821829320ad15763e78ee084c31c9c82d40c3a3721e7409982610de618d436d86ff05b60b8418a94ab230a0f8c09980c318a22de46c38d6f0d6e14fc0678fad1f6e3ee42ae84e1164e3d141458fae8de710a4862835f2a2918d613083b523721e743d1842905760cb4a3f82e7055a4ffc1f18373230a173c74887bd06be1d841ae8e5105ca39ec332803504ba20e441e884511b635f41f3887d231a2c5c27c86f30c6a1b3474b82ff23f239f47568272962f04cc9158b1700762d34a848aa69afb2c2c6be8b78a7ff51fc13091b90852030c1ed8d4327fe1f3c3db53ff98a2361c35b83b50f3a10a41af835d069a4ffc8c185cf2a371f3c8db53ff889e4ffc5fa445b88b60502a80c5f32a354ae620c92b89737391c59f949917412c5e20c8b170be62e6aa6ad501007653526bec1751af9545e2b6879aa7ff0ffc1b7874927fd0986130939129412c5e20c8b9b042e0b8c0ba8b16aa2b18148b582e10f790986a3f91b9018631441308d4307865282130cd8718a21e742148325089646142e780250db61ef43b086b71d1a0984a8a86c0a7bf4f7ca8b8c50aa3b17cc20c951b82ea085aa8cc28d208551660de9458a7234e4462883d91615231e21f88c6aa2f0f0c1ec8afc946728cc6f7426184c24a22a8ac699075508560678214aa27174c07180beaa23109c171550f8eea3b92a86c4272301276e224861313b645528dcd1b91ae9542e3ba8d5a87530c941d45487884e17e4a435509810a37baa83c23700da4542a82c429031e03cc10e55038142540401e821caa0300ec050426188520982a7fc76306d153f603381ce9ef71ddc7724f719ee23dea130c2610cde0da2a7dc6a700de0a0aa27c427230220b4a275267a4ce019c05054f98c2211243bd81a913b553dea7b8295051e40b2a7bcf5505123d4aa7ad4f505220a3c7ae54f5a0920a6c7aa54f3888e5092a78c297205953be3bb90a2a99f1114a6754ed8dc635baa72c00b03a9537603488f2a9af01a495354d5802203f28dcd1b91ba1533e38985c122924552907d20f121153163078ef8a373106c21e91b908b152ee30981a2a97317d428187aa9ee33dc41468f9ea96b10dc1df8456a9675264595546990fa3f6a6a6c41b0f51030e6a6818b218a030a6a6cd4d288304cc18b54138ede393a94ec419082e2d5a6a6c0c3085a51a41da83db0f9e066c1f3944110fa220443f918d0fd21f9c6a694130e921edc36d923d28422d3420c929ca8d31f3c75280c30f3a51fc8c294689a9b2dc420c8d4ca82752cc20c9413169952cea09929ca88351045d24e4187b63902061c0c31ba152c636d82cca153533c85454ab804a386c5a680cf18c5529e1ea8b4ca9474f5c17154a18f9e4182a20c4191ac236f421b930d05c5) (ReplayFast.packedGroup 6 0x211435d80032959074612393511bfa19fc93b8df5048258343508e0d0baa11a42e687a10bbe103c8fe8e150d061294026963b1c0e131c70181d12c32382446d86cd10e61cdc70893ad0f1e37e2b0cd60d0d4238348ec84f91cf20aecb1d8e0703a23824b0c92bea6a313049a8563d909e09e29a8d63b094a130c703806b26a258ec2618e07094a01ac01f90a708d2091c93b82691d8e58f425d8f1cac7b090419680a703b6117c20685df0292053c7248e29017e016c01190cf02ae39842b588f6ac77091c3399550ac731e64b1bc7931dd158d627691d0ac6700b48f152778f421e7c234927684d70d9413553af80924eba769c4690f42177c20785d50b9a091c3c68ed323fa19f43c98ece9ca31e7c7285631a8fe3842b17c7931e054a6e32e84c5253558b63c98f14ac231e84b08547f8f3e1e74a3f52818fe247dc9409212a8ff0d74a3f489d913a484aaa8c7a10f3e11a4aa8562b89f258a602282d92c4f051491b56258f42177c20785d50b9a3c1c779846923f952f602694bcac47071c7875621804e04ec045561f8a0a11eab0ec79d0f923cc20e3c7a10f3a071ab0dc7a1242958663d0879d0e4e38240e3c2db038d4ed626293b4ac2f46d47594ef78982131c77b56159e421e3c76f5613896a130477956118d421c92b07c6390efd58363d0879f048e119c33f8654ac1719842b484ff08ed582634386891d853bae3cc878d1dd5196e32e865b1e05581e9d5854d2771429603490a48947128c2f142298a761b8c11456058ce60b6c13256038e521b3416286f0ac030d6c92a49ab8d1226aaaffcf5305320a4c81655fd8e260a1aafdc43b0c1a16eaafcc4250dca08a2a7ac3c129e957de016866308f954ee1ae953aabeb0a2491f52d180ce00f496855f3a3ae4e4a41dc83b272557c6af884b709924442af8cf97095e3e427a5c1ed03d63d2a821d043222212ec87f5043891a12bc82155ef86e6211494354df8056537aaf6c2d91cf14be616c92f8abd7138436152138d2a484a821d10309524442817d02f20860a2c7ab55e980720972af3c2951f4557969eb9134a8fb10f4307947d2b6d04be305812eaa5f004ca974c318dce30c2af1c5ff0449551eaa383e6abc3106c372942f27fd577e34d849aabbb10541e5916089e31bd427855db8c3657663e7819aabaf107c10b55158862545210ac5f70429384e02b8e129e7b00ac79e4c9f8832327aab4c60b2ad1549e0a695268b0f01d42c34331806a0cc2431c29310c54f5614993d49f9701b47e542c7883a0b1a901c06124053f160368fc49037117c40d42298bd608a2666c44319994d3620c934cabab108c10c4c9f8846327aa0fc41b283d574e008800702054cb6124932c967716a459d534da61a08624b7c185269925964b2875312dd57468c987baab9f10ec713542d821a50b2ae6c011000e03ea93bc6a90ca931be2939276874f0e9c2c542b7856e1b622cec59d18b2165c62d459d8b4e16746374407880e1212ae5c7ab229e572621e93b6ab8f108c10b55c5885a1ef2097c12f0c3d570e3059450ab83182c21e85baab7f058c0c955bd8c0a1ef264fc427193d41461059050ab7710a416c8365043956e620c8218ab6f106c7d6534d8aca4d32adac1c1075149c68ec84830fb219ec1b64e598c0a45ac0598e588e1319d49388708ab67452c9ff55b1a27e5142203c04d080d2dbe3bb8b6e982f167c2d48c169cbf108c72f55af885a450c3de55ad8c0214a2599c0cf166556ae0758022a69b0c9c9a655a988761162a8cd519205d569e4458fcca54710a495155a58bd617b42f38b9ea6ff010c9bf55a38cee120a93bc67724ed433e01e937f014d42d601e836e96b7106420b841b16b52c8e2d98b22909302bc1468848a14f01ac852c03f01492cde06880cd166d3df621d93949647167c2d48b229ed307e41ad81fc962f3df48528f69051a0a6458b50a59efa0a6c1488b169ed33da414990a49efb429c7be8289052a2c5a7bed0cf05163df2853d0b5214e0a3c7b544078852011c0258406ab43167cacfc5a91af55676193818502d1566e0dd858ca6cb20949b28410ab3345f41f355978c8a18e43b154ff848e0934a7f4ab18b6616a4558520f8836483c6a6452381de148aa7fc6530c8253faacace1f0836203a583c5b3160d564ea68822eab2317ac2f485e71b6d563e2d48c06ab1b17240b44b078b522c1a09fc13f07cd49d60089274a9db004c0038198a31f399c8c793fea2c310f48b09424a2db1d5c8b647ef9df21fbc8dd520b9c16482c299547f8cfa1d92204c02d081149966c394ed1b112c2e079818904392bce5858af31a1937be004947e8e8b00fc05043fb87f637ba220d1890e8a178a0d4c44103510e2613783c324ca0e22ac5c203040a2cfaac3c6030312561aac2d1610ef555968be88f4a4df49bc8b55191885e4642a96c0c31a4e5104a9681332b0954b6a209565033604cca9655659aea10f420a84592aca2e4a2e0c4470b810d1620a8344ab131b94744558781ea087aac2d13d2a59334e66483b719a5560e20a8458ab03106c3d551fd8d4a47f2abfc70b214155f6153841d102542fe22490bf28495426862949f032d0b2642e881306660b229a5c6e5084a453c9a585bd0f554d2e153842510ba204c197934aa6d31c84aaf909c9b7f4da46df8cc10dce377a9b4d5090dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca436680031df6198c27f809104ce47b415d865b1c51024633e8f29003a3bec27f866308be1b3429a8529000615a4b0589ff111202443ea868f0d161e5c7638f2d262a3b8a048c5690f3a1d2c6db401d89ce1a44048801d0d3e3c347158e068d3f19ccb1d8dff09c247c40a98ec91e25007604881c709ce000c34f8ef31e1a117c3318673003a4e6ca3f8e5d1e2a3ac444486c10d061a5c34c869d1e263c6476186cd0e6e09043ea401d89ce3b6c00e86990f223c6200ec4e71db619cc0e387a10f3e091c32a801d0ce6139c77988d923da26642828e22803b091c3cf87a10ce61954007930f004200743fa84e71de60a3c76188d9257647b49968e431c460c2c2828135123d1a7e04886f087371e743e4409189ce02441cd8ef32c363bfa1cdc0910d220e6c34f46f980ce1be234fc7a11e661a7c90a8e0c8d3f135c98d8e9887370244273839b1e2600b427380030f42398c76196091bd63b6c3c78f190d3e1c7417381ed11c537ae273947f2c590e6e048839b28fe586c3c98f3a8e9b0a4c02a89aa87370244b0d87991dcd0246348839b1e663c2434281c70e4e1d346f591b51c3a071c32c84e70006091c71c829b0d7a234446a8845076238b4781867d24ee58940488ebe9c5b19640018c59000600b420184f9053607b44438fcd276a014472b8e2d2c52393272bc2470cfa4ef47454e399db23ba444393bd1cb5387634881c71e660e6c784874d1bd646d43ca8eb31db137ae34287270cb2000c12388d30d7a3f5c14d8ebb24ee19f4b1b474d8f3237e21cdcf331e12071c393865900063cd446988d1236a2114a3f839b0e9a37f47088c591d62378c71c8dea8e9b51fc8da81c70cb2000c3a68ed11d7e3b3c62c8eb11c3a395c71cc2d92c011d360e3870d236a3c1c34286cd0cb2000c71c82410526015413b83730e9938e675f8e3918b201c494f8e1c9e0f1964001840d080a0b9c1848e0b1d7e31640168e1d2c56100a728c2e71c151d368da81c70cb2000c3c6947f1ca23c1c7a0845f2bee1d344644f35a8fe071c001878d0f2638447a08fd7243a3b3a799c4e71d0d3c262738e2b1e121e6476d4f0989ce02acb164ec9807e1c34001840d080a4294a358ec31c860c241778cde873717542ed86a925a601dc8d9839b0b1e470a745d2771cad071e27381c72c4539869118f12838f58ec70181c71e45380e0e387931c063cd2715c4d702a6429a358c6b12c491a462738f092c763c7434884e71e1258ec78e84690f42177c20785d50b9a091c33e91fd28fe5852348c7931e3d196e8d88c5889cf139c32d8e8a89cf1e84273922309ce3a0c34884ff0a02196c29488ed1c5646748f6469189ce3a0c32d85290d2223b47918e631d8e198c001919d243e47b444b8e29236a3162348c65b0a5236b432d852911da1e7439687c91e6d18c602e81370c61139e74c865b1d0614a43488f3311da3c8c3958dad0cb614a4741848d0d22000c79988ed1e461cac6ca84e70b9a1404715804505b239840a6826322f60402348c7a10f3e091c3398ec90caa27f427f85010f421e7438086909d9319cc00187a10f3e1e7434e87011e663b2490f8897236a47b471580330a0211ec33387631e693cce27f87291b59152628181370a911c963928efe9cef017498e4e738eea31a2730c2d9029a496a6cec3fd0b9a0d6c0fa8f33032a05341114c598066587a476c7a10f3a55da348d1ed1c55196e70193992c5e4e6432d8691091a000c70988ed1b3a3164274803f295a1e4c343879d1cca221c44491f71e861f1c4538553246239da6cec5690ad63844a568e6491db58e49cc465b8d2223b477d848d0cb613a4001879d1c063ca46ce87970ad21e246898ee31e5a0d6c79f48ed8cb612343cf85d50bb61e4c3c68e031c223d0414988ed1d9d196e70186910cb63bec7948e610f2e3b8a730c5690cce123400185d50f3a176ca568e611d8a223c40c94290b1a39cc2bc92e90eaa3752a14c03f2851196e01f80030d0e196c3c98f03296e229c73b94292c7152de0018897236a3b1473294ad0f323ba2a56c1531e6550a60a992309bcb0dcc2b88de4a7331a44747521d8f3e1a9ca5b4f3f9df63984758888923ee3cfc353921f1d8d3cfe3cf877f0f0215c41cd92131d8d3cce01f835b03ea54f40cb4e038cfa380a731c7a12439385602493988d2319cc0e386c10d32380c3488f350f124252348c6731c0638540e391f90d821a647318683251211843668f331e063afc783866104821a4439b94289e6719cc36086831e7e3cca048c28f01213cfe759888923ee3bb2799c79d0f923d0a731c0031dfe3ccc79f802d0cc61a4444b91b50b263b1479d93bd1cc54d463898d949c2b385477bc4e10d8d38563398ef71c221b0434c87891c293bde3398e038f3e1e743b148d98bbe17340e392f90a6114a62ef85cd0a5606bc294452f82a602a2001c0030a5e23649c48f0c8a5f12d429748d9800612949d596128a5f4e247474003894a177c2e6935111b2000c8538e03116e054c0a6852f23b23bda701d0a72c763bec8ec81530403177c2e682012bda14ba46cc4cd0de358ecb0e46b18f1e1e1c76c947f1e05074636687270de1000eb1d8e070d6258ec7038003098e380a001c1d126a237f4b0685d508d2091c2e687a10bbe103c33f91fd1c2a49dc6fa84a50d0658ec703961911b2) (ReplayFast.packedGroup 6 0x115a4ffc431236d27f610b918d2b9127d61e58755083646a4481890907da457a4c0c47120c925968be94a4844b10cc112495f8c0651e249fc3d520ad24ae2568f5c924b1d4ca1b48ed8f9e54b2290c7750a42393a471c69304f1193630c959a8c8f106ca5a463f9eca0a2c827446ba9ee40ba234c53d0c3d119e1ea91608043175c314401799aa28ca007c9ff002e008451588e308ce11a4271854d0c9a191c38d89fd124a1e74007863f08d6082491588ed1c3518fe4fe864d0c7e4e2c38282e11dc23f0c476c0cf12bd238e2348467002e154c2714021804228c200bc01713e911b630a858c802f238c00b88ed1415005e00b846708d224aca6388e308da12d477d846b13025562236c46d127e054c252801711c6119c2348ef11de62594236492b925624fa471c4bb098212a400b893f094a11a423388e3298e3c34887846b02a6156a00bc93f001e005c25280a51302285a50fc6170bfe18a250bc46908ce410a505c46908ce282c87d84c721f1282e25a84af22012816227948c930f171c110498182a624fa4b2c46b0ab524fe2338469127e23b44a1c4b7099a130c87d493f8c7e191c2528469128612a449f49438c7e191c252846708d23e0425a86bf1f0924fe26086bf1f191946227915080431e8c9278021127e27d2010c54d13fa1e8c01086510a9a193431f870112861b8c5154943a12e3a4c2354651841218fc32889650ec63a6a49fc46908ce24fc4c08987128526062348e87095623b47474943928611ac236c46911da14a2235c46b08da188431185e2928724fc23484a920f924fe5a0846908ce12bc8314021804211a423388ed127e418c25a9066927f0084254802111da11a42609072925718fc32395ea91db1294471c6470c7e1afa46cc8ed2a19232eae88e668adf090c1228812804315bc51282110042003c4fa88e308d2119c2a984e5013e064c27188cb141623644a1864708d23fd483881eb03be415480988b523ce4204823866300c61a542d293371d89238e49f89f511c624ac502493f91b2232a495c92b2a2228f2304c44f046d15be50585f90c12232c45e856f142d182630f86070c1a1824234846d1302287c2d9893e9147033c451493fab3624fa465ca0b1682232c3d187c696832d0446584670c42188c7418e8123112d06233906491c715344714a0b93ea14d4233846909c627fe323863f0d81238e2fd88e2933316a450b491f884e46348a794b91c3123b68c994d28adf46348a7950d0ade45da471c46b08ce526c29586db0182521a46cc5690ad64e0a465c46720dd224601d93388feb0e4c98947ab8c72190c38246c58d3a1b123c7c17702e62d2a3c2cc3b168205d455c472580d24baa043c135010d1bc602881390996022a34fc0530d3d1bbe32f86bc8d3f00ac0f0829501191a4605781351e1519f621286e50bd61eaa32dc04122e1177e3318c588b9b1aec35a8bb68a931524808857b20f515262bc8577203914a6294907f096a41c2294c4c7095e41ca27ec4a709fa3ab2273c7290d9a232a23ec4df2685071e36892330e0102460488c790d6a3172048c6b70d76368a00ec03908f9000e0488003003a583441884e71dbe0d7478f87930f12071a273c7910f32071e79086991e39000e00e883109ce0d742e680030f0a1b1c2a44003803a139c418835d277a583400184dd09b6133c0e3801d09b617343c285288b9b000c00e883109ce4ef41ae85cd23b2133c26d84dd2c1a071c3cc8e8e838f396c7718df91db63bac3538ebb0a660a4c0e345cd8baa17340e686288a933bbc294c7991e61139e00e96072756136c747879d0f261f1c7a1440f884e3912100c4d3233d071e3f895ef2501024629a801d04024ee200ec01d0a6a024403d8f332c76071c27691cc838f071c799963b012201ec00e85350a52000c12384e71df63b1c016866309fe090402a847b1112224c3fb854901160a3c771947f1e52196c793840f0d1e177a32dc4690f421e7c350919d0ca9103e7248ec7081a10142078f268bbf3bec331845f0a6a01c42ef8f270d9a1f5439b8f2d0d4a58d22efc3052c211526799963b0122007429a8529027204ec72496291c51139e0e38091003a14d429480030f421cb432c84e71d7e0a4c7eb874d11a20b9c42285490a0638848f696290c7238fc76887248a933cccb1d809100f6007429a8529000613b462a44e7803a071c3968f330122000cb1991b511a63f5c76940918122139cb1d8dff27ba0aec7798673003a14d429480030f42091c47691ed1e1e388c33184ff18b2223446d85490e5239822a4c7a10f3e4afc789869714161952048c4e71d0e02447018091003a14d429488ed1e45024604885491d1e3a0c74c801d09fe1cb4123879f0f4211a435086550cfa177a2a4c09108d21e843cf82471c0e3834350865b0ca9024600e80030d9a1ca40488e071bfa196434284ff0d22378c45492cf1112223446d88ab0dde15246f3869f1bea1ac617e93728d3f37f422f824105221f546fc874b2c61152639485488d2347b432dc67d0f263842207c309295d0246048840f0cfa58bc207867d003a13fc04887290bbf007429a85291b6a15a42b58e651b3a58e2207c091007e099c16c84e7048e1ac401f82670576175423482470b9a1e842ef840f23fa196400e84ff03a2237444892cf0f1a38c2048c03f003a)) (q (ReplayFast.packedGroup 6 0x270a1f6c01f001a06644ad90430c82194c3b58ffb0796106451f843d1ecd0eae21e959482e7256c1f68a2d075605ca207c3d7078224ea1d5c247087a28320b9ca2d0756256c821817327050fb64ad8a2d087a0ed420c845710fa453ca018a1287570eac3b2895b07da0f6c4b083b5083219043298763125e28fc2fc840f08ae4d3436d887d018246348a7821702d6173c4d488cb226e28044eb8926925f1904329876307561d944ad83ed07b625841da8615083217cc22b887d231a085c0b585cf12ea271c4d785fb226e509c497497592b60eac3b283ed076a0f6caca8961886a52344bb43ed876a410c20c83ed147e3d9c21a843b291a260a1f6c41912c2272caa1916d231a0fb49db496188323d9cab08435087652344ba476592c2190432987650c921b0436449618756256c20c824929fe0fd4ada948d12ee28d44b0898c946b09241d594ff07ea56d4a46897712b6091c506c5f908321164506920e92c3116443d89611f6d173e126824725c500862e78020941b1d2443e8f1906d9275e2a89192938f26bc72f8a0c8757256c4eb843d0ca619243bf8249049a28d41da83cb075e0eac0ce83f5089a53fc4ba89c7284a4524a944a35887a28d478f8a40946b10f44ef95951469277e20c916093af256c21e89d71bce21ec8a2922693af0f044ef89d70eea51f2913d4251435488e3bb893a924f24bca018926a43b17ec9165215886e50da4b2c5eb08360f2c4b291a8a403148c38251fd863655aa8f0c5eb1a993d9e7b384569e1b10647864977887610dc4bb49d593aa56544ef49a1882a105c4d049418c161f120bec2a70e260bc20bbc5eb241d05ce0b9817d128105ce0bb817313850896302822492c31ddc4ef49398f8a1ca430f49338c92190436044bd897a458a0bec93902fa24ca0b9c17312c146c689f88f4a32717eca0a4f53abfe3d4c824828b206d254e32486410492091c820904f051a0a2c84895eb1ec90ce682090610672254a8c5c1330492092c00a801b2ade04a4184844b13a1254e19d938282ef05d40bb8952a3131534312516f801a006c07d819b2a71457e0ce9528a2a7204c9db4edd883e3b728a3c2090f3a10cc41251438a9a4cc287cd147028142062528fcca087420482189caa1031d5484050cf8f263ee2858c0cd018245ac4ad4f7d9efa0f9a840c757147d410e3a989c2a0670c6cab8502f8d364bfa808cb1f0a762c427fac54518253f16a68822c9e4f00440038f269f030c941ed836a9ee717dc067934c9e87417c3c690569e83185c76f4f3f88764f0ca164f3b889e243279bc43b08324502278c2b509e13cd62f4853d2bf53cce227812104653cc60af82209e5b44f41894f298bd210ec3768f1c9e27113c7894f278c2e3aec08e82349e4310f41eb8f1fa84a44fc6f34f1d883650bc22c49fd883227f278cc16b231a54323f5c7eb02813c5641791329e27185c486800f046d3c3e20c8f729e1b4c34a804f0b897e222a784c39924d53c1e015828b00aa45bc13b4f03813a025c0114eff805a12fc02a94a89df702cc021800e9de7130c9d04ef1a2a23bbe1fa82229dd717f430b843304424f94a4f890d046e02cc007401d8cd615ac00e4ee980e21272773c051004e021a771d0851fca04e47b148f7aa1a23dc70c4edf8bf615443154edb836606f470e47518cce117c42d825b0ea21baa351c6a305fe1fd41404ed9808e31bc2458ed38cf61ef2369c6d3016e13da007c00f22a53b4600792a29d9f003cad74117801e045a764c00f26c93b1e007937e9d87003c8674ebf801e4fba0e1c00f03853aee007932a824b003c0924851801e214271bc00f1c6d072600781c89d37003c8a14e93801e4a4a06fc00f01bd3a3e007944a9d17003c7e24e87801e489a32ac00f0ca9008e00780229d0712fc7564e818d12015414a802b1d0209dc74183c501193a0e32f90b10fe53a0602a865f052a00ac423884d23ae0ec412d83d10119399617096269cc701549ea8e448a9712c42a58e768f8f1f1ca964e618f3241ca72ec06b2641396e09c92009caf01249604543a9d64f1a248c69500c6150c24886ee9c9b01042424df78056014c0464d2182be07bc01e8df69a3f4fdc2c64c859a42347c64286e31915347e37686e51a3d34866908c8d0dce34ea724c1ed2ab5222e766888b2c41391602a94de9c870a3402a802b1c16537c03f82e7026647824d5c2ef00b626aa71fc39b1d4d38e667387131b95059e9a88cde82c7058c0b383f5044138c621d84190bda38b69eb82189c5315142dd4e23815e3c2a710c2510595387600780e12b5530e600780e723151e3e3c78abd07962ae23c7c3d107ae30e23c2c78f0f09289663795790f7926661e383e6801f003c4cc8a249c370f6c9af4e1182d640ca706c4152885381e21e93fe8a1f0f2c2874e03883253d26ffc44d03720f6c9c64dfd8f9e39d26fcc121292137d620a83c908ad37ae30c86509bcf1064a2b4de387ae10f472f4409852a10226dac60b1df1368e2a284472bf93676826909b05de3f92234c60b08d133560a8916a98bb3dc4145829921b118fe31f904098b33ef481d82c5212531560f98590969703c42954b41887a0f5c9a64a339f1228cc7c846518242194251ec43b27fd28ce2558f9e9463440c88884ab223928ae21d9566942f106c8dd4a0b8bda1064afd450f8a1e) (ReplayFast.packedGroup 6 0x113c225878121461d8c850904329fe0dbc1da816b08ae21f48c6950d12b6062c0e7901f070e2752006d56f213a1f24327864924320034499892e801b1d9484e8637001a3d840a68fbd02a6420c04381471fc602bc123903b0062252402d837f11ca3a5409387a3086a0fd411e824d064202c43d79099057a0b0445a845910e221f44a687390666463441e883f10821ff447880d90eba17cc10b816b02b60dbc48c87de857b00c439740b1848e31644c840878c9e1904179400da13a091c81d837f0eca18dc4a4812707ea193c3248641001a006c14580b1070222d4060916b0eca2524123903b0c6e0a2c19088e51d2a10d404340b1848e40ec0158949051642741bf87650c6e049c32786411fc6052c0a290831f7a0af405882f389f2140c3829092857b1d947f1814522d60c0447288610c6e3a5421a82f31362021e043893b10e102c615e80b10e5f477c8f94087848e40ec0158949051642741bf88e510c21d9431b843507ea0fc41f4845910fa22048c687e9010e3f8c1798301028a26f44cf8fbd058a25343978839108a382a043c24720760a2c84e837f0eca049c32786490c82003400d808707033ef40a8908307021c1408190930c0a43143de8df320d613fc77f438182a2420c015828b06fe13e4300894f1dfe1ef4849906b0702422c4b084cb0de24bdc7eb4381a2e64a94252929720ed021e083807b213a091c81d837f0eca03048b581550a6a021a1bfc6650cd20e048494321857a2642043c0af048e40ec015828b00b642743d18649047a253441c883f10820dfc47883b121161ccc0439305123625ac25287d32a3a45cc18e83210eba42624a6c25904b6424c19983818f5e42621bfc68900b620e44208845076209dc982838106fe129425c909b20324bbc83b48b5929a265432488b5125d253e27c814d0a4e3d84835828b1dfd25363b286371346091c81d894918b205347b0828b132923963b28637048e40ec4a4843507ea208c43d88e5129e11644f789a3129a1b9c16289e30a46255caea85f313d52536123894d2075253e123903b0eca193c320894f1346108c16189572402424a4a7c7650c9e1904126824712760f9c20b89a122d6431429183b506d205446f98705134a420c83584ff21252536397828d13292526327864904924864825493b882e10644a649378aa648b2496c5f726991fb629c89808ecb049c49045c1a2ca455a093c12713cd04a61db831b0689049e0948a21024e451c09485c1082e049c094855d134d170621a84590b82289c4be85452bf6179c50945c190f645142278764824f092c3ce81270b82113c126820b082210c4a2045c192b617044df89bb0b8226fc12582470182033c066871d127625ea38ec419087618345058459026e4e522e0c9bf0b5227aa093c9bf0e3a049c4d8895712f227bc2f6860d0b8215143f641278e3a26fc49b8439137e1c740948133126e049c4a485ed0496091ca51892d226e25ec060893b92e210c44c141278266049c08687cf1fcd24de4a789bd12ee25ca38ec1290e3a5764929471d8e3a082c4df879d127610d421e882513c610c449b493b927617b44e1898b1361270e2f6874f8832570238ec1290c9e192438e874f0f9e42724dfc129144126ee718897c93531064af2498d876a0f9a49bc957134627bca49860b231a22f41a1440f883e0b8a094c9e70252451c4d4898d089e112c20783e710f6451449b918b299a25f249bc9372446393a4c6c98d136926a609489a92a2a51024d9d5b108a526be1af83e09353190432994850ed1267629f940d27d5264e22583b2928727bc38989b0825355bc00a801b0266250c09482490496264c184843513ce462c4ad841908b221ec8a2943312f9264e4a189e7087a256c20c845910f620bc4be85c11369250e30b85fd0c4e14d430b820b128617f43ce824b049a18a44c9899d0862465c208895b086a113c22689e70832116443d887d228a46349f589b31412231c4e7499d841604cc1898f3b089e041c4f3879d104a104c21e84591102203409e90b1134d264e10581330f3a092c12682470f5e1ec4172915d0821250e2fe81330f3a1924320800d04960054126801b018203ec8b780fd0862264c4ce8535039a153435f91d11286531c208843513ce0504406895b1102559a4cec13322de003400d80fd01f61bfc3ce85fd0862264c31385d30c4256b24c9c0c1049609344c985d70822279c21a895b0832116443e918d043217cc50949938266003400d80fd0a3e189a4c6c13305ce0c524c5c9ef0a8a57f24c1c6ff05c925de2a28a0a92eb105479a493b8a7a1514504492d8832116443d887d105e463410c85b90bda262c4dd942d125918de327864924320fd41258247061618dc172814d02a219243208249048e1b0449d89611ea626724b0d09321061cb4845493b8c9219043608249048e3d4c4ce871313251d3e4a7871312d518de3a7830b086a18dc49d417382e6279a49dc95b13ce106422c887b228a26d4513915712f924be1248247209640ec146908a924f07cc2c7476b883217dc10b474f8616193c32492190e9d1d964da8a271b6a28823a7c74f13351d662fe922c8e9f289c2268249136a2744389826f209518de3278641283644f4380433f884e17acaf2833f241d0fb61f689be8b9f1d643a7863687db05cc1f689c90b52))) (q (q (ReplayFast.packedGroup 6 0x133c84288fb21361a1439586d3207e0a6401586ef11aa0ec437886b11fc9097677d8fc0847f01349ce893a82630aec07dd09524e6428a026c131211e097482f804d0262423c11f907b04ba417c24980fb1ec63ff40148e9d0cbe0a64265904d00aa14cc19887f30fe206748eb884503f2096c13b832d06e60f82265c131211e03ec7b182990cbe08fc83d825d20be124c7fe81e9099a00a48d98077203a07e447d8abf26e6014c84d84cf05fa421477188d689271a24342904d213601dc47d425d82621e64847423f8262423c4788131211e3ff407d8f63047e013681f804d275a24ea11fc3b500ae1a1c24681e9099a00a474e865f053202343f987f123ae47dc12d8493114e0cb42a48331209a0e641ef40fb8262423c7fe8041099640fc32f84e70a0641ec343879920be1a3444b889b113e205c8eb881f109e1b1407d901d03e64c1c1f1904d06e60a3494340fb806a08fc0ac806103be15e4979920306e602b41f183df013e0cb412e817f0576031410880fb1f811b16098908f0f26196c84f46a180821222346c131211e1a1c02088a7203a4ca491884dd028e42141bf8fe48a07132c281903e8a4b473482645038262423c02084d300d6029472e8133028e05348e686a11fca3f0482688492135139e0208131211e129425a84c720f6421403581530149132e098908f11e212ce055893a896347bc8514479a39a41ea0eac4b31cb504c60988fe50ce23ff40ea8f631be2010426f91f120f6426c230805d0d1a0c144608de902a63f0482680a5005e02bc1208067203a15240ac90bc860b3f946f8907b0ce2137c8f8909b210a12bc95a889911c20c147e081371c461b146ce4305a1361494a9390951b3a139a0eac1311ffa00a40f483051fca19c40ea88c109b647c49528fc1213641ec25b936c83ab3f9403d90851dc613240ea837b80a202243f891f7243e4dac826928321350c167fe81e9005204c47f2805100f60c1480e807500e641ec82684b708f23b8c1bd44798ce2230426d91f11f824db484d43059ffa07a4014813100f606740fc807b032240fc118904d00f20a2c34d84d1157e3b54264908484633f94028807b0d3a01dc76a907b0a923b8c25b92dc832301ec7f292f91f8204d40c880790b22152434e8a4f1daa05520c8c4d1275504c67fe8131000e01b4032807100de40747b1907b209a077401484cb207e4c3caa488e5096e11e48ff921282633a8474f8191207e476c83d84b1209a01347fe82071ec600a40f484b71d7a4be49879549212a3f0415d82d705a211e43f987f10ff647dc90985490e5e421409d8ed70a06426c06d8305015a04c41188ec88e5f136c363447980aa3a7c7e6808920be04cc9b7812683233ff40c892bb209906461038f63051611e483d84d127a64dec84d9085032205147e0872f149a425223cc2071ec600d427d9085029623047e081e9096e0a2c02a808d1e721fc484a8fc7001211e227dc2071ec60a2c0c884b30266051472294c11f821fcc84d91d7060a4a6412c90948997081c7b1828b005601b4038901d299241ea161d21f20f507568ed907a8323050c84782071ec60a2c02a84c90586134483d81910ae2484c44f884f0fee3adcb1082e7253e3f020c8c143211e081c7b1828b00560b0c268907b2992407426484cb1ffa057c02a8e9f1d4213ec3f89621011a3f040ed88b50322490c0ea844d104913ee0a1908f040e3d8c16184d120f6132427d44cb8286423c1038f63051601549e793028587050c84782071ec60a2c264867114da04ec7e080470911081e03281472069050e4ab8fc10166051410390950e5a0b0c7b184c700ca0514023828d0d12197c35e88d10286253c83d42c392ae3f040a280b3040e4254396828d0cbe041c74e802b09963f5c3a688d311a20b9c8eb884500fe096c16182bf10c627e483d80712471255e0838e9d12ae3d8c02a84cb02764ea47314957851a197c0a3895720f6018c782909b060a0c524b0c795213d255e020814700ca253e26980a4929b4214179909a92931a540318d21108e225c13b8de524250d864a18793213e3ad49fa836106a2417c9b8829b1ec5250e9de893b8f26427a499ce9f1d421e643c990a320be427c055903f051a41344978f110f620d64385492f8d5624bc7f2932f213641b4252907b09c64ad40a98897062e46d48eb82bb110e0ccc7fe832d242d24be0a382fd0629246e0a387990f26417c84f80ab062e0c5481f82bb05fa2466765885b209a166441c91f7242523c63cc905e91cb01b40388548916b07a40f18ffd1df6407241fc4332b791d8e11a82330b8e3bba3aec02d09864bd23a3c4c327a11cbe281866504b24aacb01471f884a572a37cc41910f621f4417918d2266077c10b46d3800649fa32cc60b28a514660018e5683a319640e844b180064e7a21fc00326f1101e01e86f88713451c775438183e24eba1bfc4b11ced0cce33595e88457184c115432b80064c92190c5190da50bce26b931a8593107416442c1887e0e2215ec6a72a3d08f693a94e4839f10e4854415bab46101a093c003252103e6001937681630cac3a340878866465c37f80f923224ef487a401f8f3a55ea00ac2e70c9e192438f87132139003600a800d0c92194c4a1844b0f0253bc4e640158492413c21a83f50c92190400a801f0ca60934123841b136a) (ReplayFast.packedGroup 6 0x4aec7f280ad05020e4c1c6830f25ca0c52026c00120da19ac25f802d052a03ec34f909f0fe646d48eb8e83026247ca024c00f0ae21a740398049238641ea024d1e720be1a749f880490002009c03d848d09ca0172013c00f0d3a000483680271ec6013426a907b0a92015c8f393f120be01243a391e9213d03ee34f8295107501360138f63000241b40078571094241ec256869d299642541248e9f0a92479c03993f120be1464026804903da40fc7f28f3904b9009e007857109c223bc9688548801f003c9cd903f004e03ec7b184e10e4903ee000906d0072479c80e805300c2223c44988af0fee4a3c84f84c303c615a404485b70266186c85183170fa2465c2ac4061800241b49478eb3213d009e000906d001e4e6c81f908500c247ac9b9804f00d241ec7b184ad091e225c8da8e83004d0186000906d001e4e6c81f803923ce407407d8f630e4a129426c907b00c2123c44b91b50b264a3c84f40fb801e4e6c81f8113210a02b609c800120da12fc17f909b004e13fc756872921750176842800120da12fc71a82ff18be4254394909a801f003c363404da0be012423c869d000241b401684ad05fe539c84d86c3207e4ad433788972be6427a007c00f1ec6417c74f84a5009a41ec26a807726e61464024903f2576000483693d9213e3d8c8428fe51dc6014477992090fe60aec8da8e8301f5012674f8ea1052a40fc024930f2a920bec1a79182809b003c7b18057094a417c000906d091e225c44f91b50fee3acc79e909f277a40fa007c24900d200f48f582e7001e4b440af8407094a13640118133023641ec0568fe500ba4b24247400f80d247ac34e94d71d3e0cac81f901d26be003c25284e109b2421483d80610099044e95d8fe4809b0004836848f112e46d47568027964e4252007c03d00d247ac74f832b207e0004836933f061611e424684a90b22316c68a8251194500060008f63004e423c00792c52099003e0268027211e00047b184df001e41ec13680630d2a4b4480e8549040e11f41828d9d0a5e07d424a905f113e0de4b1e4027801e41ec0008f63009a08fc2528027207e050c44c880503223f9402e815d00ce07bc203932702663f040578113044e3aac8e4857106e60754826828d11390756007907b0d0e08fc25281911fca00047b1804d02ba101c099806703de4c9c7e080af25960b9c78488f082bb00047b1823f09ba4214007907b03223f942c8854903aa4134997815d213604cc04f872b163616cc2a541d5801e00047b1823f0a9240740a1889f109e009c81f84a520f6013414692c3113a1e4c82f8373213e07d44d7415d80023d8c026804b02ba42b20c8c0011ec601340258065028e02840aec1f511e1050e0008f63047e137484284a5001e41ec343804d114e0dfc80e8fe5028e101a013c9430099003e0008f631be2134c11f908e800300048478191203a003c83d807523b5003e0268001211e050c81f939b20be3a7c0258191203a10fc826828f00aa09040f6824702d63a7423084b703aa3f9477d800f1f8202b4013807d0fae39249f087f30fe215cc3fd8845250e0ddc1ba815d27564ee426d84f9210a04ec06c80db08460a9c1f941d5828640fc000908f1d3e01340258191203a10fc8268695096e4e6c82f828f119a426c34b92f91daa3f04842802703a906460268001211e050c81f939b20be07b403d8e9f033a07f4198907b1186413428c806f03210cc60268001211e050c81f939b20be13449ce82318f2e427a0a1c001211e050c952907a828700ac000908f00f612dc0a1828b052a413482f92bb0d3a479c7f28ed5203a3b8c0f1823106f5050e25b8057091a00ac0a1901d0a92078c96c808c82870cc4826804d0002423c25b802b00f6479c039905f03da050c84f939d09b64aec7f28ee306f50cc60268001211e19c40258331210a136c24443318056000484794c90d2a40740ea8fe500da13ea0a1c66900563cf419d8295277d000602684e702864134198907b047e129403d804d08fe0e04842851b207e140c70a806f00e6417c7f28ee3203a0dfc8ff80008a37050c826833120f61a1c14c802b03aa3f940378502870308fc252804d0a3e14747e09095070240fc14c8f3903b6078c348901c8703146c28f823f08fe050c826807b009a012c2818e15002601cc0fe88cf0325050e11f84a5009a1a2414985330cfe1fcc3f891d723ee1a340a184cf0a3e147483d8fc1212a229c12c901d070240fa0a1c23f0d1a11fc299804d0286385481f4143a10a1a3433f87f1108a382c17383b111aa1fcc8eb82930d1208fc252807b005601fc377814305761cb484a852702aa0c4a346c4e7009919fe02a8293047e129403d804d0cfe40fc0158e45011a076c34681e3203a139c348c15f0096147c28d88cf1fbd1a3684281431dc519fe299804d0cfe3852299c23f094a013482f8e81207e1a342998fc105b23bd44b0468d809a1fc442292c30f2a407484f815f1be63bd489e94bc8a67009c840433180ee0cc2281c04d00963a7c281829b0532417c07c903e8a07140c47d909a8a070cc483d868700f608fc25286ab009a012c74f84eb0f32417c07c903f0a063f04299901d03c6229c8ff8df68a670924026804b02be3abc1cc827f05ce04943488fe48a07013428f84e79be624ea265d2b51fc90cc611f84a51d3e)) (q (ReplayFast.packedGroup 6 0xfc007908f000241b439690851c56054c297907b014a01348da85df1f820b64a9595cd2062098a026c063112e4c7200ec00f211e1a24000906d051a007483d804d11a64c4403090950e5a1c9c4a6406180c212c484f4061801e1e4c847404d803a41ec035800120da00e4007908f051a19748da91d7080637b403f825b09f20aec02688d1108a018484a87ab015a42149678fc10076053405240ad84da0bcc1b88fe500b602b2030c00f211e0a34000906d0cba00e48eb825b00fe46d46f684030d12090403d845f23c61bac28286e70ea242142b0831f0e7a054c40881411515013619682bb09f2003c8478689000241b498886e70eae42549e4909e8093192c382401d80c60004836800f211e00748428153263a00e41468897113e475c427807f1d6e0aec970401d800241b401c800f211e0a3432e849114da05340a38fc11fca4b3c93e837e801f0004836800f209a01247b19389009a40fc00e8ffd00c207d407d92eb015214bc035814d210a41ec7e0921f24fa3b3207dc00f209a013481f80491ec600747fe806103ea4e24000906d09c21364842907b243e225c27e91b5212a3ae476684f91f8205349ad4061803a3ff4026903f271201247b1800f209a0004836905f0512018426c907b2bea252480e4061809a40fc007904d20be0a2400e8ffd271201247b192d1270a407200ec00f209a013481f938900923d8c000906d003a22248fb86c709b20b0a02ec8eb213501360268ffd27360182026c0491ec601340248f63207241ec9c4800f209a0004836921f112e46d402e8fc880c3417c9de8230809b3bdc8424049800241b4261800f209a0004836804d00923ff403093c1207d018602a866b0516150a024c04d0092417c007904d273640fc9e680610aea4252030c28b000241b43358055005a427c2b48eb30eba3b2c44981db03c60b143f1901d1f82096c0af8043262d0136024905f001e413402a800120da013484a806101f64e6c320866f207e427c14585691d661d74765888903c60b14422901d1f823bec05640fba136013484a86cd000241b4331800f209a1a3c024905f00aa00b4120845f1d3a01849cd903f051603ec84f85691d661d7476588891126078c42287d50fc609d413b873904b60bb4abe886d206503ee024905f00c25484950408f83b60f92030c00f209a0004836804d212a198c7fe93c7111247dc02a8543051640fc97c8fc1005a07a444987f7011204d47f2813b01f64212026c04920be003c8268055000241b4016804d051640fc9cd960505b63ff41ae81e9213e3ac444987f728820222026c04920be003c8268055000241b4026903f27363ff42a18667213e0d74b02404d801e413484d804920be0154000906d005a19ac2a18ffd009a42140308fc11e023f949bd814b20f6532480e81f1062e0aec8f9883923ee023a030c2e126f90136007904d00aa0004836866b0a863ff4347802d11164e047e08fe505c2051403094e906210126007904d000241b40168049009a21341d88fcc8093012481f800120da1294256907b0d36539a026c00f209a0004836802d2b4e0132047d2130ae23f2a026c049207e0004836802d009a41ec047901d00ea47547599085213e044c33190952c0a0d947fe8fc925f214047e04113800241b423d8ec509fe14047fe909504d63f02047c049207e003c826828f00aa0004836837926c609c434782e721364a6484a85df25f23f02026c00f209a0004836802d009a227c3fb8fcc809b003c90f904c8093003c826828f00aa0004836802d0cd601242048ffd009a1fcc3f891b523ae47dc42d825b27260aec197833700c2421404780fba6f60b0a047d09f0cde0aec000906d1d7213e46f691f7108a003c826866b0482117c74e8fe5015a023c84a85df057e1b7c7e081512a56475483d86951d6e484c3ea82eb0abe21dc39e40ada09a426c6ce938680c300048368eb909f2003c8268055005a222c7418fc1212a010c96d8e6521364e047f2404d801e4134000906d009200b47e640498002130c836400f800241b40078ffd00923d8c056903f25763f94028804d20be4e24204404d815a40fc02680491ec6003c7fe91e700c24a3c80e888f213e056440c8e0e815b02b40248f6325764be47f281351f8102b602680491ec60004836800f1ffa00dc95d8fe500a202b43f991b500c102b69c48088809b01247b1800f1ffa079c0ee905f23ce4072024c00120da003c7fe80371d3e0cac034903f23d60b9c0248fc125763f940578ef7210a140409b932f2136013406d82c5212a38d425284d91c4641ea026c5010cd61ffc3fe88dd111a580c7669095094a38d2024c069009a4aec024404d89c2538a024cfe500d24214024804d25aa41ea026d01d00b200048368e9f065640fc335869d29ae0dcc0078ffd091a129c2a4881a809300ec000906d1d3e0cac81f866b0d3a535c034800f1ffa4f6c83d84a71d8a22248fb92b5004f4cbc84d400f8d3a092474f8ea1001e15c40138f6300d2535c01e88ef23d6112c2a4815f03de101c755839f00463a2c8a882b30ba6104405f821b1fbd009e0139085000241b474f807b005a12fc024901d00a6013481f939b0a324ef482f806f213e0784771866701121fcc8da847b00bb13fc2809095035e3f02026c049203a009c842807b0d3a3a7c750804d20be) (q (ReplayFast.packedGroup 6 0x3475d41e7801a0af2092c00d0249078600694c2839300340e441d5801a3a6a06fc00d01bd06be0068e8e8323003471b4173801a3a2a0aec00d0ca9008e00680228287017c946413ba55e1ee209cc21d043e0fd42e382368263221490241138bfe497a07fc779000103ee7b680fb21aa0a2c7cc40fb85320a347bb40f98856148a006c00d144d02ae0d1914b226100364f3956f001a10f40558713136a0c2c4cd89a707aa105c22a887b01f20924125812123e903e68a28249049625f4727877713a2112caab40abaade003432486410496093405586c113361adc79291250f9218dc00f40ab93ce10f44d3841708b221ec8a29155284a1f044be8a1b0eee52644e8408d854e39f203fd091051a413a03ecc5d1ee242bc14990c880ef1d54907406f8a8a57e2034c7770001018e1ea892480c31dd4000405d9c3e23f48a29454801b289c0068765145900363b287c90019005637185f5087a3c72006c05d12421d9403081732a5a15148438953132a421c4a9824720823a9c7528249209e19243208653049a256c00a800d104a0b7476882df1f860fb484b825906720cfc41c83b5086e21141f3827311021a24347941c80c31d9402e8209085e00540068e4a80bb01843b286410c9e1c0c02e909680c31d943e4405d8dca269a029c5eb1e390136227801e808b4b4c1d3401d8c021ef200dc15900b21f4a007c059015e1f6a000c00f211e000483684c1001e000400d801d09da006c0228001001e13a400e4045801e423c249800120da006c7b1802d008a003c847804d108e21348da83b125361e642d7905f00a60232026c00f211e011400d8f630f26427c0268fe5029601c402e80611f8201f40ed81ed03c607a482f901d1ffa0d7c8d9815f209a382c173812b0012065a030c01b1ec6003c8478ec1253e3944826405d800241b400d8f63005a0114007908f0fe60ec48da88d508064c4427c90a3015a42542ef87271f823fc484d404d801e423c022800120da006c7b1802d0f26427c0288f2b1ffa013420184f900ba1fcc1d891d711aa4c443cc90a320be02b484a85df0dce3f0403f8043275a40fa02ec01b1ec60114007908f000241b40288f2b1ffa4c149da8fc103b607b40f1804320be49ec80e404d80363d8c022800f211e000483680511e563ff43c9909f11261fdc3f19305276a3f040f681e30086417c80e93ad236604e481f4027930e08da00dc045000241b4007908f0cba006c84a804d210a1cb427f80270d7a12f445488d3006e00e47e091b51ffa40fc16c84771dea15a484f4027801e423c3448685004e4132026c045003a003c847800120da054c26b907b0f321e4c82f909f01560c5c81f82bb125e246200dc8b7207e006c84d800f211e24ec368800120da011433a90a30f5e469c38082bb09f2178200dc00120da22dc81f8039008a003c847865d0d0a01348b186bd09f2234c46891b523ae47dc46f885b0576017484288a91f8200ec0a690092a5603fc7f2801b256a26ac83d904d0d52535c856828308961e4c76282e7213e3ff438c867503ea348436586550e860eb202ec045003a003c847800120da135c83d891b09950136007908f000241b445b903f008a007439590852146135c83d87931236427c7f287af256a013444b4045808a425402e80631ec5017602e904d001e423c74f8ea105360a6482f8061207d018e00e800f211e0004499405d801e423c149828d1ec622dc81f4045803a0004007908f008a4134149805c808b0074000800f211e011481f829900bb24cc7b1404580c60004836800f211e197474f805d11f6426c39380f9008a3f042ef8505111a236c95f82bb06c1018e00788f1211d0176007908f000241b474f8ea10022001c037806900ee3f947b1907b0536417c9ba806305b20b447e086a300ba177a031d37504c6099c1a486390c760bd414082b90fe9018633c82db1d7a0994004800706aa0d2414282f50c860ae43fa827e803b00048368063003a3d8c07d909f00c246d408990950bbe3f040988c5e8273390c8264131801e423c14d829920be54ec81f411381f6427c007908f000241b400e8f63005a01848da840309f202b485140fb803a3d8c000906d2c2e0182031c00f211e0004836801d1ec600b403091b5080613e494d91d70cba1adc03190850a021cac8f18fc12136425485182e10da247bc382909f0cf21d5c12d903e80c700747b18061001e423c000906d005a46d420184f921461e4c84f80ad00c64252056c7af1bc1018e2ef855702a23f02030c01d1ec6003c847800120da225c03082930d5a41348e68eed20f5018642387f3003a3d8c000906d001e423c32e8e130f261e6483d909f20be124c02993b50a86076c0f18ffd203a0d7c8d983e1209a0dcc13b405380aa014c82691b3203901368da91d71d72216c27c82bb0e11007662b801d209a003c8478061207e0a5c82f87251ffa4cbc84d804d20f61a1c000906d110e22248fb88a7256a40747f281f31fa90186026907b003a4134852803f001e423c000906d265e549c45c815321363f047f290850e5618c2026c525003b007481f800f211e013414884b320bd013600e903f009a22dc84a404d803a40fc007908f0d120004836865d009a1af446991b50bbe3f04030907b029a429a030c00120da003c84786890cba2254026c01d207e) (ReplayFast.packedGroup 6 0x453c8d48d248aef10841144569995a31a41288d2480d301a46af45618e3a38c22a0c5451b9514ce8ae83888a4f0c946be423d889e3cec11b81b1024902ce8b4917d1c79010e2ff93e50442010c05941c388564f942ff90b9031e02cc96f823d11f102ce22681c3016624321f7d18f0dce035c73383ef105254c2273c43d22823be214ac2951fb5120602c810f231a453c24044ad90f623f422b879723c1120603884270bf2543410c91bb02b200bc9b34469889208144179145070621c2232c41b08c74ff489f94f4872754a41c994da858f094414f878728de52ac163446180e2107c22c887d231a17e49078f1d1c32543436680af0fc2173a034c78300d1117e14a95b6872701c43aa80592302084c9c1890702b205e441581ad1c324c7c40e437b8902525219fc67b090501c6256807108ca118ca4e887d067e27a21a4c43929450b3e3c487a880e30dec511807112b9039620a94f480e3149c2b08533145e01c42f384e70c3a0b3c22f8461218a45ac0c180e50932418c28f9070859f16c44fb40718a660b3c517839301ea117c23090c522d6527c0c18349291e02cc011807120c50d263058569040a0d2445e83050a8227ca1c9c533059e28bc219860508be11848b5948308d20e4c2b4864d0ac6289483143938c16081422483930692067448794130b2111a68628183293e45ac305849900460394059948f0ad208141a488bd08d227ea167c533059e28ba28ec6990a3715d436042cf8b521584293845f08c224a42d889f7218a45aca40832f0962126483140f588661474167851b0449039607280f5004515d6337866d107d15ce372871e8ad316a44c245618b3e2872259c95f01de180cac381830965157e3c487c28a6716a4299437d816607e41be803b0045150e0c5896f28da09740df809303f104e609c948f0312060c26745338c1617ac3d1837b08ca118c4f687cb06223a8c2e245278b6624f2292c42f282d04e60dd948d291e04e41ff83f5023a0884ac6825c8a33186426782350a323bc228ec04b273a50e441f451b98de20fa28cc0dd03911426ab287ba8a0f15940e281872689140e20d94f489fb06cc0de825c89cf0dec2738a390bde281a27dc4cf0ec5139e2f385e9140512ce11183f5099e08cc77881b70966081a267c11d0232008a265c44f024a08ca25ec11d291512ce2e98330896310cc3028ed9044a012c6f9848b0cee20fa256c37b144512562a8922c89270e1c930437b86f616b450a4491a83e243a23ec49b093a18e4003848688f71f649dd95e288f31634352837084c710bc89d80e3044203cc131437b86f627ca07fc37301fd11de3c1800086f70dec2a9924f06f611dc2fe8936887f497c1d8d2490c590dee514892308ee0dec2a6853513d227ec1d8843f12ba28bc1c4844d089e274c4db88c70782459221fc41b0bea11e21bdc37b12fe0dec21f847b0eb2263c998896c88f711dc21f837b08f61d644f4843f08fa4874507447d819e17dc9f5918d10fa2d047018947281e278223dc91d0eb224c207fc78301fd11e622f84630a7e1b8c28391ba887f11ec4f4841b06f610fc23c847d2662258c49a8e1f291a503c484844f12aa22144a8848f878223d223ec113129511e61bd8479266226242cc898488f325a42cc8962887f11e423d89e9087a0dec21f847d091e251451b940f2b2a0f044ec448f93d2285449e944f2b2a06ec708447d887a0f144c2443f887a080c23284630c1e215c21f447b93d210f423d8e7b142911ee4f4837b07ae56544b19331130911e61bd85f90bea17c450189632286261223bc37b12fd110630b85ff0c550ec622f846327d617dc45143ad931a07f21bdc37b075a184c2fe820513d2497c50e85a52bba511c49e89c1121e52141a4895d0be628521bdc37b0a9a27ea1bdc4410c2a0eb41d885fd06f6248a220c4410c26081450e89e9127a5774a2389c1121e52141a485f712b911061d683b10bfa248c2a9925f08810ec609984f90762184c22483ad040a117c232846313d2528c4ae916b142a03042f788670a110e4e102846508c60e4a220c5a5143910fe487942488130f5c204442388760f5c7e2440988365292203c5ff0c4d100e1eb959487e717d41f6c6e31e390f163a9920e877717ec8c443b193f628a429f8922875b1f24316845f08c241f4267906e874f17ec8e34393906e08b21c6c3b503fd0e0637194d286ff106c6a6878b29490dee2a9862686ef33ac0868c1286eb0e1c7834361887a0a9c20b915286ab0d5488484ad22310d5626284b921fd0d3e92c878e8693118c2328856867f10647d6433b8e66242c8aa433987820f141dd8aec866f17f43de433184ba4d5c05f432f830609720c9c0432ada064a0e1c617038608da195c51d2b450c7e2f5940728990c4621e841b0bd6115c3c887972802570a182c60b0c3d058e10481630bc50bee2f4846885e710cc72c42ed882e5702175c57b0aee4082161c14d057f0acc05f42bd8096122215cc42f04450a6e1ff9198852b220c452887b228a10f430585eb1272014a140c0f1287509dea0d94810f56516a139c545235d09ae8108577204500360068f2684cf00347814265801a3b6a131c00d1e2509760068c38849b003470e424b801a5542124c00d1d9d091e0068440847f00347634231801a3b0a10dc00d1d7d070e00681c2840f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e03580a2806b049401a8ab0825722147178aae824b0d1c01a8125025654142d9913d07121864232916b0182038c0e48235020e1504a44853d162115062d482fb162511962d48b28871317bc1bec53d038b16a46d3412ba932186430d83e1038a04ac3e5924d15e907161f0861b0f461f2c92685a915e104961a39499006a186c1be8389293e04940e24389865a0f843e5906107920edc57f437d865a1e8c3e58540868f00d4583412ba18a45aca4f9509068a038c092812a838b0cb430c913d068e43148b59509068a038c095c1c502550d1eac8837d068e369a1bec3470b562c421a3c4150a7a5702092c619089e454411b81c5024904ae0958234806b44f430d80350a8a1b7a0bfc5a917e100d61a386a303b644f4108861b0ae20df45f19483031625bca3687cb1ffe038c011804f037e407c0ac81ab103a205c0bf8029006a00dc7b2904120de025c8ec437da27a2fdc7128883114a16a417d8c06868f1864232838906fa34ac30d87cf068d0e26a4c913d065a0e24712887b11064514452944d0b520bec6a44389a932186430d87cf068e0e22232c60b2932186c3d187cb0c6e0df43858d09214211943a98d0086fb523c0dd837c8c6f1e8c19685418eaa55fa1bec50703160df4a364533876e1d6c90a42c18eee0b021dcc3b923f90e261c48533063e16a46c045338b52342a1c4c5a91a7d0d1e105860522d6516c73a83210dfa45d2024c63d00910d160098007032d0c760ee9002838709f44c9402b9ae600ac0bb81c3063a0c5c21e91971722106422c887b10fa303c41791450d0a4634a9494db1c9e1c3471c819d020e1dbc3bb84f11aa2466c13e81d51a4a550c6e0431d838635cc2a08b911b820b1c58d940f0c9d0b1e1eb821ba59a54720e1cd73005605dc21e81c3227a32b458d841727fe520c6e0887d218a3494434816b07961d5c2b48346838735cc0bb8541038600ac21e84330bfa076c89e869507ae21ec43e8881105e4514324868510ba21a442a8cad181e1c3471c95472a52393c2788107033a1dbca7d919b04da09ec13e8e7304360b1c69241c3805615040bb80cba27a14ca015cdcb1ae62a4401587091b5100ae6d48d73152215040bb80cb062a1c0458d9483218a45ac0b580c10a7e28646078d251b82184c31b8415079638943ab810b02121efc43d887d11021c3c388914510d220343f48e4f068a0d1c0a086af0ee20c74015869e819735cc2a081771522070c380843d181e286406541c383b635cc2a081771c721c843208389038611341f087188c832a4409686408387076c0bb81c30de61c661eb905a8e1310f4a518b908e0709ec8cd4701889e0e22065c6130a7e0f5c717954710f622040858109105e451440687e92a521f1472786af033e1c4438787710cc6195404180cb0281086e219832504360754124934904491bc61708fc28ddf09b416346e98b5232ca36bc4191c591a569ff83e707ae2b4a2a0c5411b911a1e07980228a832a4434386951b0a2e8c2a089c28d2b1a1c0bb8a910a8a35cc37495d90d291b4e20c841516c91a562a286d72b8210645c84687862e1a5410485bd02ee1e745488687010e1bbc60f8db905f622ec8a28e4f0da6461436146d38da63612377c177010e1bbc2f385e91b611bbe0bb85bd1ae61f3ca2d86ef03160b8411246ef952210f43058e29082a349234ac3131b962a4489e86948dd71adca1095550f3506b60d6881f00091ba6374860b235e2e42374c9c316a90ad618482b50e091b7e2ac86dd8f9e421a36bc5ed0bd22e1a369cc1f1b7225d469946d18dfa1bdc0ae46cb8c16139a357c6af0dc21cd2362c7771a811b0e3bb8d5c8d5b1ddc6ad4687889e0ab421786a3004e132c09282072a264542013c1b10306009a2e2c6b50675164e20f821882ef05dc6e64263808207fa0bbcd7302ee10f435641779ae6098c0bb85c50b262e4421e9485227a372c69295891959164e17386c5087a1a1ca4286c30b251a1e4b38b3d0d0e2e1a356c5f90d5a483a362d40f0d8a36e45c38d4b290a01c421b8d1b0d2e3a22362d40f1b962e446a886e3290a10dc7448d248d8717c42fa8db08b8b1f242e246b18eaa1d4c69641779b9235cc21e81770d5b1d4c6e0461d88721872351c42f16151a7e32a86628ccf17ac30f91ad0f750b5e3ee866685a30b4416b84108d2f1b8c3728ca68d2b156491e87211c72420a348c6e7039d098e6e6826316351a1e309843b07e617d420d8f1d241e116437486dd10f64514a2891550d161cdc343426384c60c5a346c5f12b011a1e38c88e10ccd1a168a29155181d098e6b9843d04c635cc20d845910fa463489e8b912a3a3702324c82f0c92303a2c9c41b08b2164c43e426384c635ca33fc1690045098e21e841b08b221f48a78dcb237636a2038c5ff04c5006e038801a801f01c4007467980e223da002c071000919a603887d28ccf01c4439466380e221d232ec0711191195603887de8ca701c436b464f8f0600043bb8d508c9b041c0ce88f8827b033c09e46418c82303a324d4bb1aa1190e04286b71eb919067f1810d19cd18de41994da8c63138c35292628b7f4eec3ec8900827b043409e8809101620bc45085bf285916f63158dc88593453cac087a70b7a0b22315cb1b0b56370230ec43719a117be2f5841b2b81173e09294fa8b8b1c8471c909c8b27) (ReplayFast.packedGroup 6 0x42447b282990d6a2afa09dc2ad1d4a10c48db86f70f721e7436881d5098a04ea39ac535160a229c1f388810fd21cd43b4832d069a0d4c7e790b721be400c8fd91ab110d229e1ea8ac28d3713b434d84e491472b741ea8ab68edb0f3c3b6489f95f60f04582489d95ba10f444e413d8bee04f244ecadd148a528c54f4899aa52191ca6d488f8e262b8233cc1590cf100565908b05163e0054588486d887a528a29dc53b2bf5210e2149050907f10e402943f1856622521a0c41504a254cc1f88340907352c441f482b8fa6065a256d49f24764312188c78300c104be097882a859f106c21e8311095a21f48a2914f059e570a36ec37d0db91f76069800e8dbf1adc14f4393842623f44178392825f16cc09787dd0dbe17a41768b068dbf04bc01a884286ff2c145688b1f06430fbc55241318dce362a097c12f0c32194409842858a7a0bb2114c41b045104be55885b3025e1f7436f412f8b66404444785b3113222ec8a28e4f118a221445e918d0262186c097886d050a0dfc41c412f91322314442860d0bd20c8451e812e91371d34a8448998c1a17a4808861e9077105c79a437f947a20ea097c4490c1a04c430f812f117a23148a7888506160c841bf8ad6912f2f1c3768c26912b112c908489394a6035c52d46f98236047c0114285a28a20bc219879d04120c2ca9494db22aa393c3e7819d020e1c343b7945b1cea466c3d5827b050a4d7c9e441eb883207ac37c94a51046079478a41eba26a106437c81eb2949223e185813091170f9483088898f1e0f343b648778dce2ea2068c0d1166521d637186e7179121ce92091f090db2a947338ad08fbb14ec29e8a508f53012c3ee47439d0e1ea237cc5ed0df10df61be874281ff15c407f4867806a00aa431c43b1f891e160ed8784802f04cc00b485b887210ec5e64857887210ec5ea41318b664044098484f885a07543dc48499aee14ec6b548198dc65602098c5b302611026442840888eb11d4239869e826304c42f48b1082632c140988aaf0c1a187c4628667910a093c561464782b2003a284c4390a11014e371805285630abc15884f68b57206400245338d6e312a190cb03161a199c5664131905604c458383210a6631fc676860b0ccd14ce2f485ab0a660c122d5c2ed196114ce72988c48a131bb40294321960e04c428485e9006a063ca4c843d064214cc2d58883114a0c122d5cdf51986191c665453395d22b8c56c853315b50c86a4c818f0bd20c842d5860b0c3e23144428df50c8e33fa2d5c5ab1b8d14662d98ae08a1316cc2f48518826320ac58381310a1221242f485b305da2b22424c5e902621424583860b0c3e23144428685108716cc568468588724ffa098cb070d0a33845c18b11087217b409846858bd22c1c2d985188263182c20c861f0262231228cc74f15491426a0d803486432c840c7949906422bec1db8aee86430c8457d8aef16322b443ad831b085e03b4a2f89028a0f105c47a4321883614220c7c6190a0e063c07380dd099e07260e48234831f1864283818f09f607242678684831f10ac0c7821c82c718643ce945b0c0a45aca4f832102c61462395c3210e5520ee3bb8af6907351345654837952a1c4c53948338e2635da415c5b316211a168a884010d0a3bc215bc4f5056d193e01d864e905307cc7a948258082122a35fc5750d7d0dd63498374863b0c7481247e18fc21642408c10b02121952405c7571839202627087450521201624b86990b211ffe2e485c70b191fde27584e50ce247e23f1c63d23451f862b187808fbf0abc05f47dda4964e743de4079893201e23edd1cd27ee0eba148d5190fb60a44a7847dba06e0a2482447d7808248d23e0cf4b0f823dfa3ead07f20aa0a4482341d783ae3d1c0f58f568fa7083442147c183d2400a3d4c0230a8202fa3d3c4cd09823e0a01ac03505711e562d48d7e81ef10a407b4035806a1c923c5c6a50d3213aa0adc4830cf6056a3c3c6d904910beea268d4e806b00d430d87cf05f6066c2d48dc708be371217dc4190bda182c21e82fb1c5222f490d8dac8ecb0d7487a46df8c361b7a3b1c5e7171d1d763008248806b00d43acc5a9171d1d462d88bfc8b1f163c2c581bf263111e60dd861908f24972026c2ad0099131622583e107a24182255c751098a12ac49544c5a0e613147ad4751a0c6419c25c8f588e9b0834a0c47478082012c0fc4743952a14ec546473d8ce2122a39cc43b2b051cde31c848a8e671bdc395d3b1107d0f46395833986720f42397c5a918191cae19c83d707962baa1e8caf707a233f2394d2511a1e1d4c6854035806a1c962d48a8e8e3f17249ae471d8b52299a38cc6390d32122c27447098c1615da379c43d088e3332343c0e30d0d1a5681281e31efd0d561aa8a3285f7182c17d861f0a8a36b2343c0f303911a162e580be8c9f00f4112464985620b92320c0190aca4fca31bc1c11c3517be2d48ce48abb231444295828a83038c343450f837e163403581f888cb1054287861e806b00d41c4c5b30b522c621a3c2ad089654240e2c329003d00d601a913d068e45ec2e485c7038a39a445d4347a27a0d1c2f385e91b4d0d1e1a3861b0ab9071617d81c4868f00d489e861b0f961c2c85083470a7a36bc31b8d16868f0c1445d91450f12393a15cc5a91ae1049621785c90aca0ae411080f3032d)) (q (ReplayFast.packedGroup 6 0x184c41781a38346354a0d4c3e903510bbe6e78caf09f20bbc3e7847907de2e4c3ce82090866516c73a86750e0a1b5444a8d2685df32bc20b82ee88f313e40d6832d08cf1f3c22ac1db11150fee2fb8edc85df33a430984e71b9d0b2e23c948e858321a443e8506835b36ac6ba81ad0f9a005416082ef0596377c61185f5140a37e41858dd91ac236fc248877a85970c2c21e87071b7e374420d85f510322414484885f110a50c41658df9271d0b2e1da8bc5176a0ef47068be107f62cfc06b8fd305960534af342ef9b9e0b0421e81ad002a374420d85f50dc62064a1888fd228a4e8c177938e87db03b426784fb036e1d0a160c1ad05820c2c1f643238312087a160c1ad002a373c30983ed0582184c21e8ea91c66179422a841b0dc61fbca1883231991115621e8cfb18f634e48ab913f1c190fb63e687071b7e425a160c43d058217dc20c84e707da33ea160cba716be106c3f741ad9aea00546e781ad06160b02177cfdd0c0e3be467442c1835a506c09982c1076a0f2c9c7864507aa2ed41778c3c858306b4a0d843d0a4e119c24782c10832115443d91451aa6231c67442c196be2dc438982c1118d123e5a68c37188a1064463913f091d119e31a8c1129322e4c6e4841908cd18d65da8b4d293210648b08c768a4f506c099864488d310f4ac241ad835a373a177c44d0a4d06b618781ad05de4a74234938f1bf24e8a234c43d08aa21ec8a28c11140a37e4ab4950b28a106b618782e702660bbc0d68b9284af081412b4323878e30da177d48305d31f3c1bf429d8bee1b5a12bc419087a379c43e856f0c6906b61f78c2d135a1932044c41904ad001620c8613087a11647d7887b10fa22040d6876b105e451442a80c701aa54a411791551c9e056402c801b0e2e1c5417482ef0caa00143f8881308d21cec331832304aa0f1c14f829d0d660222322c6130c8a106427389b9186e19361ea86348c8b529c2e08b5e8c6b184c20c85f7087a379c9a6886313fa21ec06a8159105e003c11745ab876e397a26dc41f2aa50ef65da83bd17d513162fa943088d7024c01143fb864a54921c5c6b72a2d06160c2818d00450dfea2d93c91ce90d8664d80d716f109162d581808487090c122887084bf097c011435187aa11521a4c3c1118e245c442891310ca2444437877711ea0fac1f48e7d0c9a0e2a1a3d157082a0f2c8d842c192262194488886f058104eea79813a866b10f4aae93fe86430cd44384223885642e40c3825d04450bc643d868484af550c1e3930c84a70edc18d8360839f511c5954015802a2c72027c32506dd005600a804f163e2c1412981cf15be2b3c20b84390d0a21ec4309145054e1c4c178942522ae023457c8b152a9a2ab20e7cad10642094c373916b0182073c5704253960a0d1c58883170e0210cc3ce916b155e10f412993ff049e2ad2129c0c102660824173887b10fa20bc8a2885d2a52536c8aa8e4f00b21c3c38887710eee2b4437395310596090c15282a9022a200c32e825304ae2aec44a8ab8868f0dfc58841ad8bee56e2027c04f163d04eea9494db1c9e056408887770359013e027813b28460c5209dcb05009e04ec5608adf1546093c1ea841910f617048b09145068d04ee2628349027610e41a88917110a1164127841915390d4621c94250aa610fc58d434f8aa610fa1a4ca9f113a228c20c91610aa610fc5724347918e2ab458a949915f104ee52583491549013e58f8b11002a013c09d8b0484c3244448987e70fd21baa09dc071155e10c4104879d055a04ec1f3887b228a393c3bb8afb230a0d1a09dc3d5069e0f043da404f802a04ec2fe830b009e10fc01582610cde1b0434c806084c30ab4218879d06a2082c79d87351152041c17e87d504c10d4645a86b720fe3a3429f8a470e6a24fa027c4c50bfa013c27084db0cde1b04944869900020ab4218879d15860d4436d82db004a1cd423543518f3a1ef41a883e50e6a0d741fd435188d61e448f68fb120b1013e262862106160ab421885fd0f3a013c1058f3b11661cd408382fd04c2202431a426194862a744ce8abc809f0ab4218879d15861adc7468735117210c43de8ac3055a1e7439a88b7009e461435b876d20ad013e3ce8431055a1cd4561804f09ae4b4c31a404f8f3a10c41568735094a13a4a6a926705ca00fc3a29361277a42b40278351003e0c0c13085710c89098613092fd2111098637082611fee405482b907320ce412440d83c3247d09863cc8260918300043c4878d211922e63d786c8916f10c476c8873a7720b92337c4310dfa19bc3de47b5912a2aea262c4c5161e14e43da889d0d6a1c4c2ab907f10e6420a3dac6c70d6a41fc0a98f5d0e4212dc261908b20e6419c389937323b23d4c55b44c586161b1c26287b50d6a155c83f48b59552290c54e8abd115f1124a5148a7a202130c7c9488f8dfa0cda436c61309cd1ed65808aa110da292239ac3e5112a0f8a322c7830a91131629c853f14910716156844b038904ee09d8721111e427209dc015086217f48db86f70f720aec09d8645098a0c2c45788b505c20b6c00a85fd115e3a9436d86750f3a229c39a844b0f6922d61738df309b613747ff88a721223d9413e920b209d22be84388a98a7e292a453c6290c2e1854015878303a600042bd901e898b17f421891b706160b6c82086c70152) (ReplayFast.packedGroup 6 0x21f48a794111b8502ce43e914f231a21ec20a8cbf19f22e9421c82a7040645dc190950c803710f400d816d082a0c2ca2b887d011e44f48a784151b9e304410984fa803710f420a845910fa453ca0881ad1bae071c04780b3042210f427c8133082a116443e82050ade21ec4178613045a08bc6358caf10d22174372801b059102ce21e841508b221ec8a2882f10fa562c2b780b318462e94aa395291c9e455402c868b08c102ce21e8caf01662e4a0b6c415011e0f1c0b686031d51071eac48bc480370aa400d41ad878e31c200dc3411c4200bc00d843682db2d3419e845881ab09047b790c7052642aa047cd27006206b404780d5061636fc6168c7b18a2318c0b6841d07f5035601881ad01aa023e01881ad02da023c69c8d1d1a1a106c2fa831d2b95023e0d6816d03ba00c4047830b1b7e33046548c9b08420fea047c491035a05b401887cd011e43bc04781ad02da00c43e681c72abe43ca248c1ad02da00c4932841528ae21f48a784bd282212446d944bd80623742248c6e32822375a0eec031057636fc38381ad0f9a076c0b690ef07ba077486582511a7234746868c8307f717d4ae541dda7da4f9c860900722463e8c0ee829320560e6486d43cd87ee05a2005c00b000e0762120c241051a0a647bc4241a1ae0a2c7ce40d5848203521bfc37f0f4e229a1bfc4bb098e13247c243339fde078c7a3431d9a721b8c69b42f19f2612d47c5424198f6318c3718c7882db09040b68c5084ff0024a6c408f811e06b2137c09b012a008a120c3cd07a6343206acc7b18a230f46318c370872106c1e484c480ff057c906403180625764018830b0f9e0dfc0ed9391006201fca0d824107c6035402d90d10c3246f4a3a827f24d601cc2ca80071efe56fc18e424180fe0dfca4c805a81ab076c9c8824101aa09bca028c51058e31c2120ccdb16be33c49638f0c81ab350c96380d480ff0dfc0ed807f27be0f8ca5040d596e23c346ac407f80620c2c03f40c78832139a03fc37f03b61f3c17883fb02664e4483084bd0a4e124403f837f006210c416a87b706be3ffc0ba8dc280ff418475283fb00620c941bf84310f3a007c92387f5072a000480f81a1033e0cb4218807f0f6e0d7c1ae8fff05ca07740a68f6480ff413c12082bb05b61bc482080d5018e194c32a88471082050c199807f0c7e39c4837452796f22e243228ba4897b2fd459f821b183112466b7885b0921016e0ed805a87f700c418583fa88cf568c43942b18562178a1fdc37f03b62bcc3e783fb1b0e12f466d43fb8f9e0dfc0ed8af3087a0bc41fd8467097b1c4c39083e521e5119e2338ce287f736f469b83fb1749119e5af83fb19910e2e0fe835f03f1037e0de81b301bd0dfe01895d903590c1ea47896f099d08fe10385c90b8e08dc11a83ff023a133c11f816885e3506c01842a587ae458213cd37103ed07261e081c884770f5c72f41c98eee05f20d1c7730cc505f6a9a8de682f718640e4416d879230f20b1c77d07650126024878081b30f0c1c5408d8e2633a2018c0311ae9016e2d285bc8063373c6578307253a05ec018808d01b2058c21e93ff00b621f20b1cb71077e11a46f58ba081b302340bd8307253a4b1c9ff887b10fa036402dd18d00b503665af817d16e102360bd8031011a048411d8f74811b00c4183817b253a33a421c93ff10f621f4430918d011a041c11d82f100b754746e1403182f600c497d93ff10f620bc6088613034500c61bf82e702f6076c183958b253a058c3ce813306e610f4233842d064a12f430093ff091e21f436d86f510ba1f3c75287b9109e225417a856f25661a0c152904f27223f9c166953300b609e483080af0062211c1af87fb0ca63ffc0b680d8897b10f45c48c6307a612467868db286ff0dfc608448f885a546a0e7c09f0a9e05520bdc17b039e3044227848f291a2c72247c121091e10f4328860727fe21ec8a2950b0f85123ea488b1c88f31dbc31b41cf82f60c1c94e8c11034e10f40e793ff10f62184247843d27fe21ec19a8478891f523c6748107011911e667a817d1ab50bc6248860f1741073e5738afd02fa0bc20d3d29d034e3f7430384e719d1069e25e8ab30c1e52ca0bdc613087611e49ff887d231a21ec8a2882f039e0dfc1738205060e4a74099822f045a1f0c2b7876f17262c7431b8dc31aa617cc0d38217043205ec007447988760c1c9ff887d231a123c5c941cf86fe10ec23c852727fe21ec4179145045a06743e1876f039e386c6e494f91aa5149e69395dd1b9113ee309849086ff0dfc67444bd89ce2b9a248c4e716bd123e69395431b8511e63088dc8860f10cc2918306886f1fe406c437f8c26105c273430782c636aa177c411060e0eca111c6fb0eb9058e27c81ad03b60bbc11193df06fe32fc6b08c230f9e1ddc0b1849086ff13e40d681db04464f7c177847919262f1421b87cf0eee0dfc0b1ce7502c643143c189af21ed11e623c83ef172511e63e784f9035a088c177945b1cea1eac96b8e7503b64f7c6088163218a26bc87b85a50d59088e17784f9035a1f3c24784791846088c248cde31749123e3e782ef09f206b45e283d7087a088c1bfcb571e1a32d2111c605097a088c1bf447989f206b417783ef17361f3c3ce820928b639d433a87050c961b54608844d26110bbe27c81ad05de3d5421d93ff10f6))) (q (q (ReplayFast.packedGroup 6 0xd407583b71a9d03aea4683ff0376523c2f689fd02d651c413c81f881cb00d46b8820301ca355c659825319dd03966a7877b227e039206bc5a9089e28140dc86511e6604846fc85d5036e06c407f860b005203ac69180d71aae36c46598d7b087a16aa06bc20b1ae217b4014843d01ae187c29a815501823a4c1c6934c81af22ec45e9145231a1decadc8c9101ae3522075c5ed0c1609340aa85350c3e22ec8a2874f01d634fa07fcb6d01fe2e6213cc099099d09163ad920e82ff22ec8a2834116b903ae3bd8d72813703ac2a7809b02a9034e21e80d2821b002cae991cf0205034e20b8350818b0434a874029865a00a425e4069905e08141178243078900a6062831700d200a41c48543182d01a6062838901a611240bf95a1063a520c8bd85e500d206061ed827880d3167c3c1806900025784361417f871205fc06240d387120314069817f8a860c5a08ac5eb0bce32e2069c59f0dd103160978029018a2cec01480c5059e0e2430d80d3182e09141f7958f0c021f3c24786f5109e0a4c703887b228a513413e40d3805205fc062c2b9018a10ec1c485a927fe21ec8a28659289a393c5cc847916d9031615c82e7065a0e240ed85a90ac217b421d860d27fe26a443d887d105e4634899822f2baa01640ac80d3018a060408a880110290c460ac87dc859f569424085a9059e35c2155c81105550b0e1b4800303e103460688b37177d09f62d48be883ef072453541f1864a51640c2803f841e0fc2014c389007e00a40dccf330ca2174c09080990586081a014c389007e3ccc0db81b10ca217542e3844f291a0484105861b037200a421687cf091e1ee433a875f069a0d7442882f50f5618fc12681cf0b3900a601f83891e6606e40f88df9089e52343c180010ca21754090813304160b9c0ed861b0f963d947f38fff00a200a40fb834d06ba0d6417a904f0c7e1a4c978827483ef186c3e58789214106e60dc842d071200fc79981b70ca217542e3844f0416186c0ff8185056613cc72a41b9871200fc30d87cb20c237e4227948d0f061e44000412396860f045a2403f889e0e241888325037237fc1ed9459248a09f4a468fdd29221744091818503ee05a4265803f25160db2279c36326450c462278389291a0c4208dc5a91ad90386159811b09e6038405f4509a5a6535c3538590844718e431d822286230c4401544fb807e42d2188c57106210dbe1b78c4a898b1f842c644bd8b3e043a182c5e9060a14f438e44918dc65082240c5a91b8d11861e2822c88431f9433e43af813211aa122c5a9183507ae3898c12825f16a465541118bd6179c60e410f884200d42f783af025e0ae42f784450c1a1d642f681eb083226a422c887b10fa20bc8c6822f226656e4087811102b200bc2d48a110489014e0298c14884300d4397441d88321b2a097c4210c1a04bc20e80f91c6616cc58a8b2d16120d0c4628885049e2b1221bc5eb0bce371a097c61b025e10dc3e8959f164651b481880c10e0e425c2308ddd197614246dc44618d2e32f43488dba886f520c315412f8a8604ba210cc0f061e1076719812f81f204ba1fdcff514c909e6192842b031651b427e8278878b016433c8216875f219c189429387b607043be83af0d521642079c5a917a100d601a80f319ad00d601a80f31a1101be53f8d771af201bc64b403581e60f1401a861b0f9e0cf439081dd0f060a4c419912c85271dd43624035878a03cc53f80350bda368c6bb403596ea0a4c01a95a0852740c4a368293291e56821e2c0f3160d0d066da8b9481e70d04662834101e610841fd8437083a345c1e2859f16c910de1fd80f308420d0421b43fb86820fea21bc4b316c510861a085b315dd0f1621c83ed190e0f14694441d82722d8a1f6c5251d521a8c0c185cb07d90fee20c860b078f139c69443c58c161c4c3738730868317bc1a080f286df0f5c44f43418682186c3e78389067a08fc0ee87830e420dbc390878316de38e4896436f8eea44b43898b94868310641c4833d0c16139c0ee83078f060c1c000433d889a0c941ed8d7c86431e0c00087770eea3542183c7750d8508fe8bd946d01ce037411f41dd860e063418381bb013207e2079c0f3198a03cc0ee85a914e9077607981dd04821464a418c7f04262d720eec0f3055233b2079c0f314f203cc190861b03ba2d8c189803510ce37f4a4b928b00c1077612081dc864303cc19085eb1a550c861678d2a863b167c01542c98a8a2e52079c31301e6186c16485590db90b2630086ff091d08d620b8b5281e703cc11a42939bde48da11aca97087217ac1e28a8e81e70e24149917b0b8e3f74215946d0316186c94a83ff0f960c34433803501e6038c16c8783040e0dbc0008235203e565c97f857d20f90a4e120843916b6116443e918d05260aa62f582ce852732c4a498b968483167c43342138bda10f489b41dd8bda44e464341c7831651b485c80f301c6171c10382352a8207da0d6d43d100d069e04c81f50cfd006e6ba801b1a4d05b621d8fdb10f621f4417822f090208b2059c43b011f17e4af0401b897a006c18580310f9a4da200dc01b02da0f1c1e4808f02422b1caa7408f8792023c05984b315ce2cbc0d68ad4816702cc640946916ad02ce05983c9034e06b621c8fdb269621f20d3c227034e334a059ccbf19f202cc342416d87ce) (ReplayFast.packedGroup 6 0x9cca0787750ae21e0c19682b91e5a0aaa15cc7c90e161ca489742ab843a0c4c862818322d617fc3ce85710c2e0cb4104873301c60aa627b82958bc6159c3a09514850f00a46e84285805223b2139c02911da57740bf425f80522a4a12ec0292a15091637286e31929090621c94d1244908a63088f3e843b577410e821f8b322fc210ec17f0362533c2cc8cd8836316646bf417f8b322a020b7c0291ae904ee3ce81c5021d003e121800e806b1e7444d4029871200a401a8240826338e43df410f88520f6c01f81f1064a39aca2c825e81e711742c940eda4aa4fb410f407780161d1a029c1b3267500d6014830b00a600d403b85ef0b3e043c68484190c1a0f1a03bc0350892167c03b80530c361f3c01484490bda03cc0cd8849050e03ae4198cd680ef014c20f860d03b604cc39c83cb00ee21ec43e8863231a03b201ac053005203ac2f784bd006a2f8c20e8bd681d703ac21a859f087a111c673948d179503ae2cf85a91ae20f2cac1887b228a03aa08dc1bb03f103ae029860b0f8a38e407580fe81e727940988d7880ef183421d807681db451441785ed0406107c2c995d7048602bc017816f0276003a03bc3cb2b25014e014817f07da38cca0d913d00a601dc3ca860d1a12046c2bb8d7880ef2f5c5fb8bf90e122fb2029c17f00523aa42f2913d283638cc02980771a5210ec6e982451b8901de03b84150a7610ec6d782451b4d01de3068d2b0452345a029c17f005203b4217821d02d63aa42f2941b1c660fb40298be313ea309a029c0291d52179489e941b061638cc1f681b100ee03cc21c8052836317bc5f2883f17b105fe5ba8b9504ba05fc1398b5c82ff06c412e860b02fe0d0a0d8c1b1170509ce14a8b9680ef302c42d807684bb0c2c01441f187b607c20e3ce33038d084e9dd84668007000c16841819c660602105cdf90679071610681c4809b082c02642078bde3322087c32d021d07ae106864083731a9438c41b1abb600a201ac30b006904c693c8392825f139481784ec8253099c8ad8022822b1a6c36084ec822320bc102844929b60aac43840ff83d62f3a06bd4ed03fa057c0ec402980520ae2037c6ed026100a608880d700de183401485e9022a06e407f41158052081a07fc61f0a7a29c206bc06f005203fc0d8406f84ba00a606b81110bd201bc08a8029025e10ec3068128825f20ec53c40d78052035c0888115025e389444188a5060904be2f4828514b9045608880ff022a3ca42f484170a76374a08ac0ff0222035c0148bdb182a1eec484888513322ec2069c88501a503fe07f81110bd204540378029042604bc13985a9055214dc6c742a98876183423242738b5216c4689421381fe045403780d70ea204be862916b065e024c25889dd0932147427441118052035c0378111180a04bc2d489651b6d04be2d48d18822b00a430d859f02221f2c38590a10d6216a46ea411180de084c07f406f825e182c088806f022a04bc30582730f2a151430f85e71ae109ce0978d77022a04bc07f861b0f9e516c36d8545117e1fa40dbd421189506c601481b112ca32c20d8cc8b08be3232097c12f055206c408a8a3d10f620bc899819d005203fc8a2860d082e3cfc21d822f020e570c3b7887d10ba21a4440885512821c3430185a90f22371c6918ce505f610cc8cd86ef18cd05e6a24887a822b1c94088c2b901fe148c1fc841312be060cac3948101de0444306843b02f204540db8107274905e629183f90826257c0c19587290203bc21d860d086e06dc0838178836f0b0429a85ba822303fc4af816b2902035c0148111036e2ee44fa8bc8836f035c07f94810222148c1fc895f0306561c0778273182a00a46068bdb0eb606dc907427381ae1be40e782c10a6a2ff460a85a704e6306a160d1a108d60552139c273176509f60af819884e71ae42104179ab6608ba094c37d08c903fe0bc80ff0c162dd464b8d7704e629fa07fc17901ae04a407f8561005229c42b0843b27fe21f4547956314f103fe2f6802907f62f6c30580ff0c3d04a652b812916a60b2420b87632bf509e6a128d7284bb035c5e0417982f20ae2103c029190d06e621d855c82f304bc0d88759037216a420c85ed0876183451e887b10fa26a4417918d02f205bc899822f04320c3c09982e71422003a0dcc0290b52348a0dbc439179d06c606b872e8253035c59c40ff917a4634aa182ed1785035e0dc8035036206dc06b8ce51b8e111c18f94731a9e23f4a4c9145284a00aa06bc0d7037200d40d881b7218a45ac0b580c101fe00aca4c8cab1ae233940948d4e837306dc502831c8363081c01a81b10c361f2c014870b037106c606b81b703620bcca4782538b3200aa103c1b7140a165c01541b181ae06dc1898027ab0e009c0d885cf040d009e22784cb046e060c01385d1079906e63ab90a0836f06dc06b81392b4106de06b81b7006a04e425981b919ca094cac884392bba01dc6ea41b9837210e42f380d7036e00d409c82530b2e01dc6e6425381ae12cc109c0290c360ba20dcc0d7036e04e42cb8ce682530a9c20a83b70582141c094887d0e92217441c41b78ca23ccc09085c70ba606dc0d8825d06620c8c01140d78eb216a406b8d71042632aa06bc5a901ae2a3a072d5dd16c5035e072949901ae16a46e080ff9ae2577401a40e58eb2035c2d480e51ae2)) (q (ReplayFast.packedGroup 6 0x335ca07821d121e453c50b8ced0bfa24dc2d18cde88cb168c6734461a7f23392117c2030dc608ba22fc0310e0e1f341e6909685870c94161943e88bb1474381444783e239aa09acf5f1f7604d47f0444396a21b945c6443790ea2efc3728c0a886b225c604442b96b221dc5c543f1912a002c764438187e2097a145c28b1e150da6061825e845f109c1c088d9290e23f4017882f048608b4323822e868f0d1c2cc8368834f07cc0d34421883650c220fd083071a107c81d438d8516412c944866d0ce2424c83584ff1d5a2234455838c883f19cc944904b051e416c9cd81e91ff1107626f86a086fb130444388ad06f9104e2bc9072805300a45e944058052557a046c029011900c60148030877b00a41de4015805200521b0c02906c10fee014854a812300a404843f1805254b21e6c0291b7d0f1e01492fa876300a49c74393805233ea1c6c0290a8d0e260148daa86fb00a42db4369805236621acc0291b650d460148c18869b00a467843478052367a1a1c029167d0d060148bf4867b00a46b7433580522a9a198c02917890c8e0148cae863f00a464d431d805230b2186c02917690c160148c5085f700a463d42f380522d32176c02918c50ba60148dce85a300a45c942cf8052370a164c02919b50b060148b1c857300a461242ab80523692154c3e50f1e1e147f9406580ca4b9a14ac5ff22f6062a140c615074d09ce3cf87a102b909867ab84cd20ad091e2ff90b8847b00a400d8d830052091c6a180311a1a2de4221823c848f00a40188d0d16f237e466d8447047b00a4aa28d88845333849fc8c04843f4f8c24e919f29da07e210ed4c50ef6333a103cc6d011237120b6c5fb0929006e014816d003600c46988ba12a96376a00dc16d0036503c9fc821d07961c84103421d8c3a08a200dc16d003634945c88c0f0796379c43d821d1bce220442a887b039205f46a8882f29b6041ca94819d082e184c3df870d0ede0aec8cd826d1b9639cc2b486de843b451471c9154838f154c1d8893682db0cd400d41318bf62d2a00dc131038e006c014843d2bba05b46ed8cbd043a503c9fc8d5f069233da10ecc21068e08720b6d5dd087a144c5c8401b8052006c09881c7087a08f45b28d3502da2f7ca0793f9043d05b64e28c890266184c0b68246847b1f241308d2b083210f4a12890f040615bc48a8835229e4634307877503b601741c094d3047a1b6c1398f411a3109ce5ec8bb90aa20a0476f4261887a5094487914f16d2106c8dd947b16c10906014801a847b109c2fc843d0481071e09881c7047909062308ee4847b34ec699805d1a5d08761858cf6838f57746e54131838e04c410e421f843e340a10ec029006217f410e823d04822f7c369861309ce091e1858cc6848300a401885fd043a08f41858b63198a106430784e6847b2d9c6998be30eea05f41ea8c3e843b10f4a07830b126e0874114cd031a66087e1a48cc6843b168c6884131843a10541e595dd181e184c1858130843b00a418580310e42503c1e595dd040f38e4103843d1aa20d2467342078f061b0c1ef90f0838f321caee8cac837306e45ee875317c906e63aa880a836306c473f90eb0f22449a0d8c7490f1239fc3cb90ec83231b9c5f6418b80c20c5a0bfc51f277504a60148c6a81eb00a46c940c5818a31d43aa8c3a818b1d4c3ab8c4080c3009c03085ff002600ac30a947680c3004c0158027032210bc2ff86a3227a44ec92f86151db21ccc3ce8011002600ac104855709ee277424c8097037213a42ba8246804f00a4476825e8027009c0099485057200a43e34027a906004e0308013227a0314013817f01ea2ee420b916107aa2eaa07ac013227a01840bf9447122e221451e824f185101860bf8d08802705fc009818b00c205fc07a81288317004c0bf80c5085e0ab410981298aae348c68b8d290fda3442030c707190a1f2484b4013862e062c2ff80c50ae2082421782ad00261f2431485d500c21e0c923812880273b840c581910962004c04b869b0a3613b2009d13b01c61ccc27b879d0322004c2ff85710412188414a41a98c2e08f2094c19122761a8c0718013025105fe3ba857108ee57740bf87a30e161f2439490a082ff577418b818b281e17fc0bf81b1043e10bc89e85991b0235b4626853f0eea511c1e78260831708a4aee816e818b08740c59485198a062ca42821d018a503c0e381a9083601748b083c11a01071e189821d03165214695818b0322031430b913b01c6541c2028013227a15c42ff948504121ccc15441a9831608740e340c58352062ca42821d018a2f6a0e3d4851a1106a60c59485043a29e20c5c029043a062c10380c314ed062e10e818b03520904155816f08360c340e38273076a11a215cc0290b322a62155c0291a0a553c686841b08d10906014821d048208a60148d26835300a47ee85c722f6349a0c5c21d031616640d4418b8052087415582290856062c1ed8f811cd60b043a4821d0452111c2f882b92a7e353215cc21d2b760ae2155c029048200a453d80c517c106a601482c900520aac0d482418482030e01480c28483520c54d41a9805229ec6828be12a9e1de40d48240859308a4160c0c300522a62114c0291a1a00a420d8a7b04522f8215cc02919362a0c68682a70ea61eb2155c0291b12520c68642738052354a10ed5dd043a) (ReplayFast.packedGroup 6 0xc2c3908615009e04a406f942300fe025407f8e39034a3d340f6900c80ff001403f4095a0b607b47b04091868e013c6f9812f249e10c419b86771049013e097862d01be508c002830b026603a40a38041009e0d1c1f288891ce2024430a8721249e080421880950f5e056c82c4095a6aa0cda048ce7107ca20c402086270c5e024424282910c72025414141dd8b924c020e3d43913ad056e82a90571fb2414c03183fa809f013c21480e9029a04bc23281470fbe0d1c3eb836d06d64764193826e809f03a4002834707c64ee43eb804e81d304a409780df03ae0c2c002815b068e0f8c9dc80e9009e055413f923482b70f940eb40f187ae312a074c0f101d20b6491a804f8852013a097c5510aa6054c06f8005090a012c0eb815b07c904a608c814b0aa2154c48682390802084a08cc6170451045e17590e881bf00141a3801481af465c3e44091832a0aa2031c72d0e4e420a02ec6130fdd00a619981e903be3d32002c09100c610a402e8029000a154c2328117061617f478b925f0e42035c76c82d305c21a6c3c340d79e2e154c0aa812f04fe122c91a888e812300a40028553249d018e02e80292846001408b834f00c60f7c06b81fe80c70c2c08b80050052508c1a7855300c6493c2188f17012207e4a7694951db2012c985823081233c5c2188553037a037c118949500120abc9dc848b0dfa0b92031c0050052171c1aa405d8052071c002402984820c2c01481dd041500a6018830b02520174164839300520d3202ec30b025200c402e834106a20ae4014c029001901760948031088a05bc14382cf001b17c40314005812200146b485ad1afd001602e830b022e0244174820702b6001408c800d093a1b1c255825c82330b04185811701220ba410380051b5a215c08c83b88583001404882e928460faa103c16d0581001602e809105d2508c08b830b0266077430a94451b5a056c00282070b5a2e02103c13303ba1854a228dad000a215c08c8c0108e21c8407f86c70b9a441a08cc41908b221ec43e882f231a1dac0b5915f03f100160ed8c73183633cc51d8b9d040a001202ec30b01220ba4a11801b00ba34a45ca8857040d024608c80310121046608c83670676173418581190676102c363872101fe1f24892440b86760c2c08b811905820d9c218872101fe1b1c35a839d220e120cad183498cf60cda19dc34906ce0cec29c85c486931c4c19d83490616508c0998c3516ba0f5412b433b8616045c08c82c106760eb63898ce086770c2c08b83670e423d8426684c906750e7626084c31f350d261858cd710660d9c185811702320b041a48c4b0d720cea1b3c119022e0c2c5fe8d630876059c30987c513b6245c0ce888507590b062a880f1232610e40aa827f2871031e62d8c47175a2d1c6198611018d09761608da0841700c43e8820b0f061014390825d22590d1e78b947a825f04bc0aa42b188621bdc3244231a45a39ba10fc39d118106be20582b081231b1c048411787da054c23485fd24be06bc08b801b043d045e1a383ed08d217f423b843102a6051c0a6809f0132024c185822908ca17442eb87df075e045c118959d03660d9c2288002868f0fb40a3814d02a60d1c23287de843f0fb423485fd013e1b1c0a981af013e497c235821f0a5111de0a9922c803b50e42429171003911ae6b285991acd11a61f68153249d119e2e5934688cb172c99a44618e3e497a21cc5fb2a6e51121f6c09f0d8e00c404f80918fa202448484347875e25bc04c8093022e054c04f81a70d8e17242e8862700621f441a38091233e4474257911887d70b045d143bf869e01721dcc2c1183d0e2620c8388876f106421d8389a28250921aac55304510b2ea4087c8858316646e2423da90a087607c8014832f10f44d9411da2c22a42046c565032d01f6120803102320c6c03e808d06161f341dc80f905a20a1c2fc816f05820c8c09483d30ae501f603e8721023901f603e811d8062029e3e6909c80fb0c2c79986510b0e174c2e3919d00621f3408c831b234e01f40339187014e010401d85310aaa0e24518407d9e6619442c380310f9a0c6c8c383551cf257c429a855501f20bfc03e82fb05e623a418e411986360874018823d140a06eca4782cb0f9a0234390811d023215941d780231f4a1d1c261910c847b0c6c10e80310f9a0edc11e83ed09660ee61e687070aaa0e2488f43b7843a00c43e6820b076d0e2629c8388876f02443c1825d0d8e44a210ec31b006a0874389800d00ba127430b822927f21c84363911502a612dc7cd43498a7235aa18dcd63069203d401a843906350d266b180f5089a24340839499006a36443078f4507d6139a18dc3491a8908a631692490c4d0176a4782cb0b92017210ed40f006a1ad435b8c47188604e621c834880bb052c916403588c204e49fc8ae1006a08749fc805d0452526421e8ccf077e3c345ae403580ba08a4a4c813927f2063c01a8ccf19da0ee46624035831e17fc30b879d2902542401a916b0e5607aa114d3f919cd017610e805d043a0c6c09c93f915c24fe4113822919da52047908b5c863704e427c859b002908769fc8cd682734fe430b81390bf615441d3925f08ca337a09cc139044e08a209cd40f27f2333c9fc846119ae0874673813903ba2d7466283b7063650d467685fd126e16b466f421da7f2)))) (q (q (q (ReplayFast.packedGroup 6 0x5024087400d801a358a012c2f5233500366ca843d0106009400680af16fe106422c887d231a03d42fd816103360734916400d98ae10f46cb800d1b1d009601f8a87004a2dfc041913d007e0c5a012cc57087a080c20c845910f621f44179145048646345fe8613299e032c910822d22aa04243878d8f1c7617cc0448ca12b72085c68880c902b200941c18110810710f40b9808316fe106409e408382e6055c62b803f087a03d414a801522fe0f4c042887b110220bc8a2885501062fec30994cf0156551c1168e4f22aa33746a28107033a1dbc386919b04da1adc150408398ae05cc07a803f052a00548bf88810fd2203404280a90bfe055c21e80830a7e04bc0a0843301821b1c11286b728421ea42828f8482e7055c62b803f01ea2a145308a8907aa01545bf829502cf16bc00a4157807e2a1c01f80f502ce055c5bf4167862a01c418b4161807e2a1c6508e3b1b1d03de3ba802a8197184c2738cde815f00fc06580f4807f00fc0018ca0807f10f407a93ff10f64514a12803f0bf6154492f8d90807f365401f83ef1b1900fe21e80f727fe21ec8a280f516fe02bc11e942501ea2c3c01f8d9081ef03d40b08b7e815f2dfc05780f682c3508c65040af81ea02bc30a916b02a2101a057c0f52846365418d8161015e2ef20b0c417054a364207bc7c916fe05840ed80f71b2d05866ca82770d7e424435b8c5681ef10f407b95951b1d03de1eb83d5157d00fe2ff818b02264fec66a87c8804b0f546a28e3f230a08245bf81611bce21ec01286db085200fc2259409021e0ab40b3801501ee008c13d955682cf351471f918504122dfc2259409021e3c3418586c71512366c054864282c3351471f918504122dfc2259409021e0ab44218aab07a63c345ff4157887a1064108813d88b221f48c68b7f27d63632098c53f027902be85f8ca280d3106c21e845710f645148aa8613105e4884431887d229e4634aca950d0bf2534c8bb85131c3219843a5802f02fa01a40d0819f015e1dcc366869e81a303444498a6281d71414075410b8ba618a2041c10b08760fcc155843b0266528c5bf8285052a00541eb83e710f620bca94853f07ae0f9c44087e90d5e203443d9145105e10eca518b7f033e04c40428083132e184ca6d945122aa1c3c3b88811034504c629f926e821704cc21d94a316fe0a5400a83d707ce21ec41791450a7e0fcc2ab8d9713e2184ca6d952928a24554219847b0216363a097cc0307e62fea094c57920f10186a42806082170424085819f0e221c3c3b8847520c9049e9fc812180ae0ba2075c28d04b20b1441e88db03a103a601887ca81bf06640fc40ab8c2602aa02dc361067901661b48211031e016c02c40db8836109418f40c787b60902053c093034d026e31e960e812b09cc42840918bfa00c2045c08b012230c463240918dca1b8c615408b9b5a30bc3768c7c80ff0bec18e82f311960bb203ec0570571018e24195a31da501762b5837c80b3087419a405780060c3c02b80030645015e02b816f00b217e421e95e080b30aec168844f024208cc22f807d0966257c07c809b2475015e0188286809f109c02e804e80ab170412b404f8c2608ba019c6c10d361b1a002c0050992131c2578f8c800b0bc426684b7221d000e18580030062101439080a6800700cc002830b01be000c07f80eb07ae0f9c43d882f2b9e10fc71c40338616037c00185530b6a059a002c30b000a037c001811902a6052c2a9890d02ce1b1c075844d07c60f5c130402d875a36b2001c04f01be0c2c39080030ba6185c02a803300ae3d8402c8dad00c6420c2a9802d03da358c66e85c117f5018e02780030ba6015c02c8dad00aa00cc185872101be185430b8f6128460aec0998535097e01fc81d82d905b6055484980632116107c81784e5018d01fe25f85e1071a0a64845405980aa0c2c3908059210613fc280909305c23ef202cc0df0006185430b803300aa175c2ea830b0e4200140a88fbd02b6025428281d3071e424c1ca91dc80af1544098403380aa000c2e9830b0e420aec0a681470fbe015c252826f02ae051c0a681530266420c7de8fe301d200cc28080af2032036c02c87f90ffa18cc3344057809e000c2e981530262053402a861506161c848cf90831f7a41dc28084a71b1901561858721009e41aa016c6c70739000e1858721009e037c835807f0122000c84181530129000e82d8e9706160aec09980e91ec212fc016904b26e65184039839f074647ac83b800324ae015c904903a805b00b415d8055051e022c90487f3207646d416c82db1f7a177c84940e9826605340a380671f7a3f8c0198501015e036c3fc87fd23ee2234967908b207247ac074409180fe013c185872120d6037c00282bb026604a48418127029a051c7848fbd1fc6412c0198501015e036c3fc87fd23ee2234967908b20720242093c30b0e42001406f804f00fe04a48418e991d2e41ac7b083e507c64c1c1c783952096049c16e805520760a2c7de41298e42054c2a98f6103d23fe41f283e30d8e0d7c10f40e9a096024683b84a7243d01fe185872101be08a40a9815a809f04bc114804f009604bc09480df2846001418585d50bae1854390809100fe0ed40b080e902b603fc71c84491c4e20bc43d83e701d5056e7b081e3203103a600281d302e60e54972407f8122) (ReplayFast.packedGroup 6 0x1fe1358579022d01f67ab81e32019016e85f817680b317fc00993fb005500fe225803e80af000c00f805700b2016c20c820305ce04cc21e807d2b522c6443d887d0be620bc121918d0432571ca94831129b501f6001801f024e015c557805b8006007c093805700b2088c216879d064a381c43d887d105e45148c6951d181a54a4a6d8e4f22aa0674083876f0e1a070c01284f102ba17740ea80b080b32b4420c843d08b221f48c6951d1955015e216879d0bf6154419283db03be07c40f493c51cf214ac29687af08cd00c61a7801f8482015c02c83db030205bc00f803100060f3438387d100fe0f548774059859e007c0b34057803e0904001808f00fa036c02b833d063e0d0437687bb024e2414164885f054e0b3402d823f00b1015e047805702420ef202bc003003e023c03e82cf0be20ba403e803100ae10dc1e3842080fb00c403e82e8811f007c01880030e0e0f34167808f1af20c1417487d10ea61adc89595232245023e001801f00620a1c11380310762062a00fc031050e0ba405780570062000c047834106620d0c8b4890901a6007a047c003015e0b3c2f8816f087657840478b52815f03e4120401f863a0bec182830d01660bca007c0af03e607d400f800f11f205240b4946a801f007c06e800f03e607d41da81db029e3fdc80a8159029e01ec05c8bf11766093c440887f10aa1f9c0b982a305420b9c02f80bb047206aa05dc05f02b220744108817109a383c3cd838711c502e62b6856b211a196c83340a78e3e4fea00fc09d015e007c0d48172803f007c057861503e607d4053800f01ba027c14080970452135c2c6856504ce176429a82730ae202741da81db00f602e474380bb01822fbc21e80bd14c624b452940bd8fd60f9a05dc57105020a6405f81070176297c59a80cf17d902ee09f8a64817303440808298803f027c00f80f70001007e057801f281e1e0a00fc27f003e1e0a010c20f041a099a00fc09f0056003c05781f307b6007c05d80210c5217f405e4021815e007c05d802101ba0e5c1ed81f3013e00ac1379315012e02740fa85d10baa081c8bc809b04ce09a494280c7245202e4923831705be03aa00fc39707224c5404f8097015e07cc0fa84dd03c207741038267249e45e406380b9003e0c5a05dc0dd015e138c310862322f202ea075c1290af240647d5900b201e03ac80b4129a0c63ed4822907501d641da063d34102e502ee1ed809f0056003c0f980bb017b06e438580c681770e5c1c89315013e02eca328173038a0c5a05dc79d013e07cc0fa820704ce083c2f180bb017a0c2400f831281bb02bc0f986c7013e136427081dd08da00ac2a4809b2551031e094901a801f0a3c020800f1c9a088499f81f3001e0374147919f1c9a08840158549044e46540b9800f01ba0a3c020917901361e0c24383970442031a06bc0d7062d0a3e147800f0d8d0a3e06e800f233e0a2a06ec00f015e18540f981f5049a04f49fd80dd00823934110851f24da143c24496070ac618e418b828f0f9103760f980af001e09340a980af0c2a003c363828b27ee249c0f9824d1bf604f49fd85570d9e1f248f780dc85170a2c839821f20cd0a667d48fb900ba3eca147c4310da243d2145c22f04ba418a141d3fb027b172438f93f708d9003e053813d16ea027c007843b005618441da83e710f620bc8a291c10af6514209ec283013e003c09e802a850735dc04f800f005607cc3ba800104fe026c954853304dd09fe26b84d309b218c209ec3b513bd003e05380af03e60ed4007813d087e135c2c8876f16ea4594727413d850201ec09e843f0a6a135c2c8876f1ad6033c87c8e4e84ef1854316862909ae3fa209ec6151bce21ec8a28e691c9e07743b78276801f027c53f809f151e10ec04f83b504fe1064229887d231a029c2f981730432085c173802f02e210ec229887b105e0814a6d800f027909fe04f80a714ad09ee29f849084e7185493684d304e509de26b859084e707742c6424d8c2a077468f84608217172c08542378df20afa110c0af0126026404f81f303ea51142e881c7049a081eace933b07bd071e0e38206829f082c07a8bb681bb465c18b40a7815e0a540fa85ff04420fdc480814f01ba0774053416983ea07cc05781490c2e08dc2278def11f1052630b823707fe23e404c8149099e07740b4426f88264052063c309055a0c5a057c027018e02bc1f6825e84c3129435e400d8986003212ec4c10019095e2d6800c8493132400642398b460032119c4b9001908c625b800c845f12d40064225895e003210fc4a900190876266800c8427131c006420b8d7600320d7c40d035d081e2a8843883d30f6c2234091812246e20efc3db0585021e001808683a3024412441cd8ce2107201ac03500ad06b604895c4834f08140d641a5884e0f120d1c44b05dd0686003837a833f12ec006418b81b60f1c407818a831f44f400a418b85d2285c1e6868d06b1023e047832282e70c3c001831482c313a4002854d1be5055e21b8434827b184c431841914ad04be0ff81d700290446006858b234a12aa087c5dd0bb24adc2c083b281eb1ad400640338066032e1bf84ed0019032600686c706fd030e9258349090d024604885fd06d102be06183de81530dbc1ec83d507862bda002c4eb000a0032044c4ab0019020e2da800c807f)) (q (ReplayFast.packedGroup 6 0x5cc023801b0092014c03691cd009501b6044924b0191014e0b9801f00de01b42508089090e19ec029406d8896012c044848700ea030a025d40b26664f8c8cd40498896001c24e80891cda1d1c025812f073201cc064804900d901ce33b94bf056901b611c8c9880930124036820b04a2430c1188f6a80db314c3738c48808f07040fc8047000e012c04491cd23a24c643be919a808f07040fc844b0fb202248e6819929da0ca40b191d08033008c008800300da053406580470206006403981c101bd01ce03680110006008c0a680cb008e040c05a80052ba605140b9844b26a646fc184406d82e6008c0368155013e024c72680b1093a0a2a036c0230022007c0018107028e0bf4065800500da1d1c245843f022101b60018023019639b4002801f002200d40ce81c10036023c03994970f5603ec06a806f021617f4313860700da08ac41a89150abd008e008802300ee000cae9814d028a007c0b9844b0d8e022c21f949481171b1c2688671008e1fdc9449341020501de00f802302e61b1c04f8155023e10fca4a873d004605cc00886c7013e055408f8107006a006ca4a8747033a01b45f7822b106a245413c406d889230342cc8bf280474fa400f40118022008c8b58051803e4fa492740238046007c0a8814509fa07e419785a102e6117492740118046007c00885530226032c002805101ce018e245923500a7026c46040518226055448092ff03121cda008c01f0bfe08242df80cb011205440a591cd27ca05cc1fb83f507f20ff418493192666004430a810f0945008e00f8147029a054c04c809327ca0244232802307f202fa024cd290dce341a005c009002a002c0498153029a051c00f800303ba119402483af030a014a024c3db064a02fc15f840107f24dc40f788f28017005400483db003e08f40fe812f033a07040de800b009246fc47d8185031a05ac0018005164a1a7415b81d1018a02bc39e94948093007c2a9927127c603aa005c3db03fa06f40978185031a06cc0e0817308961be415991e522f20c22004c01f00da002411e83de80130024018801f001617f403683df0d8e10b4031828b00160054004801f00da0f7c2fe817324be052c0a88153000601440fc835f035a1eac02486c711810146969801507be10b403182e70d8e06fc8e886830f5606b4086835d01f204fc41480db1dce01443f987f123ae211412c82752059002e00f80090c2a002c1144045a3a218e4241400b803e000c0a980090f921b1c38393fb0b92002c0228f530116425a022ce790279002e30a92d3008a11b2004c06d002a002c004815300ee045423e86c70f92037606e823120f903260648f5f046641d208ac00300121c1c0a983df0d8e0434045828b09424f8c7b48f5280ef0054036800b003e00d408a83df085a01dc061411580060054036800b0012054c07593e3093607e43d5816f07bd03267cc82312225002601a800f00121214064400b80da007c00a80030aa6027c0058639022a023c2724115801618e400f8553013e000c338808f0009002e01a801f0aa6027c004848b022900260048007001607e40c283de822318e4047d1c325fe023a086c10d1f0e09747cc410d801a087488240af8fb202ba085cbbb03222fda076d4631f59031601a800300de055c0ae81590876116443d887d105e4634aba822c815f02bc7c7821f1f0d02be006823121f902460c1890080eb0fe48ce830880db0054048806d013e1b1c049849d1c9a0a2a039cc4f0b323132036c01503fa024401a812f02be07640398075015e1e0c03640af803e000c2ff823d01da02bc36385bf000a2c5c0a8916b0e0e1c2c04580c50232442a057c01f0aa61394258924e80db007c0fe8035025e057c0ec807500da000c08681550aa61b1c07580af025d024600f80150c2a05cc04880b10aa6054c0a8814b03fa06fc0da816d00120acc11b85d9021613d4022812706120fd43e480c3022205a20b6c1b5037e04bc363861500461f64088816d23a2525c0d8416d8d8e02ea088c7e30b0616240884091802a05cc00f896f0122051c0a68153075e119415f409192de05cc00f8615000607f409781bf031a061437c80b10aa6054493882bf0bb2042c27a8045024e0a6c3e480910ec2044497781698d8e031a093c3030b1e079c38d40b1887e007a057cdf3036100d60b48181002a02c401a8dad015e526409386f3000605b46bb4181815e0efc00f416d84763c3c65b40af815e00d400f861702964544226830682d305b400f40b1806a2e5400f80b1266100d605780350e26007c0a5855311f2049c390815302d105be1af81ac82d33d841189077272e0874845415d88562d4c373844280df000c6bc8245193a1b940378dac82b3106411a414f845e3d6a0a4c149220609247c44149833e00347cb40f981f23d7209ed06f001a3d92094c12903820f6c09e81fc827f3ecc12e8fb88267171c2e4922f0b1504a600f83688243007c12f411984ba087c8894117855a112c8c2882a80d30f5c03441019f3e09747c440f984ba3d62075c6c7011103767cf822f1f21036e0068231043a3fac8e98fec81a7003c01d945c81a31e243c8905c818f00043c88f428027004c01540bda19e3efa05dc28b0096098a05cc007091102ce1ca83568163007c2ff861702a2052c77840af8232007a047d5d302a9) (ReplayFast.packedGroup 6 0x43ec87090270cd600e402f90d30a1253741d282b32612043e3cb911680bf0a2402f8379021e4d8c138868f05ce1c8488a410f908e475c12d9393065a1da488b40df81b6135c06b85630b2201d404880f1001e002408781130f324084866828d0f26439c90388ff0222438c06990e5070a1c9c06f411389ae035c2b180f1001e0dcc3cc81118cbe437481090cd00720a349348793108e439c8eb93cb0ed1043e26b801904ce035c2b185db0b220084007850929ba0e9415993090f32042a081c4d709c2003c85940f1820603c2085c79321cd03c600480f1001e414a081c1cd00123984078c04100d6253a077c5910d3203b603a84c481d305647d640e79ad629fc29f8d76805f00bc44c40e1887a0fcc54b40df952a36b462994a3169d009e00483168033006401340db84ee009a06bc46d004d03560b0802681a70a5401340cb8502009a064c24d004d031643c802681870eec01340bf8226009a05ac1dd004d02c61148026815f4fec01340a9848e009a053c139004d028e38080268087010c013409f8882009a04cc43f004d024e19b802681230e9c013408f943e009a046d607004d022e92f80268113503c013407f91f2009a03ed331004d01de916802680eb185401340738c2e009a038c54d004d01be314802680db189c01340638c4a009a030c623004d0166310802680af17fc01340538bfa009a027c5fb004d012e838821320e50126112822f20fd00463ba8010808f18e424440038852000c3b281ac806715040194031804e508c030818f004e508c030803107c2012403880470f82012c1a291c8808f011c3e4404b8d2a07b40f28f508093009c018942300c210bc024804b2a0601ac013942300c200c41ee802b008e44f400a85490ede013c028d00d0af2414a027c33907a60f24a3e8c408097009c0188049284601842ff8615009600f4046858d0146497a025c027085e50aa024c0272846018421780710bfe3cc4a7e40478062011c01380710092009c327942300c2499c050806b024a11b2024c0270c9e508c03083e107a201c4050806b0056074c3c1807e808f009ca11806100620f841e88087002a1e7403885ff008e185439981eb2a11011e013942300c2074c03e40318062527c013803128460184217879d0412045c8628030807713a40444033a276009a018d13d004e508c03080150f921152013c285024100662b2846c800b00240028557004e002400c80d6804f002400281c1004e156c02c93fb014e07e40fe813302521df4a7691d0804f00140e082830ab5008e10e800d22110016002801d8c5a00c2002c01d00461b1c00240238f9e0704126401d8382007400787da803b070400e84610f9d007671f81c10b0a15fc36380cb003a07e43ec85150a2e464c3e7401d803a3c6c10e8e00803b09241098e04803300643e48009004e0a5430a8019038217f43d787b10c4e155c019801d004600eca4b849f08d90076020801c8077159400480230d9e00ec0cc80d2806707040fc838b0d8e4e74a76949723a20222011c0271c7e07041c580231c81009e00c80e9004d006600c803180120e0200cc03107b600643854031a56207041414023838218541ed87db0b1a17642c8828305260d8c90381f107b61c84a6e801f875210043e486d903a9006e224804e803317f49fd40118c1e10f48a0945080174adca0540098046002c0048011029a007c2a9804a80230044005c00b00623702008c01f0aa600440048051290215d425880328013006400d80310016002410d8b90803300c400c4011803e154c0088003019639e40028031237e3d4a008c01f0aa6032c00880491122011c01880ef00c5012600f8049009745ac92740498022011e018800b1ae600c400580091722086c6e040358b5e35c2018c0310047020c004401b80120f640084019801635ca008c0f10011002e0048e47006a2fbc85f8009803e002c00880088017002c582801b0006056400c800b154a002cad4887d231a2c64aa18aee803700d40058aae803300d40058aaf003e00242a885fb0c4e002c582800b003e1124004855100321b6ca1d80c100060564552845910fa4634adc85f3163100660058aa50016002400c8173160a015c05491cb02f900660018c9f0016006421d845910fa453ca698b2080332c14005c01f0012002c11e801f0aa2511400d80230032181c2fd925f0006493c0d6838b033a011c0ac843b01d9011e6b985991ae1006e00d801f0aa2008c63780cb0cda00ca00dc023003605ca011c01f0aa211942fd814d013e026429594392325006e00f85512326055495994450bae17542fd925f006a038408f8301030a07e41f8842d249d006601a801f0aa230342fd925f0b32303a005c01f001217ec2a8925f0016027c0d081730032257c07781830df2073a00cc1730016007c2a88465249e006400d847f0df64d3a00cc09f003e17ec2a8925f034251142eb85d50c5a073c8c987b30031006e00f85fb0aa2002c0b9809f24be06840a2801b03fa07e41ef94ed004600148df935323861e2c8cd4023a5524a248fc919a803709941ef827d03fd006617b83010df210443e9816503f100462a882cb0c59002e363801f0016053404c81c68017007c2fd855124be00148e693e31dd207f40b9804b07bd0026001801f002a00240058011004600642a981530296))) (q (q (ReplayFast.packedGroup 6 0x4c5b58179001201d400985d52b5203a420a803f16c501466b8800900ea094a024cd77001201d4023801300560edc5ca40478012012403a802b217e011c0248e4f160a199c48b404980e62fbc0048075005601cca2a812b122d011e004807501ed011626a86c6807b00241894023801237bc023401d83f21d1c0cc40078d8e424400e8007003e008a00ec01d000e076c297402381ea2c7a003c00701760524011803d223a09247cf403d843a084c7cb4023abbe01d4031804f0101001e363800701ba00f40118e3f01bd00f670b821d1e5d001e36380230012407c01e857b00561644046832b02fe001c8e680450f1a3e7a022c21d21923f4486c8665058a0dd201ecfa7043a44a201cc075018500860f7801f8012012404b809d001e007c02080710056026401080c7207a1522010d1c501364aa43cc826e803f002418b801f0012012404e801b008a003c0fd86c9277a031c01080b900721f248f787b121e900e639f93b31be6034c07e80b70f921dfc3ce80530d4a178c02c84e2803f0024024809d0036011400781fb0d9237cc02893bd018e034c05f80b900f638fc01c848d020602b406b80190bb206641a9803d1896007c3be8057087a0c5c87a80c10282203444083e708b21064091401fa5ae4914390801e80a3012400781fb0d924ef4063873f0042025c05c829129ba1a9c95383a1074a014403a81030162044404a40518092003c06381fb0d924ef414886a7001200ac05284d700a209bc14b9284814b498c024404589c240f405a901301ae0114015401b8012006a030c53f019e116c10a40498092123401c919e809302e471f8009009201640308557008200ac363826f0a920a2c05280c9001e07ea064c51128ce178a024c0c90d8e012205fc0730c1205ca05cc00901b602e400e84d7017e00aa06dc0b9001200ac8cf80bfa0fa15e480f40b9807202bc24687fe8093467c024409f809e01b201dc59100761f8c15e406b80d63d74118907280d3027c58d8a191ae6373460780691721027e05c809f155e2c8402d8aa481732c1485f8bee813f0f5c85f91610836305204cd00d00a215ec81c82010c620002045c00914c901f6029866f062d0176004810529c1016e2fc84270c2208143ba84490a42214ca238ee5121e24548c6856f106a0694116404b887a0e22024c0490095015e52a8a5903ee29a202ac0110055006e02a8015003616bc6e2401b80b6017402b853f00aa005400d853500ee42fc548407780a6022a02dc0570a7e015400a853501ce016c21e8f0f151d016e03e8a5680af015400a8057180a039c29a807d00b60b1c6d3405780aa14d400a90bf013200aa02ac5350036039c02980770172015c02d841900ba184c02a8a8d1456453443e8137231a4ae46d340558c261064273853f07de01545398a7107824cf409d8a7c80bb299429f8c0480b7295c29f8b8280af14d400d80e700a601dc05c8dad152a304c4578b948037036c00d80bf0029006e02e80db00ae016c29f8a9714ca006c52b405b81b6374c02b8b95084e2a54171882d1212039c70f8dc480af017404f8c130a6a015c045805a813f017406d853f152e29940738a170812242202ec535013e03c454a80e701b62e549f5918d10fa03bc02e801481e3039c077801501b614fc54b8a57123e21f402ed17f00b903be05f80db81ce36bc06d8c05087603869768da681b7039c6d785352b6e21f406d809f8f92027a06dd14f1b5e2e0c8bb87531b4d02fe07380bf0a7e038205fc0e70a6a02e45ca80bf1aaa02246098a95115e039a05fca950a6a02e45ca93eb231a21f42818dd2817302fc009405d98c2017463640458af241c2005c0090055001e7af8007046241d2003c00708de1b1c0864007800e036c07880ef239a41a4022800b275603ea005d1cd21aa013c74880090492446c288800b212a02e49f1802b0af640a205cce910ae201d42f1858120520e1c0a1884b103e4af43c49005273a4482022c0b920d1001e8348485000e0112078cf231dfa19c412540ef81b63e1c7cc80b98ce202e48e940db9d221aac10e8f871c1200241098f950f263e849ce8f49067e013c288800b239a42547bb80db0ae201d49d585e301f616042498f4e81bf002c35291d1000e1212005c04f0a22002a06dc02b27c615ec7a74047808e0dc205dc0bb1f2208947cb40bb849208c488840a5845e3a12011c0230201003607c821d001a419a035c21d029d010603a80910d8e010401c848d05150106020848922e207340028039091a1f8c62a81b080bf17c43d2405d8a7e29ba01ec00f03f614240f894dc807300f401c8098807b03c4033806b012e0014077828a8073003c01c803d03f601742c49039018d017677b800f013a02ea01cc009014a135c270803920e6076c2b8800f01e207bc3cc90dd21c2017480040398012029427084d7001e07ec01c93bd00be042c870405f8f32043a01cc009014a138426b800f216603c400480a50072044431c80db09ae1644007805f0f324334146879321ce481c87192d7219a1a24810865706e649a48ce884521ca234406f411189ae006413380d70bb6036c2c8800f03f61384010850929ba0acc95681030d021ecc3e4410386c6216206fc72704c1017e00480a509ae1384839403989ae006413380d70ac6176c2c880f109c20084007810301be) (ReplayFast.packedGroup 6 0x5ec343849900ca20140764017801e00c4051803c8027001c017800f0146015402880a700fd003e000801c801b016404140099c8e002a001cb75000300042d2800a8003020c0068001000620140044003800200343ce80530422076c001806309ae035c00c85dd00421d9c007802726b205ca001c017000200ac006821103b600a4009809f02b6000c06a8497032a0d940ea82b1004d000e0038211013e014c03686c9032a0d6c1a581ad004a01bc001802d009a0bf47a98bae802f0004015800d0f3a08440ed8037005200fc04f801f06060bfc17c8079002e01043648357032901062798194803f001c006805300da007c020802500de3012020c15b01761c9c7ae81e3202900fe003872101fe056a01bc07f0003003403b8001004d00963d780bc800701bc0398ca4800300dc0128001001a08440ed800303ae0654218809306ca0272001c00307c9000601b8025001a08440ed86fd007e1ebc00083e507c60e3c3d782db25c60b543ce952f002e02cc1f140018d9203449548000807f0174006403789c2019c012800d00a6076c0368037001e009c03a83e3085a0c9400187af09f500de006805300da076c0338091004a00ac36480c70f621ebc2c1802701720b92012c0250063001c017c5af181900960e580c10b5e00d46a78419168216e4231400d81061f240128419005e00e4006402f804a0f5c1f3887d231a025410d8da6804b35e473d8d70803f35dc1638dc48037001c609400d854a002a004c0090d81001e00380490036001c024800d08764bb458c801f0876001c024800d004a2c7a003c00d000e2dd421d92ed171d00ae0658082804b100c6e2401f801a1e8c21d83d71c8e56541f987c90016369c01c8082801b003400f80370062001c017803f004a00aa01fd0bf001500de0188007005e002c3088227172a35dc050804b004900c60188007005e002c85f94f9004a2dac5ba8aa502760392018c007005e002c5a990bf004900be3ce8037007e01040188c97015600bc64740318f3a00c4a6685af1a9d010601b82270c2601046bb80a100970f5c7be4041811616bc672403f806e001c00e4037800e00945ba8aa50876184c01b916716d500de0038b53086200dc30982ad05ce2e544ac879d027607042258b6316920f2c39c84150d6e551c0cb87bf10f6220403d876f0ee61dc438780812aae21542c885dd04da3c4414f805704aa0b5a01bc007172a00ae0458b5c804b012400a808715a1007e15d8026803b16bc5c7401b806a2c12006c007172e012459085af1b8d001e0138007001a005400d843b07ae025c7878da68037001c00680151aee35ac625802b02ea35c2006c007003a35ac03785f713ca35dc006801b011e35e43ce804b0862031436d86f70e92018466b801f231a2284042809b011a143428583e91a12170c27780371162075401f8d710d0634f40b884731ef602b4331401f9aee006c47381b6803b10ec04c80071b5a28ac44087e9001a006c00e804b0db65084630401d887603846d7400d801a10ec1cd8007003a007c012803f013207246a34025883210ec04c8dad10da338200fc0991a2d007621d8739079621f404b918d2a86369a006c39b000e006c6b58d770bee01bc0478d79086211240458cd7001a34f401f8c4b1a12026c05b83cf1046209c083882f228a21aca9482791c9e35c40ce80810ede136c2ee8319004900366bb80071ad61ddc727890f122246343f3808d1ae20364625400780b2001c1cd86c7010608e412b800b009e018c00880450a2202d40358dc5163203d474680df001a230400f801c8023010458c40078336016c6bc84191456004443d80a5105e457c003405b8336013c034805b015e002a034c4270c26084411381db1cf601a40038d71033a108a02ec05300d900be0b98031004d00ae015802e8013002403e40138026017205fc27b005d02ee09a802e8173004c0d740b1802602c205bc0f3005d02d6009874c815b204401740a7801255ca052c00902ed02861bb802e813f00240c9409d801243d204dc40f005d0266a51802e812f3dcc0174017802e00ba04ad3eb005d02460048744811f5444017408d842a00ba045d4cf005d0216171802e8103004c734407b821200ba03ac009014101ce066802e80df033c017406d802601ba031c01300d90186098802e80630824018400d8026013c0368e3f00d600342c093a6808b03ac022800c805f002453f8009005d00c68c28030805f00bc54740478f92023a017c06300122a5401780730832011c1e080a7023a00245028a72808f0024017808914f900be00480730832080c0238061151a0a7422c887b10fa46343b5808b001245144178a95048600ba039c00901a6295a031c16700c300240318061151d018e009809e80c301c412b40078072001a02cc013012100be8ab802e80af11240d3401d8092007200fc01f0715015602484ac801f003c1f2405180925422010c02122b1012e02989fe80930024069402583460092023c449001210f452f402b810a0182009c0090026014420c807500a9004e004804700e600ac03a8013167100ae0048047009600ac41b9155122e221453f8075002628ac52b402b8012012c3908073025a01243918009009601d402380130056511c66b8f3716b9012e004807500560144025800900a201d401594f9008e)) (q (ReplayFast.packedGroup 3 0x1dd4005800517cd00360038bef000e0004557843d000e0124006824f1f5a1064598400d800e012459c800710f64514a2a800b0f8616e443f87e710fa463400d80990832085c6028007016201c400280f517ce0f04a8b8c0c8013012459c40038002001c5574001800e00340008c0d006a0f5c1f3887d229e387c0038c148003020c0018001001a1f2401c80088007003c0014001801a0004007801307ae005c2d78b9e802f0eac5c28b9d2b32285a009c00d0002003c5bd8b7716e62df43a986e300be24143f480bf1689003e023800d801e00342588031002610b4021916b293e005c05481870066038c2d280830016) (q (ReplayFast.packedGroup 2 0x1c04480090016523c0dd8a0502361b1c011803a8017000c00380890641002600280b100e20112003c001016201c412b8b18800b000405880710472095c008800a8007001c5f7843d000a559c00380090005001600380b1000a01c4001804910fa46340068095167100360038c04800b001c001800d0eee) (ReplayFast.packedGroup 1 0xb98005000228140014005864200040448002800300140008014800b000c0588071000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29512 : (runProg 6 (evenMask 217) (s29512,get4 s29512 0) p29512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h84 h88 h96 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z7239,(R u1 Z3 1)⟩,⟨Z618,(R Z4594 u106 106),Z618,Z618⟩,⟨(R u93 Z1490 93),(R Z5273 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z5998,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z148,Z3617,(R (R Z7463 u16 16) u80 80),Z148⟩,⟨(R Z984 u84 84),(R (R Z4852 u96 96) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,Z5426,Z1751,Z1751⟩,⟨Z2574,(R (R Z6310 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z297,Z3875,Z7742,Z297⟩,⟨(R u88 Z1182 88),(R Z5002 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1937,(R Z5591 u106 106),Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z6558,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z483,(R (R Z4224 u39 39) u103 103),Z483,Z483⟩,⟨Z1375,(R Z5153 u120 120),Z1375,Z1375⟩,⟨Z2230,(R (R Z5736 u96 96) u106 106),Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),Z6839,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7344,(R u65 Z32 65)⟩,⟨(R Z720 u80 80),(R (R Z4630 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z5301,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2469,Z6064,Z2469,Z2469⟩⟩,⟨⟨(R Z188 u84 84),Z3672,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z188 u84 84)⟩,⟨(R Z1014 u24 24),Z4911,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1815,(R (R Z5465 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,(R (R Z4018 u39 39) u103 103),Z7834,Z334⟩,⟨(R u29 Z1273 29),(R (R Z5034 u39 39) u103 103),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6624,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z517,Z4318,Z517,Z517⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨(R u44 Z2249 44),(R Z5775 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6875,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5350 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6134,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3762,Z7529,Z247⟩,⟨Z1112,(R Z4943 u84 84),Z1112,Z1112⟩,⟨(R u44 Z1832 44),Z5501,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6414,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4094 u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1328,(R Z5075 u84 84),Z1328,Z1328⟩,⟨Z2048,(R Z5657 u96 96),Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,(R (R Z4439 u39 39) u103 103),Z548,Z548⟩,⟨(R u60 Z1420 60),(R (R Z5214 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),(R (R (R Z5817 u39 39) u103 103) u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z927,Z4774,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6212,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3821,Z7699,Z277⟩,⟨(R u88 Z1137 88),(R (R Z4971 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1863,(R (R Z5551 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2746,Z6510,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5118,Z1351,Z1351⟩,⟨(R u45 Z2089 45),(R Z5698 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2990,(R (R Z6789 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z573,Z4507,Z573,Z573⟩,⟨(R (R Z1462 u96 96) u124 124),Z5242,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2326 109),Z5954,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,(R (R Z7077 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R (R Z7293 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4606 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5281 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6012,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z163,Z3632,(R (R Z7474 u16 16) u80 80),Z163⟩,⟨Z991,(R Z4861 u106 106),Z991,Z991⟩,⟨(R Z1762 u106 106),Z5437,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3879,(R Z7758 u64 64),Z302⟩,⟨Z1200,(R Z5006 u96 96),Z1200,Z1200⟩,⟨Z1946,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1946,Z1946⟩,⟨Z2785,Z6572,Z2785,Z2785⟩⟩,⟨⟨Z496,Z4231,Z496,Z496⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨Z2235,(R Z5745 u96 96),Z2235,Z2235⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6847 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z7383,(R u1 Z37 1)⟩,⟨Z741,(R (R (R Z4635 u39 39) u103 103) u120 120),Z741,Z741⟩,⟨(R u93 Z1531 93),(R Z5314 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6080,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u84 84),Z3690,Z7496,(R Z192 u84 84)⟩,⟨(R u29 Z1050 29),(R Z4921 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1820 44),Z5476,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4023 u106 106),(R Z7842 u64 64),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5040 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1971,Z1971⟩,⟨Z2843,Z6664,Z2843,Z2843⟩⟩,⟨⟨Z531,(R Z4342 u106 106),Z531,Z531⟩,⟨Z1407,(R Z5188 u120 120),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z5790 u39 39) u103 103),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6902 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R (R Z7417 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5364 u84 84) u96 96),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z258,Z3767,(R Z7556 u64 64),Z258⟩,⟨(R Z1117 u24 24),Z4952,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1836 44),Z5516,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6432,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,⟨Z1335,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1335,Z1335⟩,⟨(R Z2053 u39 39),(R Z5673 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩,⟨⟨Z556,Z4450,Z556,Z556⟩,⟨Z1425,Z5220,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z6954,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R (R Z7448 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z933 u84 84),(R Z4787 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3829,Z7703,Z285⟩,⟨Z1164,Z4977,Z1164,Z1164⟩,⟨(R Z1868 u108 108),(R (R Z5561 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2751,Z6524,Z2751,Z2751⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨Z1355,Z5125,Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R (R Z5713 u96 96) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6795,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1469 29),(R Z5251 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z5962,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R Z7127 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R (R Z7298 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,(R (R (R Z4621 u39 39) u103 103) u106 106),Z671,Z671⟩,⟨(R u93 Z1499 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6020,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z167,Z3639,(R (R (R Z7478 u16 16) u64 64) u80 80),Z167⟩,⟨Z998,(R (R Z4877 u39 39) u103 103),Z998,Z998⟩,⟨(R Z1788 u39 39),(R Z5447 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z317,Z3883,(R Z7775 u64 64),Z317⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z5021 u39 39) u103 103),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1951,(R (R Z5609 u39 39) u103 103),Z1951,Z1951⟩,⟨(R u63 Z2792 63),Z6586,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z506,(R Z4254 u84 84),Z506,Z506⟩,⟨Z1390,(R (R Z5166 u39 39) u103 103),Z1390,Z1390⟩,⟨(R Z2239 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6855 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R (R Z7401 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z767,(R (R Z4644 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1535 93),(R Z5325 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,Z7512,(R u1 Z200 1)⟩,⟨(R u93 Z1077 93),(R Z4930 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R (R Z5486 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u60 Z2642 60),Z6386,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4043,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R Z5057 u84 84),Z1315,Z1315⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6672 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z539,(R Z4378 u96 96),Z539,Z539⟩,⟨Z1411,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5796 u106 106),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3197,(R (R Z6935 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3508,(R (R Z7434 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z894,(R Z4747 u120 120),Z894,Z894⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5368 u84 84) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2518 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3793,(R Z7587 u64 64),Z263⟩,⟨(R u88 Z1122 88),(R (R Z4958 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4135,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨Z2071,(R (R Z5681 u39 39) u103 103),Z2071,Z2071⟩,⟨Z2956,(R Z6778 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z560,(R (R Z4482 u39 39) u103 103),Z560,Z560⟩,⟨(R u60 Z1429 60),(R Z5228 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7026 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R (R Z7453 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z957,(R (R Z4805 u39 39) u103 103),Z957,Z957⟩,⟨Z1723,(R (R Z5398 u84 84) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6270,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3847,Z7728,Z289⟩,⟨(R Z1170 u24 24),(R Z4984 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5567 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z6534,Z2757,Z2757⟩⟩,⟨⟨Z466,Z4194,Z466,Z466⟩,⟨Z1359,Z5133,Z1359,Z1359⟩,⟨Z2189,(R (R (R (R Z5725 u39 39) u96 96) u103 103) u106 106),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6805 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z594,(R (R Z4557 u39 39) u103 103),Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z5261 u96 96) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z5974,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R (R Z7188 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7303 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),(R (R Z4625 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5293 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z178,Z3645,(R (R Z7483 u16 16) u80 80),Z178⟩,⟨Z1005,(R Z4884 u106 106),Z1005,Z1005⟩,⟨Z1800,(R Z5458 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3923,(R Z7786 u64 64),Z328⟩,⟨Z1254,(R (R (R Z5029 u39 39) u103 103) u106 106),Z1254,Z1254⟩,⟨Z1960,(R Z5618 u106 106),Z1960,Z1960⟩,⟨(R Z2810 u39 39),Z6596,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4280 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,(R Z5172 u106 106),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5769 u106 106),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6869,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7406 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),(R Z4655 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5341 u84 84) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7522,(R u65 Z232 65)⟩,⟨Z1091,(R Z4939 u84 84),Z1091,Z1091⟩,⟨Z1828,(R Z5492 u106 106),Z1828,Z1828⟩,⟨Z2647,Z6406,Z2647,Z2647⟩⟩,⟨⟨Z360,Z4070,Z360,Z360⟩,⟨Z1321,(R (R Z5065 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2042,Z5645,Z2042,Z2042⟩,⟨(R u49 Z2902 49),Z6690,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z544,Z4401,Z544,Z544⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R Z5803 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,(R (R Z6940 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,(R (R Z7439 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z906,(R Z4768 u84 84),Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5375 u84 84) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6190,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z269,Z3810,(R Z7622 u64 64),Z269⟩,⟨(R u88 Z1133 88),Z4966,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,(R (R Z5535 u96 96) u106 106),Z1854,Z1854⟩,⟨Z2731,Z6496,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4157 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R Z5098 u120 120),Z1346,Z1346⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5688 u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2964,(R (R Z6783 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z564,Z4491,Z564,Z564⟩,⟨(R u60 Z1433 60),Z5238,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),(R Z5853 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R (R Z7071 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R (R Z7458 u16 16) u80 80),Z139⟩,⟨Z962,(R (R Z4830 u39 39) u103 103),Z962,Z962⟩,⟨Z1734,(R (R Z5408 u84 84) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6286,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3866,Z7733,Z293⟩,⟨(R u88 Z1178 88),Z4993,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1924,(R Z5577 u120 120),Z1924,Z1924⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨Z476,(R Z4210 u96 96),Z476,Z476⟩,⟨Z1368,(R Z5143 u96 96),Z1368,Z1368⟩,⟨(R u44 Z2198 44),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3009 60),Z6815,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4589 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z5266 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z5988,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3372,(R (R Z7198 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R Z7247 u64 64),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4595 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5275,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6000,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z152,Z3618,(R (R Z7464 u16 16) u80 80),Z152⟩,⟨(R Z985 u84 84),(R Z4854 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1759 u106 106),(R Z5432 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,(R (R Z6312 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z298,Z3876,(R Z7747 u64 64),Z298⟩,⟨(R u88 Z1183 88),(R Z5003 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1940,Z5592,Z1940,Z1940⟩,⟨(R Z2782 u120 120),Z6560,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z486,(R Z4226 u106 106),Z486,Z486⟩,⟨Z1376,(R (R Z5157 u39 39) u103 103),Z1376,Z1376⟩,⟨Z2231,(R Z5738 u96 96),Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),Z6840,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7351,(R u65 Z34 65)⟩,⟨(R Z721 u80 80),(R (R Z4631 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5303 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6068,Z2475,Z2475⟩⟩,⟨⟨Z189,Z3675,(R (R (R Z7488 u16 16) u64 64) u80 80),Z189⟩,⟨(R Z1015 u24 24),Z4912,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1817 u103 103),Z5467,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R (R Z4019 u39 39) u103 103),(R Z7836 u64 64),Z340⟩,⟨Z1278,(R Z5036 u106 106),Z1278,Z1278⟩,⟨Z1967,(R (R (R Z5625 u39 39) u103 103) u106 106),Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6656,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z518,(R Z4326 u96 96),Z518,Z518⟩,⟨Z1403,(R Z5179 u120 120),Z1403,Z1403⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5779 u120 120),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R (R Z7412 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4735 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5353 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),Z6136,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3763,Z7533,Z249⟩,⟨Z1113,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1113,Z1113⟩,⟨(R u44 Z1833 44),Z5509,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6416,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z380,(R Z4096 u106 106),Z380,Z380⟩,⟨Z1329,(R Z5076 u84 84),Z1329,Z1329⟩,⟨Z2049,(R Z5658 u96 96),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R Z4442 u106 106),Z550,Z550⟩,⟨(R u60 Z1422 60),(R Z5215 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2306 45),(R (R (R Z5818 u39 39) u103 103) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R (R Z7444 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z930 u84 84),Z4775,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6220,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3823,Z7700,Z281⟩,⟨Z1140,(R Z4972 u106 106),Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z5554,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2748,Z6512,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),(R Z4163 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R (R Z5119 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2121 109),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6791 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4518 u96 96),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5243 u120 120),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z5956,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z7078 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R Z7294 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4608 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5283,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6014,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z164,Z3633,(R (R Z7475 u16 16) u80 80),Z164⟩,⟨Z992,(R Z4864 u120 120),Z992,Z992⟩,⟨(R Z1763 u106 106),(R Z5439 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z305,Z3880,Z7760,Z305⟩,⟨(R u88 Z1230 88),(R Z5007 u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1947,(R (R Z5601 u96 96) u106 106),Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z6578,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z497,Z4234,Z497,Z497⟩,⟨Z1383,(R Z5161 u120 120),Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R (R Z5748 u96 96) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3056 60),Z6848,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R Z7391 u64 64),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4636 u39 39) u103 103) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5318 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z6084,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z193 u84 84),Z3691,Z7498,(R Z193 u84 84)⟩,⟨Z1065,Z4927,Z1065,Z1065⟩,⟨Z1821,(R (R (R Z5481 u39 39) u103 103) u106 106),Z1821,Z1821⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u103 103),(R Z4024 u106 106),(R Z7847 u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,(R (R Z5630 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2846,Z6666,Z2846,Z2846⟩⟩,⟨⟨Z534,Z4345,Z534,Z534⟩,⟨Z1408,(R Z5195 u84 84),Z1408,Z1408⟩,⟨(R u44 Z2255 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6917 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R (R Z7419 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4743 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6158,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z260,Z3769,(R Z7560 u64 64),Z260⟩,⟨(R Z1118 u24 24),Z4954,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,Z5519,Z1837,Z1837⟩,⟨Z2681,Z6434,Z2681,Z2681⟩⟩,⟨⟨(R u88 Z389 88),Z4123,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1336,(R (R Z5081 u84 84) u106 106),Z1336,Z1336⟩,⟨(R Z2055 u39 39),Z5674,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z2947 60),(R Z6763 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u60 Z1426 60),(R Z5224 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6955,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R (R Z7449 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z934,(R (R Z4788 u84 84) u96 96),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6237,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z286,Z3830,Z7720,Z286⟩,⟨Z1165,Z4979,Z1165,Z1165⟩,⟨(R Z1869 u108 108),(R (R (R Z5562 u39 39) u103 103) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2753,Z6528,Z2753,Z2753⟩⟩,⟨⟨Z459,(R Z4174 u120 120),Z459,Z459⟩,⟨Z1356,(R (R Z5130 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2151 44),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2997 u106 106),Z6800,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4526 u96 96) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z5964,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R (R Z7299 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4622 u39 39) u103 103) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6022,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z172,Z3641,(R (R Z7479 u16 16) u80 80),Z172⟩,⟨Z999,(R (R Z4878 u39 39) u103 103),Z999,Z999⟩,⟨Z1789,Z5449,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3884,Z7782,(R Z322 u39 39)⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R Z5022 u106 106),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z1954,(R Z5610 u106 106),Z1954,Z1954⟩,⟨(R u63 Z2796 63),Z6588,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4258 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1391,(R (R Z5167 u39 39) u103 103),Z1391,Z1391⟩,⟨(R Z2240 u108 108),(R (R Z5763 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6857,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R (R Z7402 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),(R Z4649 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5330 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),Z6102,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7513,(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4932,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R Z5488 u106 106),Z1825,Z1825⟩,⟨Z2644,Z6390,Z2644,Z2644⟩⟩,⟨⟨Z353,Z4050,Z353,Z353⟩,⟨Z1316,Z5058,Z1316,Z1316⟩,⟨Z1976,(R Z5639 u120 120),Z1976,Z1976⟩,⟨(R (R Z2865 u24 24) u64 64),Z6676,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z541,Z4386,Z541,Z541⟩,⟨Z1412,(R (R Z5201 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5797 u106 106),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3199,(R (R Z6936 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R (R Z7435 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z896,Z4751,Z896,Z896⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5369 u84 84) u96 96) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),Z6178,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z264,Z3794,Z7599,Z264⟩,⟨(R u88 Z1124 88),Z4960,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6444,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 Z398 88),Z4138,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1343,(R (R Z5094 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2074,(R (R Z5682 u39 39) u103 103),Z2074,Z2074⟩,⟨(R u60 Z2958 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z561,(R (R Z4483 u39 39) u103 103),Z561,Z561⟩,⟨Z1430,Z5230,Z1430,Z1430⟩,⟨(R u109 Z2319 109),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z7030 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R (R Z7455 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z958,(R (R Z4818 u39 39) u103 103),Z958,Z958⟩,⟨Z1729,(R (R (R Z5399 u84 84) u106 106) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z6272,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3854,(R Z7729 u64 64),Z290⟩,⟨(R Z1172 u24 24),Z4986,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5568 u106 106) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z6536,Z2759,Z2759⟩⟩,⟨⟨Z471,Z4198,Z471,Z471⟩,⟨Z1360,(R Z5139 u96 96),Z1360,Z1360⟩,⟨(R u44 Z2191 44),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6807,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z599,(R (R Z4559 u39 39) u103 103),Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5262 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z5978,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R (R Z7191 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,(R (R Z7304 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z714,(R (R Z4626 u39 39) u103 103),Z714,Z714⟩,⟨(R u29 Z1504 29),(R (R Z5294 u106 106) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R Z6042 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z180,Z3647,(R (R Z7484 u16 16) u80 80),Z180⟩,⟨Z1009,Z4896,Z1009,Z1009⟩,⟨(R Z1812 u103 103),(R Z5459 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,(R Z3959 u120 120),Z7803,Z329⟩,⟨(R u29 Z1255 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6606,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1395,(R Z5173 u106 106),Z1395,Z1395⟩,⟨(R u44 Z2246 44),(R (R Z5770 u106 106) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6870,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R (R Z7407 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z776,(R (R Z4657 u106 106) u120 120),Z776,Z776⟩,⟨(R u29 Z1556 29),(R (R Z5345 u84 84) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7525,(R u65 Z233 65)⟩,⟨Z1095,(R Z4940 u84 84),Z1095,Z1095⟩,⟨(R u44 Z1829 44),(R Z5495 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u60 Z2648 60),Z6408,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z366,Z4074,Z366,Z366⟩,⟨Z1322,(R Z5066 u106 106),Z1322,Z1322⟩,⟨Z2044,(R Z5648 u120 120),Z2044,Z2044⟩,⟨(R u49 Z2908 49),Z6692,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z545,Z4402,Z545,Z545⟩,⟨(R u60 Z1417 60),(R Z5211 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z5805,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R (R Z6941 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R (R Z7440 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z907,Z4769,Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5376 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6192,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3813,(R Z7626 u64 64),Z270⟩,⟨(R u88 Z1134 88),Z4967,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,(R Z5537 u96 96),Z1856,Z1856⟩,⟨Z2734,Z6500,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4158 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R (R Z2081 u103 103) u120 120),Z5693,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2965,(R (R Z6784 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4493,Z565,Z565⟩,⟨Z1442,(R (R Z5239 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R (R Z7073 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R (R Z7459 u16 16) u80 80),Z141⟩,⟨Z979,Z4833,Z979,Z979⟩,⟨Z1735,(R Z5410 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z3868,Z7735,Z294⟩,⟨(R u88 Z1179 88),(R (R Z4994 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1925,Z5579,Z1925,Z1925⟩,⟨Z2777,Z6548,Z2777,Z2777⟩⟩,⟨⟨Z477,Z4218,Z477,Z477⟩,⟨Z1369,(R (R Z5144 u96 96) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2199 44),(R (R Z5732 u96 96) u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3018 63),(R Z6817 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4591 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5268,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R (R Z7199 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7278,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4596 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6006,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z158,Z3619,(R (R Z7466 u16 16) u80 80),Z158⟩,⟨(R Z986 u84 84),Z4859,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1760 u106 106),Z5434,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z299,Z3877,Z7754,Z299⟩,⟨(R u88 Z1184 88),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,Z5593,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6562,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z488,(R Z4227 u106 106),Z488,Z488⟩,⟨Z1377,(R Z5158 u106 106),Z1377,Z1377⟩,⟨Z2232,(R (R Z5739 u96 96) u120 120),Z2232,Z2232⟩,⟨(R (R Z3050 u124 124) u127 127),Z6842,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z7352 u64 64),Z35⟩,⟨Z722,(R (R Z4632 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1509 29),Z5305,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u108 108),Z6070,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3677,Z7490,(R Z190 u84 84)⟩,⟨Z1042,(R (R Z4913 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1818,(R (R Z5473 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,(R (R Z4020 u39 39) u103 103),(R Z7839 u64 64),Z343⟩,⟨(R u93 Z1281 93),(R Z5037 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R (R Z5626 u39 39) u103 103),Z1968,Z1968⟩,⟨(R (R Z2839 u103 103) u127 127),Z6658,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨Z1404,(R Z5183 u120 120),Z1404,Z1404⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5781,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6880 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R (R Z7414 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5358 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6138,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3764,Z7552,Z255⟩,⟨Z1114,(R Z4946 u84 84),Z1114,Z1114⟩,⟨Z1834,(R (R Z5513 u39 39) u103 103),Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),Z6426,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4099,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,(R (R Z5077 u84 84) u96 96),Z1330,Z1330⟩,⟨Z2050,(R (R Z5664 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u113 Z2933 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4445,Z551,Z551⟩,⟨(R u60 Z1423 60),Z5217,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R (R Z5819 u39 39) u103 103) u106 106) u120 120),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6948,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R (R Z7445 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z931 u84 84),(R (R Z4776 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3826,Z7701,Z282⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨(R Z1866 u108 108),(R (R (R Z5559 u39 39) u103 103) u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2749,Z6518,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R (R Z5710 u96 96) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5245,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨Z3331,(R (R Z7080 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R (R Z7296 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4614,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6016,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z165,Z3635,(R (R Z7476 u16 16) u80 80),Z165⟩,⟨Z993,(R (R Z4868 u39 39) u103 103),Z993,Z993⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3881,(R Z7765 u64 64),Z308⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R Z5010 u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1948,(R Z5603 u96 96),Z1948,Z1948⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4246,Z499,Z499⟩,⟨Z1388,Z5163,Z1388,Z1388⟩,⟨(R Z2237 u108 108),(R (R Z5753 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6850,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R (R Z7398 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R (R Z4642 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5322 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6092,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3726,Z7499,Z194⟩,⟨(R u93 Z1070 93),Z4928,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5482 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u60 Z2637 60),Z6366,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4030,(R Z7851 u64 64),(R Z350 u103 103)⟩,⟨Z1307,(R Z5043 u120 120),Z1307,Z1307⟩,⟨Z1973,(R Z5632 u106 106),Z1973,Z1973⟩,⟨Z2852,Z6668,Z2852,Z2852⟩⟩,⟨⟨Z536,Z4349,Z536,Z536⟩,⟨Z1409,(R Z5198 u84 84),Z1409,Z1409⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3183 u61 61),(R (R Z6932 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R (R Z7421 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4744 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R (R (R Z5366 u84 84) u96 96) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6160,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z3773,Z7579,Z261⟩,⟨(R Z1119 u24 24),(R Z4955 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1838 44),(R Z5521 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z6438,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4130,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1337,(R Z5083 u84 84),Z1337,Z1337⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨(R u60 Z2949 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z558,(R Z4470 u96 96),Z558,Z558⟩,⟨Z1427,Z5226,Z1427,Z1427⟩,⟨(R u109 Z2316 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),Z6957,(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R (R Z7451 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z936,(R Z4789 u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6242,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z287,Z3835,Z7721,Z287⟩,⟨Z1166,(R Z4980 u96 96),Z1166,Z1166⟩,⟨(R Z1870 u108 108),(R (R Z5564 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,(R Z6530 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z460,Z4183,Z460,Z460⟩,⟨Z1357,(R Z5131 u106 106),Z1357,Z1357⟩,⟨(R u44 Z2152 44),(R (R Z5718 u96 96) u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6801,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4527 u96 96) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1473 29),(R Z5259 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z5966,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,Z7131,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R (R Z7301 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4623 u39 39) u103 103) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6024,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z174,Z3642,(R (R Z7481 u16 16) u80 80),Z174⟩,⟨Z1003,(R (R (R Z4879 u39 39) u103 103) u120 120),Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R Z5455 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z6333 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3885,Z7783,(R Z323 u39 39)⟩,⟨(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),Z5023,(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120)⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u63 Z2802 63),Z6592,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4270 u84 84) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1392,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1392,Z1392⟩,⟨Z2241,(R (R (R Z5764 u39 39) u103 103) u120 120),Z2241,Z2241⟩,⟨(R u60 Z3067 60),Z6858,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R (R Z7403 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R Z4650 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z6106,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,Z7516,(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R Z4937 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1826 44),(R Z5489 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u60 Z2645 60),Z6394,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z354,Z4051,Z354,Z354⟩,⟨Z1317,(R Z5062 u96 96),Z1317,Z1317⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R (R Z2866 u24 24) u64 64),Z6680,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4390 u39 39) u103 103),Z542,Z542⟩,⟨Z1413,(R Z5203 u84 84),Z1413,Z1413⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5798 u106 106) u120 120),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3202,(R (R Z6937 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R (R Z7436 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z898,(R Z4752 u84 84),Z898,Z898⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5373 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z265,Z3799,Z7618,Z265⟩,⟨(R u88 Z1125 88),Z4961,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1850,(R Z5532 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z6446 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4143,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1344,Z5096,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5683 u39 39) u103 103) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z2959 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z562,(R Z4486 u106 106),Z562,Z562⟩,⟨(R u60 Z1431 60),(R Z5231 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2320 109),(R Z5841 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R Z7053 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R (R Z7456 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z959,(R Z4819 u106 106),Z959,Z959⟩,⟨Z1730,(R (R Z5401 u84 84) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z6278,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z3860,Z7730,Z291⟩,⟨(R u88 Z1175 88),Z4989,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1917 109),Z5572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6538,Z2768,Z2768⟩⟩,⟨⟨Z472,Z4202,Z472,Z472⟩,⟨Z1362,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2194 44),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6812,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z605,(R (R Z4560 u39 39) u103 103),Z605,Z605⟩,⟨(R u93 Z1484 93),(R Z5263 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R (R Z7194 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3424,(R (R Z7305 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),(R (R Z4627 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5296 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2446 44),Z6052,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z182,Z3649,(R (R (R Z7485 u16 16) u64 64) u80 80),Z182⟩,⟨(R Z1010 u24 24),(R Z4905 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5460 u96 96) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3983,(R Z7807 u64 64),Z331⟩,⟨(R u29 Z1260 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),Z6608,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4298 u84 84) u120 120),Z512,Z512⟩,⟨Z1396,(R (R Z5174 u106 106) u120 120),Z1396,Z1396⟩,⟨(R u44 Z2247 44),(R Z5772 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6871,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R (R Z7408 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z830,(R (R Z4660 u106 106) u120 120),Z830,Z830⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5347 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7526,(R u65 Z239 65)⟩,⟨Z1101,(R (R Z4941 u84 84) u96 96),Z1101,Z1101⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4091 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z2045,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2045,Z2045⟩,⟨(R Z2916 u61 61),Z6694,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z546,(R Z4406 u120 120),Z546,Z546⟩,⟨Z1418,Z5212,Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R Z5807 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,(R (R Z6942 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R (R Z7441 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z908,Z4771,Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5377 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6200,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3816,Z7688,Z275⟩,⟨(R u88 Z1135 88),(R Z4968 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,Z5542,Z1857,Z1857⟩,⟨Z2742,Z6502,Z2742,Z2742⟩⟩,⟨⟨Z429,(R (R Z4159 u39 39) u103 103),Z429,Z429⟩,⟨Z1348,(R (R Z5107 u39 39) u103 103),Z1348,Z1348⟩,⟨(R Z2082 u120 120),(R Z5694 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2971,(R (R Z6787 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨Z567,Z4495,Z567,Z567⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5240 u106 106),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2324 109),(R Z5858 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z7074 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3615,(R (R (R Z7460 u16 16) u64 64) u80 80),Z146⟩,⟨Z980,(R (R Z4841 u39 39) u103 103),Z980,Z980⟩,⟨Z1736,(R (R Z5413 u84 84) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z3873,Z7736,Z295⟩,⟨(R u88 Z1180 88),Z4997,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1935,(R Z5587 u96 96),Z1935,Z1935⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨Z478,(R (R Z4222 u39 39) u103 103),Z478,Z478⟩,⟨Z1370,(R Z5146 u96 96),Z1370,Z1370⟩,⟨Z2209,(R (R Z5733 u96 96) u106 106),Z2209,Z2209⟩,⟨Z3045,Z6833,Z3045,Z3045⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4592 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,(R (R Z7200 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4603,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5278 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6008,Z2382,Z2382⟩⟩,⟨⟨Z162,Z3620,(R (R (R Z7467 u16 16) u64 64) u80 80),Z162⟩,⟨Z988,(R (R Z4860 u39 39) u103 103),Z988,Z988⟩,⟨Z1761,(R (R Z5435 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3878,Z7755,Z300⟩,⟨Z1187,(R (R Z5005 u96 96) u106 106),Z1187,Z1187⟩,⟨Z1945,(R Z5599 u96 96),Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z6564,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z491,Z4229,Z491,Z491⟩,⟨Z1380,Z5159,Z1380,Z1380⟩,⟨Z2233,(R (R Z5743 u96 96) u120 120),Z2233,Z2233⟩,⟨(R u60 Z3054 60),Z6843,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7364,(R u1 Z36 1)⟩,⟨Z724,(R (R (R Z4634 u39 39) u103 103) u120 120),Z724,Z724⟩,⟨(R u29 Z1510 29),(R Z5308 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6078,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3689,Z7495,(R Z191 u84 84)⟩,⟨(R u29 Z1044 29),Z4916,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5475,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,(R Z4022 u106 106),Z7840,Z347⟩,⟨(R u93 Z1286 93),(R (R Z5038 u106 106) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z5627 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨Z524,(R (R Z4338 u39 39) u103 103),Z524,Z524⟩,⟨Z1406,Z5185,Z1406,Z1406⟩,⟨(R u44 Z2253 44),(R (R (R Z5789 u39 39) u103 103) u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6883 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R (R Z7415 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4740 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5363 u84 84) u96 96),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3765,Z7554,Z256⟩,⟨(R Z1116 u24 24),(R Z4947 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1835 44),Z5515,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6428,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4115,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,(R Z5078 u84 84),Z1333,Z1333⟩,⟨(R Z2052 u39 39),(R (R Z5672 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2942,(R (R Z6749 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z555,Z4446,Z555,Z555⟩,⟨Z1424,(R Z5218 u120 120),Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R (R (R Z5821 u39 39) u103 103) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6949,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R (R Z7447 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z932 u84 84),(R Z4777 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5390 u39 39) u84 84) u103 103) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6226,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z284,Z3827,Z7702,Z284⟩,⟨Z1148,Z4974,Z1148,Z1148⟩,⟨Z1867,(R (R Z5560 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2750,Z6520,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R Z5123 u120 120),Z1354,Z1354⟩,⟨(R Z2133 u106 106),(R Z5711 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6793,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z579,(R (R (R Z4522 u39 39) u96 96) u103 103),Z579,Z579⟩,⟨(R u29 Z1468 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z5960,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R (R Z7297 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4615,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6018,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z166,Z3637,(R (R Z7477 u16 16) u80 80),Z166⟩,⟨Z997,(R (R (R Z4876 u39 39) u103 103) u106 106),Z997,Z997⟩,⟨(R Z1787 u39 39),(R (R Z5446 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z3882,Z7770,Z314⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R Z5013 u39 39) u103 103),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z1950,(R Z5606 u96 96),Z1950,Z1950⟩,⟨(R u63 Z2789 63),Z6584,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z502,Z4247,Z502,Z502⟩,⟨Z1389,(R (R (R Z5165 u39 39) u103 103) u106 106),Z1389,Z1389⟩,⟨(R Z2238 u108 108),(R (R (R Z5761 u39 39) u103 103) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3061 60),Z6851,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7400 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R (R Z4643 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5323 u84 84) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6094,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3729,(R Z7500 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1823 44),(R (R Z5483 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u60 Z2639 60),Z6378,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z351 u103 103),Z4042,(R Z7852 u64 64),(R Z351 u103 103)⟩,⟨Z1309,(R Z5047 u120 120),Z1309,Z1309⟩,⟨Z1974,(R (R Z5634 u106 106) u120 120),Z1974,Z1974⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6670 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z537,Z4362,Z537,Z537⟩,⟨Z1410,(R Z5199 u84 84),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z5794 u39 39) u103 103),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3195,(R (R Z6933 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R (R (R Z7422 u16 16) u64 64) u80 80),Z88⟩,⟨Z883,Z4745,Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5367 u84 84) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6162,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z3774,Z7582,Z262⟩,⟨(R Z1121 u24 24),Z4957,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R (R Z5524 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u49 Z2688 49),Z6440,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,⟨Z1341,(R (R Z5084 u84 84) u120 120),Z1341,Z1341⟩,⟨Z2069,(R (R (R Z5680 u39 39) u103 103) u106 106),Z2069,Z2069⟩,⟨Z2953,Z6774,Z2953,Z2953⟩⟩,⟨⟨Z559,Z4478,Z559,Z559⟩,⟨(R u60 Z1428 60),(R (R Z5227 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z6991 u64 64),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z941,(R (R (R Z4791 u39 39) u84 84) u103 103),Z941,Z941⟩,⟨Z1712,(R (R Z5397 u84 84) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,Z3841,(R Z7726 u64 64),Z288⟩,⟨Z1167,(R (R Z4983 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u45 Z1879 45),(R Z5566 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2755,(R Z6532 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z465,Z4184,Z465,Z465⟩,⟨Z1358,Z5132,Z1358,Z1358⟩,⟨Z2156,(R Z5720 u96 96),Z2156,Z2156⟩,⟨Z2999,Z6803,Z2999,Z2999⟩⟩,⟨⟨Z593,(R (R Z4538 u96 96) u120 120),Z593,Z593⟩,⟨(R u29 Z1474 29),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R (R Z7173 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R (R Z7302 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),(R (R (R Z4624 u39 39) u103 103) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5292 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z6026 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z176,Z3644,(R (R (R Z7482 u16 16) u64 64) u80 80),Z176⟩,⟨Z1004,(R (R Z4881 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1799,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3886,Z7784,(R Z326 u39 39)⟩,⟨(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),Z5024,(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120)⟩,⟨Z1957,(R (R Z5617 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u63 Z2805 63),Z6594,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4273 u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1393,(R (R Z5170 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u44 Z2243 44),(R (R Z5766 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6862 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7405 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R Z4651 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5335 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R Z7521 u64 64),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R Z4938 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1827 44),(R (R Z5490 u106 106) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u60 Z2646 60),(R Z6398 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z357,Z4054,Z357,Z357⟩,⟨Z1318,Z5064,Z1318,Z1318⟩,⟨Z2041,(R Z5643 u120 120),Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z6688 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,(R (R Z4391 u39 39) u103 103),Z543,Z543⟩,⟨Z1414,(R (R Z5204 u84 84) u120 120),Z1414,Z1414⟩,⟨(R u44 Z2264 44),(R Z5800 u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3206,(R (R Z6938 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R (R Z7438 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z901,(R (R Z4760 u39 39) u103 103),Z901,Z901⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5374 u39 39) u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,Z6184,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3800,Z7620,Z267⟩,⟨(R u88 Z1132 88),Z4964,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6494,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,(R Z4146 u96 96),Z406,Z406⟩,⟨Z1345,Z5097,Z1345,Z1345⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5687 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z563,Z4490,Z563,Z563⟩,⟨(R u60 Z1432 60),(R Z5236 u96 96),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),(R (R Z5843 u106 106) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R (R Z7068 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R (R Z7457 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z960,Z4821,Z960,Z960⟩,⟨Z1733,(R Z5403 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6284,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3861,(R Z7732 u64 64),Z292⟩,⟨(R u88 Z1177 88),(R Z4991 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1920 u103 103),Z5575,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6540,Z2769,Z2769⟩⟩,⟨⟨Z475,Z4206,Z475,Z475⟩,⟨Z1365,(R (R Z5141 u96 96) u106 106),Z1365,Z1365⟩,⟨(R u44 Z2197 44),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6813,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4563 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5264 u96 96) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z5986,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R (R Z7196 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R (R Z4628 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5299 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6058,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3651,(R (R Z7486 u16 16) u80 80),Z185⟩,⟨(R Z1011 u24 24),Z4907,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1814 u103 103),(R Z5462 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z4016,(R Z7811 u64 64),Z332⟩,⟨(R u29 Z1261 29),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,(R Z5621 u120 120),Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z6620,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z513,Z4314,Z513,Z513⟩,⟨Z1400,(R Z5176 u106 106),Z1400,Z1400⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5774,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R (R Z7409 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4666 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5348 u84 84) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6132,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3761,Z7527,Z244⟩,⟨Z1102,(R Z4942 u84 84),Z1102,Z1102⟩,⟨Z1831,(R Z5499 u120 120),Z1831,Z1831⟩,⟨(R (R Z2675 u120 120) u124 124),Z6412,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4092 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2046,(R (R Z5656 u96 96) u106 106),Z2046,Z2046⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,(R Z4426 u96 96),Z547,Z547⟩,⟨Z1419,Z5213,Z1419,Z1419⟩,⟨(R u45 Z2303 45),Z5809,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3228 63),(R (R Z6943 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R (R Z7442 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z926,(R Z4773 u96 96),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5378 u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6210,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3818,(R Z7696 u64 64),Z276⟩,⟨(R u88 Z1136 88),Z4970,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,(R (R Z5543 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2744,Z6504,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4160 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5110,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z5696,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R (R Z6788 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u44 Z569 44),Z4506,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5241,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),(R Z5864 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R (R Z7076 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z147,Z3616,(R (R Z7462 u16 16) u80 80),Z147⟩,⟨(R Z983 u84 84),(R (R (R Z4851 u39 39) u96 96) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R Z5423 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3874,(R Z7740 u64 64),Z296⟩,⟨(R u88 Z1181 88),Z5000,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1936,(R (R Z5590 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2780,Z6556,Z2780,Z2780⟩⟩,⟨⟨Z480,(R (R Z4223 u39 39) u103 103),Z480,Z480⟩,⟨Z1374,(R (R Z5149 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2229,(R (R (R Z5734 u96 96) u106 106) u120 120),Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6838 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4593 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5270 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z5996,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3378,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29512 ok29512)
