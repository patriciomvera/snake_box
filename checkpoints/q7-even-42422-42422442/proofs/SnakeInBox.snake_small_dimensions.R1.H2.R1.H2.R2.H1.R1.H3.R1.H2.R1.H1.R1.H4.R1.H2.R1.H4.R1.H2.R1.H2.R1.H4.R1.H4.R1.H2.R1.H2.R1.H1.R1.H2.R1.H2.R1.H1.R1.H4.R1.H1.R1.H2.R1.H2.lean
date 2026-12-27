import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s40864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1098975073886666784) (lf 57349)) (node (lf 86441664369572614550798350) (lf 13087703092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 417835) (lf 7527055302971760164908) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941))) (node (node (lf 1188989884648439812) (lf 3293509) (lf 7674638259462424887334) (lf 1188989884648439812)) (node (lf 15637880999) (lf 864776900026302492) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 11677581358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 860261) (lf 1107986673805738040) (lf 860261) (lf 860261))) (node (node (lf 43432789794823) (lf 3252619) (lf 9076870070726705397868) (lf 43432789794823)) (node (lf 61027123601455) (lf 109960827093064) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 7305658325498614562824) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 116558702215196) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 114359612170320) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007723) (lf 8707610878401625505806) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1044949469739221024) (lf 1335435)) (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 7896026213243641315372) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 101163324604448) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490069641) (lf 3539279) (lf 8707755012281399296048) (lf 13490069641)) (node (lf 1044936280432214152) (lf 954849992085504030) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1459221260487163908) (lf 9297978767246163886132) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7986815079) (lf 1071984265065775208) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3539325) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815690) (lf 9298113881832055013440) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7986913395) (lf 9076689871766028861448) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 6715398556030482104350) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 891787501265010696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249001711) (lf 1107966880112705556) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 140753863868448) (lf 9463472261)) (node (lf 15369347237) (lf 112163272900684) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600452128) (lf 936838892849070116) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 24740957888517) (lf 3473755) (lf 8707800052675719594040) (lf 24740957888517)) (node (lf 26941055082509) (lf 864786795630952494) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 963869282075787316) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 5460875831733246869512) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248239752) (lf 109962102702152) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232104501263) (lf 138551887888456) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664576213) (lf 828739301008474124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1515671) (lf 107213927071788) (lf 1515671) (lf 1515671)) (node (lf 135801968418983) (lf 819741998834958366) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101239497) (lf 891797947766325260) (lf 15101239497) (lf 15101239497)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 8707691955289546227748) (lf 4764917767)) (node (lf 11745419399) (lf 1135023667417153620) (lf 11745419399) (lf 11745419399)) (node (lf 1564855) (lf 7896026214343152943150) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 140748629696550) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3211625) (lf 9003074066341757288518) (lf 112711552868493)) (node (lf 130304812884133) (lf 864791193677463606) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 105565330604086) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 738665108095631368) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 864776895597117468) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 1135030259721961550) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880279) (lf 9076861010750892507148) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 1008901984982138926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288719541) (lf 7896125284738862252062) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 936833944174329870) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 891802890870751264) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 936849882931986464) (lf 155659)) (node (lf 855771350710796430) (lf 864791194952532022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 891797948437413910) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731907719) (lf 3227975) (lf 8707755006783841157158) (lf 9731907719)) (node (lf 12416491657) (lf 954848892573876252) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620231119024) (lf 9298113871936450363438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1062958374113345606) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3424633) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770711055) (lf 13691387980) (lf 34637770711055) (lf 34637770711055)) (node (lf 6241787981) (lf 109964048269376) (lf 6241787981) (lf 6241787981)) (node (lf 1135037413527748780) (lf 7305703361494888349704) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238650327059) (lf 878297595452440606) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702859460773) (lf 9298122869240100470812) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416787) (lf 135250333098102) (lf 16443416787) (lf 16443416787)) (node (lf 14020088513050675216444) (lf 9002902898769591320590) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 1107999865461932064) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 864785691690139692) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 129752774836256) (lf 6376054815) (lf 6376054815))) (node (node (lf 2885804043) (lf 3342673) (lf 9002947953457562779696) (lf 2885804043)) (node (lf 11611234443) (lf 783720902826508332) (lf 11611234443) (lf 11611234443)) (node (lf 47834057990151) (lf 7896071253637961613364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927751) (lf 1071986464089030764) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015049) (lf 89620802043934) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 711654508266242076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097464460) (lf 138551351017536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 8781587002582412951560) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 12282159239) (lf 12282159239)) (node (lf 34638307581975) (lf 7822203200455068467230) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 1071941932593037320) (lf 14967038151) (lf 14967038151)) (node (lf 17248936127) (lf 8707610881700160389140) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 7674593222366639472676) (lf 11074117765)) (node (lf 125906229502117) (lf 13691543628) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7896161321232462676012) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 1071946881670430756) (lf 17248821471) (lf 17248821471))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 1153035866164822072) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 954858788178526254) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 8265096207105371308084) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 1152999579059339272) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5570207763) (lf 112163273441356) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783057) (lf 7527055294175667142684) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929465358) (lf 116561923440716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1098955282677235724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515657) (lf 13087637548) (lf 1515657) (lf 1515657)) (node (lf 7010591510958326464662) (lf 100066161770526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159665344712) (lf 1071941932861472780) (lf 123159665344712) (lf 123159665344712)) (node (lf 3227907) (lf 8707610882799672016918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9002902910864219226148) (lf 11208302727)) (node (lf 15503515783) (lf 1135024766928781398) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1044931880975925296) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3178861) (lf 8707908152260916215888) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 954863186225037366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 7896125297933001785398) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 1044909887320227848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 878300893853155356) (lf 10537312403) (lf 10537312403)) (node (lf 31339638579237) (lf 9298023790048298139676) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734800) (lf 123159530176596) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577650871) (lf 7674521152677973508110) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386137229) (lf 13087653934) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526455) (lf 963857187447881758) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1107970730014720014) (lf 1827019) (lf 1827019)) (node (lf 3440907) (lf 1107975676205760544) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1107986671322202144) (lf 1204357)) (node (lf 8191210140077751713934) (lf 12214255651) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 7822230229749414133804) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1071941933532561430) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490004103) (lf 3457353) (lf 9076734924254977064998) (lf 13490004103)) (node (lf 15637881009) (lf 774706006990356510) (lf 15637881009) (lf 15637881009)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 140750777180230) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 138548129792078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241755149) (lf 7896125303430559924288) (lf 6241755149) (lf 6241755149)) (node (lf 1648378493627318318) (lf 7674674271766769500168) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447049751) (lf 878307491057238046) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 6715389548831227346974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 698140414741495816) (lf 16443416725) (lf 16443416725)) (node (lf 141304224719069) (lf 9002947934765865107470) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 1108013059601661984) (lf 2483101701)) (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 9298023798844391161900) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 135250333057056) (lf 1827031) (lf 1827031))) (node (node (lf 11476770955) (lf 3539285) (lf 9076861030542101807152) (lf 11476770955)) (node (lf 15771984011) (lf 900814493138354220) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504451858438) (lf 7527172400960118521908) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 6912794663) (lf 1108015258960576620) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697043081) (lf 107213927612460) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 9297870667660967264284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784583) (lf 963880277192065096) (lf 52232238784583) (lf 52232238784583)) (node (lf 1108019665060905138) (lf 8707908112678497615880) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 6715425577628246376478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753998954686) (lf 7674737328758622568468) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 7305703376888051138596) (lf 1006706695)) (node (lf 30239724199943) (lf 117660831105102) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 9298122878036193493036) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 828753601303609382) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049483) (lf 3514795) (lf 1153055657374416952) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 864790094165835828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 9298122882434240004148) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 123158389719136) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 98966515908636) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 123158993305676) (lf 53331750412361) (lf 53331750412361)) (node (lf 1103514964915290292) (lf 7674638245168773726220) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253979) (lf 819750800632234030) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 7822284265248361283614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 698139315632504846) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 7674737329858134196246) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 8781587017975575740452) (lf 13355835527)) (node (lf 11879637157) (lf 1135030262339436640) (lf 11879637157) (lf 11879637157)) (node (lf 96716463925156082222497824) (lf 105564793733166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925315) (lf 1107982275759226928) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 9076861048134287851600) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 900825488254632000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 12214452278) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 6125057697579801018376) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670547) (lf 900827138327379996) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538930286629) (lf 7822338307344378200092) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 9298167937122211463254) (lf 5839167571) (lf 5839167571)) (node (lf 7986815033) (lf 792711602964267022) (lf 7986815033) (lf 7986815033))) (node (node (lf 990895282651873428) (lf 878307492533633076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515701) (lf 9298113863140357341214) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 936839987327189024) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1062958370958917664) (lf 1204359)) (node (lf 53330676293661) (lf 1135014320695902262) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295240175770) (lf 7084369473998944649260) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353229) (lf 90168208162848) (lf 16980353229) (lf 16980353229))) (node (node (lf 1122437) (lf 3490125) (lf 7674674293757002055728) (lf 1122437)) (node (lf 1044936280432230564) (lf 864777999537930270) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6778691661) (lf 819754093462863924) (lf 6778691661) (lf 6778691661)) (node (lf 15906676901) (lf 1098992666072973339) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 3416479) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403519221903) (lf 14362476630) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 12885540928) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777044238822162438) (lf 954870333990141982) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 7822194193255813709854) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 792718755695558664) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609204256956) (lf 9076870019049658892302) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 106501) (lf 3391789) (lf 140753326932000) (lf 106501)) (node (lf 10773348927598900822020) (lf 109964249645128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 9298059827641410191404) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 792723704772952100) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7674737348549831868472) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 11543904300) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035937878814244998) (lf 7822338320538517733428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 140753461534830) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 100065222246435) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 167129056133164) (lf 774704903049543708) (lf 167129056133164) (lf 167129056133164)) (node (lf 61028331806735) (lf 9298113886230101524552) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566549) (lf 1153051256106614792) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416376981) (lf 900814494413422636) (lf 12416376981) (lf 12416376981)) (node (lf 135802505339063) (lf 7822230222052832739358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761493) (lf 738675560435449868) (lf 1761493) (lf 1761493)) (node (lf 17249050817) (lf 1044917583901622294) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 9076590807967389319204) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 1008922877850550356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 98967723868206) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 1062940781927301158) (lf 876647) (lf 876647))) (node (node (lf 95117487743109) (lf 3228003) (lf 9002947965552190685254) (lf 95117487743109)) (node (lf 97318390243469) (lf 954862086713409588) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 7379562420672666271798) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 7305586267904576503816) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 138549405024380) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 8264961085922410414108) (lf 3557187603) (lf 3557187603)) (node (lf 1513262256791060552) (lf 1008923970718318670) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986798679) (lf 8707754992490189996044) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269907) (lf 918841538044854318) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 109961766567966) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 747682759824424974) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 9003074039953478221846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9003074047650059616292) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 774704907478728732) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238511067168) (lf 7822338317239982850094) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8929278100447367282850) (lf 936849885817864248) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 3482023) (lf 1153055658985029712) (lf 25840603750411)) (node (lf 61026184060971) (lf 1008911879311720512) (lf 61026184060971) (lf 61026184060971)) (node (lf 12175328513094859710474) (lf 9298113876334496874550) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 139104127590573) (lf 8707601867903835865096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925125) (lf 1008913529384468508) (lf 12147925125) (lf 12147925125)) (node (lf 64324987297813) (lf 954848888547295260) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 85221547401228) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 6125057700878335901710) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 18144022421519) (lf 963869287243235380) (lf 18144022421519) (lf 18144022421519)) (node (lf 499739) (lf 123155906297886) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 1062934734143586324) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 828759092217905184) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 1107982273275625504) (lf 155653)) (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 8264925065921484406828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 747682760361295894) (lf 6241820701) (lf 6241820701))) (node (node (lf 1188989884648439812) (lf 3342661) (lf 7674674288259443916838) (lf 1188989884648439812)) (node (lf 15637733513) (lf 900805697045331996) (lf 15637733513) (lf 15637733513)) (node (lf 9445602264933595545776) (lf 7896161322331974303790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 140749837656120) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 3277175) (lf 9076897092324469669996) (lf 43433863667727)) (node (lf 61026184060943) (lf 13422952520) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448843) (lf 138550679928886) (lf 5436448843) (lf 5436448843)) (node (lf 1067481769849749676) (lf 7674593206973476683784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 9298113862040845713436) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820693) (lf 127553751703656) (lf 6241820693) (lf 6241820693)) (node (lf 2072701) (lf 7674674275065304383502) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1062963868517138464) (lf 1597579)) (node (lf 319523) (lf 963875879145439267) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 108862053597216) (lf 6510338127) (lf 6510338127))) (node (node (lf 1646729) (lf 3178833) (lf 1153030368069730352) (lf 1646729)) (node (lf 1400875) (lf 1008893187614048286) (lf 1400875) (lf 1400875)) (node (lf 1459221260487196676) (lf 7379562419573154644020) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7047274567) (lf 1099005862830047336) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989769868) (lf 117660629778496) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111830139851395719213236274) (lf 1153030365385375752) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 10671546503) (lf 10671546503)) (node (lf 65424767508519) (lf 7084333437505344225310) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 936833943771676680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001695) (lf 7305649324896429572116) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 140753998102560) (lf 10000343173)) (node (lf 12148056197) (lf 954875284275494988) (lf 12148056197) (lf 12148056197)) (node (lf 16980091037) (lf 9298077842039919706156) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457250336) (lf 936838890701586468) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 42334217805837) (lf 3490139) (lf 8781587028970692018232) (lf 42334217805837)) (node (lf 59926672416805) (lf 900815592649981998) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 12080234548) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 109964250185800) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 9297933718055750565916) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028197523471) (lf 954875276826361932) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 936825693675978764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416360585) (lf 954870334929666092) (lf 12416360585) (lf 12416360585)) (node (lf 135801968418967) (lf 7822239229252087496734) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843413) (lf 936833944040112140) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 7674737337554715590692) (lf 4765048839)) (node (lf 15503581351) (lf 1008923977362178134) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 828759098861748272) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3309929) (lf 9076861042636729712710) (lf 95118293049477)) (node (lf 130303739076749) (lf 900819990696493110) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 9298023804341949300790) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 828737101985218568) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 783715955829489692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 16912449614) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880247) (lf 1153051256375050252) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1044920335231418382) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 936838887815544864) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 9518673074317735018500) (lf 3391773) (lf 1044936275599491104) (lf 9518673074317735018500)) (node (lf 999886538786652302) (lf 918834390481076278) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548443) (lf 7379508371979579588652) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907719) (lf 3260743) (lf 1153030367398641702) (lf 9731907719)) (node (lf 15637880997) (lf 1008892088102420508) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620096901296) (lf 8265105211006091182126) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 958565) (lf 1071965573368102982) (lf 958565) (lf 958565))) (node (node (lf 96216999387275) (lf 3449251) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 1135019265948090444) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315529805) (lf 9298059838636526469184) (lf 7315529805) (lf 7315529805)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 810737553727979550) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 698134917183275016) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050138345532) (lf 1153030365788028942) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1089541) (lf 3162407) (lf 140751447654432) (lf 1089541)) (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 130852286480416) (lf 6375989279) (lf 6375989279))) (node (node (lf 5033287691) (lf 3375445) (lf 9076734929752535203888) (lf 5033287691)) (node (lf 15772000427) (lf 810742500590780460) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504854519879) (lf 8265006135112823734324) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7449927719) (lf 1099008061853302892) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 107212988088350) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 7822131141761518780444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298815628) (lf 918844280381472840) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16577880275) (lf 9002947931467330224136) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 810742494416699427) (lf 14429642887) (lf 14429642887)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1098963530357309448) (lf 16577650887) (lf 16577650887)) (node (lf 16577847519) (lf 7674638249566820237332) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 125905692565637) (lf 13691805772) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592303) (lf 116559775957036) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1098968479434702884) (lf 15101305041) (lf 15101305041))) (node (node (lf 86321394720907) (lf 3408225) (lf 9003074058645175894072) (lf 86321394720907)) (node (lf 59926403915789) (lf 11678122030) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 116560312827956) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 6051198663690790535176) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422740499) (lf 10939924558) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 783712102304301084) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9298113888429124780108) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 1107962482066194444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101165137297544) (lf 1135001672419213347) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651925158) (lf 9297978755151535980574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1098963530625744908) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 7674638250666331865110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 1153030367264423972) (lf 13355786375)) (node (lf 100617059360903) (lf 15033172003) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738222010417) (lf 7527136368864564609070) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 1062946279485440048) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 1153049061915164752) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 1008906381753581622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 112162400469046) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590604) (lf 1098953083653980168) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12147925139) (lf 878301993364799516) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864371) (lf 7527172387765978988572) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329702032) (lf 9298167936022699835476) (lf 123159329702032) (lf 123159329702032)) (node (lf 1112522164304265398) (lf 8707538820807587446798) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121506572181645) (lf 1135002774548742190) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515703) (lf 10603839518) (lf 1515703) (lf 1515703)) (node (lf 1826971) (lf 140747891392526) (lf 1826971) (lf 1826971)) (node (lf 3457291) (lf 140748494503968) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 140749836845088) (lf 1335429)) (node (lf 35736342749213) (lf 12215148598) (lf 35736342749213) (lf 35736342749213)) (node (lf 1466539) (lf 7896017206044386557996) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 1098963531296833558) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731907717) (lf 3293515) (lf 1153035864956862502) (lf 9731907717)) (node (lf 15637815433) (lf 783713206245113886) (lf 15637815433) (lf 15637815433)) (node (lf 5704884297) (lf 138550143057966) (lf 5704884297) (lf 5704884297)) (node (lf 16443580645) (lf 1044949473161969744) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 1008922874427998292) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315496973) (lf 112163071557696) (lf 7315496973) (lf 7315496973)) (node (lf 13503516619794991923246) (lf 9002839845076273135624) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856606773254) (lf 918841536971112478) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 7084324430306089467934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 85221278220296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224653533) (lf 1153035863346249742) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 73733) (lf 3309863) (lf 140753058463776) (lf 73733)) (node (lf 10773132750418740527108) (lf 918844280247222307) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 7527172396562072010796) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 135248185573408) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3359063) (lf 1153051258790969392) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 918828891647868972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 7822320306140008218676) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 140753327317100) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559501) (lf 95668451541038) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 6715389547731715719196) (lf 1450033) (lf 1450033)) (node (lf 61028331806791) (lf 13422411848) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 1153049057083326472) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 878301994438541356) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 7084360459103108497438) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753462083774) (lf 8707800032884510294036) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 7674638258362913259556) (lf 1543577607)) (node (lf 56628540203047) (lf 123156241842254) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877))) (node (node (lf 112710479093899) (lf 3539297) (lf 8560226107782356140102) (lf 112710479093899)) (node (lf 130304007577771) (lf 900818891184865332) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 123157382692916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 8707529810309797806088) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161207443) (lf 1179683) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 7084369465202851627036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 138552156323916) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041811574325428) (lf 9002803818478277361676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 221195) (lf 864786796906020910) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 7896071241543333707806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 698140415144149006) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 8707800033984021921814) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 9002947946860493013028) (lf 11208417415)) (node (lf 12416508069) (lf 16912769148) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 9298023799943902789678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 140749300785200) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3244399) (lf 1153051260938453072) (lf 7527046286980775231620)) (node (lf 1433647) (lf 918839886764146752) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 1135007169977630774) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 6493992579054663139336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537312389) (lf 918841536836894748) (lf 10537312389) (lf 10537312389)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 138552827412566) (lf 16309199059) (lf 16309199059)) (node (lf 7852597305) (lf 1044913185855111182) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873420) (lf 918841538447507508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581241) (lf 8265105202209998159902) (lf 1581241) (lf 1581241)) (node (lf 999920077649821850) (lf 891797948303196180) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3195149) (lf 1071947978161569824) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1098987168514752544) (lf 1335431)) (node (lf 1297071879269629980) (lf 918841539252813888) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1548349) (lf 7527091331768779194412) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 91269867290656) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490004101) (lf 3359055) (lf 8707691961886615994416) (lf 13490004101)) (node (lf 1044931881714614408) (lf 900806796556959774) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5704884229) (lf 7822239241346715402292) (lf 5704884229) (lf 5704884229)) (node (lf 16443547813) (lf 1098992666543030352) (lf 16443547813) (lf 16443547813))) (node (node (lf 783705509597364358) (lf 3441021) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 15033565280) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301325) (lf 1135012667535769664) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 8707754990291166740488) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 1008895937332641822) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339772796951) (lf 7895981169550786134046) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609204125884) (lf 8707538824106122330132) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 1108016358136594464) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 13423370312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 918828887218683948) (lf 12685058205) (lf 12685058205)) (node (lf 53332555735073) (lf 828752501791981604) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1155085) (lf 3359067) (lf 8707755016679445807160) (lf 1155085)) (node (lf 59926672416811) (lf 1135001673762045996) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486466154191170060422) (lf 7896125296833490157620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1108019659154571380) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638247921714299016) (lf 100066498052150) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 167130062790702) (lf 7822194192156302082076) (lf 167130062790702) (lf 167130062790702)) (node (lf 61028197556295) (lf 117661166649416) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566517) (lf 9003083039456151584776) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237141) (lf 900827139401121836) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 98966650126366) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255881) (lf 747682759690207244) (lf 15101255881) (lf 15101255881)) (node (lf 17248821441) (lf 1098960780235374614) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 1153018272636338212) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 14228414548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581247) (lf 7379517380278345973806) (lf 1581247) (lf 1581247)) (node (lf 13060808272824844976162) (lf 1071947981182058534) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 112709673787525) (lf 3309923) (lf 9076734941847163109446) (lf 112709673787525)) (node (lf 130304812916909) (lf 1008905282241953844) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 7674521149379438624776) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 138551552508028) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 14362001486) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 1153030365653811212) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 95668451000366) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 9298059819944828796958) (lf 4362543159) (lf 4362543159)) (node (lf 1007699) (lf 792718756098211854) (lf 1007699) (lf 1007699)) (node (lf 3178761) (lf 9076861016248450646038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3195205) (lf 9076861023945032040484) (lf 1122313)) (node (lf 11879637129) (lf 783712106733486108) (lf 11879637129) (lf 11879637129)) (node (lf 11806208974138999439392) (lf 112161863598126) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1876069) (lf 1044936279022436408) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794827) (lf 3359091) (lf 9003074085033454960744) (lf 43432789794827)) (node (lf 34637904994343) (lf 12886081600) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 117659958689846) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 8781388844198808289288) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408773) (lf 10469269532) (lf 14295408773) (lf 14295408773)) (node (lf 93091568025198314593337380) (lf 963856087936253980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 85221681618958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206715971502136) (lf 7305649321597894688782) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 34636831121423) (lf 1008905283517022260) (lf 34636831121423) (lf 34636831121423)) (node (lf 516147) (lf 9298167906335885885470) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 3326223) (lf 936845484885409824) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 140749299908640) (lf 90119)) (node (lf 105014031999119) (lf 1135014320561684532) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 792718756635082774) (lf 8389369933) (lf 8389369933))) (node (node (lf 145140366778374) (lf 3162439) (lf 7674737338654227218470) (lf 145140366778374)) (node (lf 11879620745) (lf 918820095554846748) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231151800) (lf 8265096203806836424750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 936857584546742342) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3375481) (lf 1153055660864077932) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 112159850348620) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315497035) (lf 7822320312737077985344) (lf 7315497035) (lf 7315497035)) (node (lf 1135037413930401964) (lf 9002758780282980319240) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230220957683957892) (lf 878296495940796446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 129752774959212) (lf 7852433429) (lf 7852433429)) (node (lf 14020088513050675347548) (lf 1153022669206519822) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1071971067906097184) (lf 1335443)) (node (lf 352291) (lf 963875884313002048) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 9297978762848117375020) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 114359611818016) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 3211601) (lf 8560226095687728234544) (lf 1138699)) (node (lf 3154485291) (lf 10604380190) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1108013062084804712) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015053) (lf 89620667826204) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 7084261378811794538524) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963875027697804) (lf 9298122889031309770816) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577896691) (lf 8560226073697495678984) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 1135014319085289502) (lf 12282224791) (lf 12282224791)) (node (lf 65424767508503) (lf 7527055295275178770462) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134471) (lf 1044920334828765192) (lf 14430134471) (lf 14430134471)) (node (lf 17249001663) (lf 7674584206371291693076) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 15369412773) (lf 1008918477656555596) (lf 15369412773) (lf 15369412773)) (node (lf 9298023808193998979228) (lf 963864884029276204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401323032608) (lf 1044925283906158628) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 9887652997285959254020) (lf 3539291) (lf 9002947957855609290808) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 918829991159496750) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528713) (lf 1135006070466002996) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 112159850332195) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 6715398554930970476572) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465414) (lf 13690847308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461525) (lf 1044912086343483404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220745) (lf 963864889196724268) (lf 1220745) (lf 1220745)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745097) (lf 1044920335097200652) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 12282290311) (lf 14362001443) (lf 12282290311) (lf 12282290311)) (node (lf 1564847) (lf 100067235512366) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 891809493645049904) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3342697) (lf 1153051260267364422) (lf 112710479093893)) (node (lf 130304812884109) (lf 918834389206007862) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 109963377180726) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478765) (lf 891787497707929608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645083369476) (lf 878297595318222876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8929043885775664726162) (lf 7896071240443822080028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 117661971955796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781975) (lf 1153055654421626892) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 11677319203) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416639157) (lf 9298077834343338311710) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1062934733740933134) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1062939679260966944) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1071957873766367264) (lf 1106053)) (node (lf 999903581552459926) (lf 1008906383028650038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1044920335768289302) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3293511) (lf 8707800042780114944038) (lf 110510650499207)) (node (lf 15637717129) (lf 10470162460) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1098987171132375110) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 116557896908878) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436448781) (lf 918839882334961728) (lf 5436448781) (lf 5436448781)) (node (lf 61030076637231) (lf 1153018270757289992) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832446984211) (lf 819744752982736926) (lf 47832446984211) (lf 47832446984211)) (node (lf 6936804533563976614036) (lf 9298167905236374257692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482325) (lf 698136016694919176) (lf 16443482325) (lf 16443482325)) (node (lf 114852565098911132447113276) (lf 8707800029585975410702) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1062977062656868384) (lf 872488965)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 7896071249239915102252) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 134150821412896) (lf 1843423) (lf 1843423))) (node (node (lf 80396297311661228071944203) (lf 3391829) (lf 1153035865627951152) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 819749699845537836) (lf 11745452171) (lf 11745452171)) (node (lf 12027664488512367419398) (lf 105565196386356) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7986798663) (lf 1108015258624950299) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559503) (lf 94567664025635) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 8264852999531353325596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806795) (lf 112163608428616) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 9076734907762302648328) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 810742501865848876) (lf 14429905047) (lf 14429905047)) (node (lf 93694038668630720082395158) (lf 95668115193886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 1107970729612066824) (lf 14430036119) (lf 14430036119)) (node (lf 140753999085790) (lf 7674674278363839266836) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 738671712145571973) (lf 3391797) (lf 1153012775078117412) (lf 738671712145571973)) (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 9298113870836938735660) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 1107975678689460260) (lf 17248821469) (lf 17248821469))) (node (node (lf 95117487743115) (lf 3440993) (lf 9076861034940148318264) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 1135002773273673774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 8265105214304626065460) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542600) (lf 6124985639985762959368) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10134659219) (lf 13087408206) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7895990175650529263644) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 117661435084876) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 7674584201973245181964) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 7527136360068471586846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1107970729880502284) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8560226089090658467876) (lf 10134610055)) (node (lf 127005875364007) (lf 15033720928) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738221944865) (lf 864786791201767470) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892515) (lf 1071953478740197424) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 8781713142954398154832) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 12214992950) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9298077847537477845046) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 1107960283042938888) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295408787) (lf 864780749122306076) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 109961632350236) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 138552693194836) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913385) (lf 8781325797102559870990) (lf 7986913385) (lf 7986913385))) (node (node (lf 846763051944411276) (lf 819754099167117364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 1134993975838097438) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 738675560972320788) (lf 1728715) (lf 1728715)) (node (lf 3490059) (lf 792724797103849504) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 936857579513495584) (lf 1597573)) (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1107970730551590934) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731907717) (lf 3391821) (lf 9003074048749571244070) (lf 9731907717)) (node (lf 15637880969) (lf 810734804009386014) (lf 15637880969) (lf 15637880969)) (node (lf 5167980549) (lf 7084369478396991160372) (lf 5167980549) (lf 5167980549)) (node (lf 15638241445) (lf 1062963871671484496) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3375485) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 14228258900) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 9298077853035035983936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627121710) (lf 1153022668803866632) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10256777031044682629126) (lf 89620801503262) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 7527046288075924013086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 9003074035555431710734) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1099008059235991584) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 918844288233209928) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559197) (lf 7896107278036934131756) (lf 12953559197) (lf 12953559197)) (node (lf 1826975) (lf 17181138976) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3408215) (lf 9076897059339120836656) (lf 11476787339)) (node (lf 1417261) (lf 94567664304172) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 109963242962996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 1099009161364930670) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559497) (lf 107214061830190) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622125) (lf 7084324429206577840156) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 1135017065582280776) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566579) (lf 9003074032256896827400) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 7527082316872943042590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255893) (lf 698140415009931276) (lf 15101255893) (lf 15101255893)) (node (lf 135255903944894) (lf 9076861015148939018260) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 8560081973902582349860) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1335374) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 9298167914032467279916) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 936839992360697894) (lf 876645) (lf 876645))) (node (node (lf 112711552835723) (lf 3162467) (lf 8707800060372300988486) (lf 112711552835723)) (node (lf 130303739125925) (lf 918833289694380084) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532530700077023240) (lf 9298167918430513791028) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 109412288176133265261412394) (lf 8781316786604770230280) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161436819) (lf 1335440) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 14227767374) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 900827139535339566) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 85221680873486) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 9002947939163911618582) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 9076734923155465437220) (lf 13355901063)) (node (lf 11208532105) (lf 16913031292) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568160) (lf 109962840309806) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 891813891691561016) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 9076870055333542608976) (lf 7527046286980976582788)) (node (lf 26941189349415) (lf 105562780581952) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181295691) (lf 7896161326730020814902) (lf 7181295691) (lf 7181295691)) (node (lf 130307900154029) (lf 7305649318299359805448) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147990677) (lf 954870333855924252) (lf 12147990677) (lf 12147990677)) (node (lf 64325255864357) (lf 112160655638556) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 138553498501216) (lf 14295916691) (lf 14295916691)) (node (lf 206716105818216) (lf 1071934784021987342) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 8117414155484147122316) (lf 954862087988478004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 117658348077086) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 936833944576983060) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1107976775717404704) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3244321) (lf 1107994367903711264) (lf 1597575)) (node (lf 1297089471455674396) (lf 105558351282211) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4362575925) (lf 819749695416352812) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 96767425511456) (lf 16980353181) (lf 16980353181))) (node (node (lf 1187977) (lf 3408207) (lf 1153022671488221232) (lf 1187977)) (node (lf 1044936279761125512) (lf 918821195066474526) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1459212463857270788) (lf 8264961099116549947444) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1892455) (lf 1107999867945271376) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908618) (lf 3473789) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971431) (lf 1135030261064368224) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 7896161332227578953792) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 8781541966586139164680) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 94568603549726) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672326) (lf 891787497707888648) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153060608667254972) (lf 1044916484389994516) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 172037) (lf 3457325) (lf 140753461166112) (lf 172037)) (node (lf 12148121765) (lf 1135017070347386952) (lf 12148121765) (lf 12148121765)) (node (lf 16980091061) (lf 7822338316140471222316) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888523) (lf 3391835) (lf 9002902921859335503928) (lf 24740957888523)) (node (lf 59926403964965) (lf 810743600102408238) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 112162266251316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 140753864188020) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845489248256140) (lf 105564056191040) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 167130062790700) (lf 7895981168451274506268) (lf 167130062790700) (lf 167130062790700)) (node (lf 43435743043599) (lf 9298122893429356281928) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852433461) (lf 1153052355618258952) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416376969) (lf 918828892922937388) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 792718755963994124) (lf 1843415) (lf 1843415)) (node (lf 141304224555201) (lf 1107967979624333334) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3309881) (lf 7305739405685070168100) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 14228676692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 819750794927980590) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1098969578946330662) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3342691) (lf 1153035867104346182) (lf 95118293082253)) (node (lf 130304007577741) (lf 12080775220) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 864791189248278582) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 8707538817509052563464) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 734173611149213724) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 9297978754052024352796) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 1135024762163740750) (lf 114912724066449) (lf 114912724066449)) (node (lf 65428660084791) (lf 8707800028486463782924) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 107214061289518) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 918821190637289502) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 1153055655092715542) (lf 3211529) (lf 3211529)))) (node (node (node (lf 145136138895364) (lf 3227973) (lf 1153052357497307172) (lf 145136138895364)) (node (lf 15637815463) (lf 810733704497758236) (lf 15637815463) (lf 15637815463)) (node (lf 141300197744825) (lf 963865983540903982) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1062950677531951160) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863536651) (lf 3424627) (lf 9076861061328427384936) (lf 43433863536651)) (node (lf 26941189316623) (lf 1135012668878323776) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 9002749773083725561864) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670933) (lf 10940022812) (lf 14295670933) (lf 14295670933)) (node (lf 93091568025198314593337364) (lf 10469621788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 90170356359204) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 7674584203072756809742) (lf 1024123) (lf 1024123))) (node (node (lf 86441664234464075638292494) (lf 1008913530995081268) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516139) (lf 138549069316126) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1098963531162615828) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 1044931877552914464) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 891813885987192864) (lf 155655)) (node (lf 122606218043535) (lf 864791188308672547) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548467) (lf 6715425585324827770924) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 828747553654112278) (lf 6241755165) (lf 6241755165))) (node (node (lf 145140366778372) (lf 3211591) (lf 8560181054193896308774) (lf 145140366778372)) (node (lf 15637815461) (lf 85771571281948) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231151792) (lf 116559910174766) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 893029) (lf 1044943975603830854) (lf 893029) (lf 893029))) (node (node (lf 9961593105863866925062) (lf 3408249) (lf 1153056760375722092) (lf 9961593105863866925062)) (node (lf 61026049810471) (lf 954875280852942924) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996941) (lf 7896107289032050409536) (lf 5167996941) (lf 5167996941)) (node (lf 9298226494919463764140) (lf 1153012773199069192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 783715955963707422) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 130852286586990) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675347516) (lf 8707754993589701623822) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1098992666072973344) (lf 1597587)) (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 7527136367765052981292) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 127553751547936) (lf 6376054863) (lf 6376054863))) (node (node (lf 1006739467) (lf 3244369) (lf 8707800048277673082928) (lf 1006739467)) (node (lf 11745468587) (lf 1134993977180651550) (lf 11745468587) (lf 11745468587)) (node (lf 47834058006599) (lf 7822284277342989189172) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986864231) (lf 140753058881640) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059469) (lf 107212853870620) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 7526983236581629083676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 123158187999296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 8707800026287440527368) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429708439) (lf 783720904101576748) (lf 14429708439) (lf 14429708439)) (node (lf 30239992635415) (lf 783713201815928862) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 1062934733338279944) (lf 16577650899) (lf 16577650899)) (node (lf 17248936159) (lf 8707601874500905631764) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 99517413499013) (lf 1008918479804039244) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 11543363628) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1062939682415673380) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 9076734934150581715000) (lf 9887797112474035109892)) (node (lf 59927477755949) (lf 95667175931950) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874311) (lf 7896161325630509187124) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 9002650693891923230728) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 112161125957708) (lf 3422724115) (lf 3422724115)) (node (lf 11879702673) (lf 7084333436405832597532) (lf 11879702673) (lf 11879702673)) (node (lf 100948774286038799349235726) (lf 7896161338824648720460) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 1062926485121400844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515669) (lf 11544059948) (lf 1515669) (lf 1515669)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 1062934733606715404) (lf 1843401) (lf 1843401)) (node (lf 3219847) (lf 7674593214670058078230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8707755005684329529380) (lf 10134560903)) (node (lf 15503646887) (lf 14362632278) (lf 15503646887) (lf 15503646887)) (node (lf 1564831) (lf 9297978763947629002798) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 936845489918836784) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3359083) (lf 1153055658313941062) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 100065222443062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 7822338321638029361206) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 936823494652723208) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10182981059645553156100) (lf 810737553593761820) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 9298122900026426048596) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781943) (lf 6124994650483552600078) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 11678277678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 954849988058923038) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027)) (node (lf 3358987) (lf 1098968476816801824) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1098979471933243424) (lf 1138821)) (node (lf 999903581552459918) (lf 1008913531129298998) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564843) (lf 810742496161595436) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1062934734277804054) (lf 16980386013) (lf 16980386013))) (node (node (lf 1122439) (lf 3342663) (lf 9002947947960004640806) (lf 1122439)) (node (lf 12416589961) (lf 1134992877669023772) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 827429) (lf 1107994370387132486) (lf 827429) (lf 827429))) (node (node (lf 96216999387271) (lf 3539321) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169894) (lf 1179726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 7822338327135587500096) (lf 59928820162573) (lf 59928820162573)) (node (lf 61029808201775) (lf 7305739390291907379208) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 47830836371463) (lf 864780749256523806) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 138548935098396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803989) (lf 698139315229851656) (lf 14832803989) (lf 14832803989)) (node (lf 141304224719085) (lf 8781587005880947834894) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1071984262045827104) (lf 1409359877)) (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 105564659515436) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 135247849324571) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3424597) (lf 9003074054247129382960) (lf 9597722763)) (node (lf 15772016811) (lf 864785696119324716) (lf 15772016811) (lf 15772016811)) (node (lf 12027736546106405347334) (lf 9298023803242437673012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7986798631) (lf 1108015261108060268) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316510998665) (lf 94568939913260) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 86871887822876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 954873077803106376) (lf 44535523139599) (lf 44535523139599)) (node (lf 16309182643) (lf 1153035862943596552) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 878300894926897196) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 9297942726354516951070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 140747891343368) (lf 16577650839) (lf 16577650839)) (node (lf 140753999085758) (lf 1153022669609173012) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1105927) (lf 3424565) (lf 6789194542823244169252) (lf 1105927)) (node (lf 1368103) (lf 116561319460942) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 17248821457) (lf 792724804284579878) (lf 17248821457) (lf 17248821457))) (node (node (lf 112709673787531) (lf 3490145) (lf 1153051259327840312) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 819754097892048948) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 117659824472116) (lf 5436416009) (lf 5436416009)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 123156242235488) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 95667980976156) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412365) (lf 9298122895628379537484) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 9002749775282748817420) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 237595) (lf 878300895061114926) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 864777995108745246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 140747891376140) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 1153022669743390742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8707800041680603316260) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35737953509409) (lf 7822284274044454305838) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990891) (lf 1098975076504469552) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3309933) (lf 9003074071839315427408) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 1135007171320184886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 954863182198456374) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 140746615422984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339626131) (lf 878307490923020316) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 918820091125661724) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 7986913337) (lf 747675606019473422) (lf 7986913337) (lf 7986913337))) (node (node (lf 990878240020267148) (lf 864790095440904244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 3522827) (lf 828753594659684384) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1044943972181000224) (lf 1138823)) (node (lf 53330676293663) (lf 1135007172595253302) (lf 53330676293663) (lf 53330676293663)) (node (lf 1400987) (lf 9297969755648862617644) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 90170355646496) (lf 14832803997) (lf 14832803997))) (node (node (lf 110510650499205) (lf 3457357) (lf 9076861025044543668262) (lf 110510650499205)) (node (lf 828759099600830600) (lf 819742003264143390) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6778691657) (lf 7379517383576880857140) (lf 6778691657) (lf 6778691657)) (node (lf 16443613413) (lf 1071971070926241872) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 1135023663994601556) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 963875879145553984) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 7674737322161552801800) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10256777044239291965458) (lf 107212987547678) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9002857885867424645268) (lf 774706002561171486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 747682759421771784) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609204256988) (lf 9076861011850404134926) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 1108015258624950304) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 109962102161480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 109962706092076) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 747687708499165220) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3424599) (lf 1153055656837546032) (lf 13624270987)) (node (lf 26941055131685) (lf 954857688666898476) (lf 26941055131685) (lf 26941055131685)) (node (lf 963880284776317062) (lf 9298059832039456702516) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1108016360619688046) (lf 15638257863) (lf 15638257863))) (node (node (lf 792713258540826760) (lf 98966986424372) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430828) (lf 7527046286976412385308) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61029271347279) (lf 116561655005256) (lf 61029271347279) (lf 61029271347279)) (node (lf 64329148440629) (lf 9076861008551869251592) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026205551422750854) (lf 878307491996762156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 810734799580200990) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150857) (lf 85221546655756) (lf 14430150857) (lf 14430150857)) (node (lf 17249050849) (lf 1153051256911921172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 9002803831672416895012) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 1597518) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 138550008840236) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 1044926383417786406) (lf 827427) (lf 827427))) (node (node (lf 86321394720901) (lf 3195235) (lf 8781587036667273412678) (lf 86321394720901)) (node (lf 130303739125901) (lf 98965710815284) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399367) (lf 138550545711156) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 1597584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 819740899323330588) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076940) (lf 1135023662652096590) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986896983) (lf 1153022669072302092) (lf 7986896983) (lf 7986896983))) (node (node (lf 1302683) (lf 918829992434565166) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 9298023791147809767454) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 738675560569667598) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 9076734915458884042774) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1153035864822644772) (lf 13356032135)) (node (lf 15637733541) (lf 711654512695427100) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779502624) (lf 9298059828740921819182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990819) (lf 936849887965347896) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3342703) (lf 1153052360450097232) (lf 1171471)) (node (lf 26941189349391) (lf 954868683783176256) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302214667) (lf 116560447045686) (lf 5302214667) (lf 5302214667)) (node (lf 139104127590605) (lf 7674584199774221926408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295474325) (lf 1008895937198424092) (lf 14295474325) (lf 14295474325)) (node (lf 64325255864341) (lf 9298077833243826683932) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 85221278965768) (lf 16309215443) (lf 16309215443)) (node (lf 206716105818168) (lf 1107963581577822222) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 9298122870339612098590) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1044920335634071572) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 140748628738080) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 140750776483872) (lf 1204363)) (node (lf 1297089473536073758) (lf 954868685058244672) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362575917) (lf 7822239236948668891180) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 101158828113947) (lf 1826911) (lf 1826911))) (node (node (lf 13490069641) (lf 3457359) (lf 7674737344151785357360) (lf 13490069641)) (node (lf 1044936280432230536) (lf 86871082909726) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1459221259950292996) (lf 100067638165556) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908614) (lf 3506557) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971407) (lf 16912613500) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 116561118134336) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 10940039198) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 9297933719155262193694) (lf 34638441930775) (lf 34638441930775)) (node (lf 12617996332616565440534) (lf 891797947497889800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1139544861982818492) (lf 1062930883167911956) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 303109) (lf 3359023) (lf 1108019656671526944) (lf 303109)) (node (lf 11611185285) (lf 112161125417036) (lf 11611185285) (lf 11611185285)) (node (lf 12684992669) (lf 7896125292435443646508) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348640) (lf 936838887815544859) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 42334217674763) (lf 3440987) (lf 1153030368606601272) (lf 42334217674763)) (node (lf 33538393350181) (lf 819750799357165614) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 9298077846437966217268) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 140753998405750) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256136) (lf 107215269789760) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879702701) (lf 8264916049926136627228) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330887) (lf 123158724870216) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329169461) (lf 1153055654153191432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237129) (lf 918841537910636588) (lf 1237129) (lf 1237129)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761481) (lf 828747552983023628) (lf 1761481) (lf 1761481)) (node (lf 141304157438144) (lf 6493992586751244533782) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 7674674287159932289060) (lf 2617434119)) (node (lf 12282355879) (lf 1135023665269669972) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 7822239238048180518958) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1107976778201088038) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3178857) (lf 1153049061244076102) (lf 112710479126669)) (node (lf 103915460010125) (lf 1135006071808557108) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 8265006136212335362102) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1153003977105915912) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 878288799225069596) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308936883) (lf 7527136358968959959068) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556881) (lf 15033172046) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798700558169410289718) (lf 1153035863212032012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143888187405) (lf 1008901980485435427) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405158271937331252) (lf 7822338308443889827870) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 891797947900542990) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 828752495148040224) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989884648439812) (lf 3260741) (lf 1153055656032239652) (lf 1188989884648439812)) (node (lf 12416508041) (lf 819740903752515612) (lf 12416508041) (lf 12416508041)) (node (lf 141300197744817) (lf 1008901980485697582) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 3539315) (lf 1153051262549065832) (lf 25840603750407)) (node (lf 61026184060967) (lf 918844284810657864) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 1153011673687425032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 1134992876326469660) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933397) (lf 91269867986982) (lf 5704933397) (lf 5704933397)) (node (lf 1007731) (lf 8781388847497343172622) (lf 1007731) (lf 1007731))) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1007679) (lf 7084333445201925619756) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 85222217744406) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 1071953475719790624) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p40864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f647c883ca4c71cec39e8d20a4c30a94188525f815e03aa1dcc7250e990ede1dc83b70831497622e83c8a4b719dc014525990d2239211bc221006e0b2c11b5257815e046a92ac0af022d494e05780eea27f075c89f85f2841b18d410652518d8609ba8d0d1a10419219e201887710cd215e485885683e707540f9524f83b60754076524d8ae61cc2925c0af0231492611682a90051491e3d08730a40f12bc9038084a48b015c90d52438746096a920c457090148fe179871ca47b006c33c523b8d6212ba91cc6bf0e3948de03184b0a46b01540318f1ea4670d6c20c52318816105c173522f84561afc33c508780aa015c843522d8f521062915c223075601f4914c25b244f047c3ed5225a44a2b7c39c8ad8a44b1cec39e8b16a4470204410c8212443244c3ee48479202211a90fc6c904b2487608f88de90872444421520385aa480c040521b895e48660409207910a480e48887da915f246c172c90b115d0b8657d8a8d04262a9216ac22305a90b6e31b87be85ab20ac442825b0eb612c2169c6970f1e1bfc38087a905ca483416a82db05a61064394874b0696481a16ac6970f1e1bfc172920d0e020b842048413054e0b5438e8669240508ee11091750475485e2e087be922f112c23947d1922e1f44465863ea42b108423a490992361ddc3e9c7d31211484e2118786a4232444442520d8bca17c429142e185ca1ea434b878f0e020b84906520f844208da170c69705c2106439483810e994836173843908661d4c903c5c30f7d1f1e43d87c722bf238436447878efa1e1a172c7a70d2e1e3c37f870105ba039c171851901aa147c172915f0be647f42c4874aa2bf076490386750cee457c014520b864e1c728afc6692412023c14b829b07e20fcc8af85c70f7d1e163be8784a413098438e5207882a480e3a5874d0b22480c1c652058d661b32901c5c307de1efa900c681099a127a8ffc7f5104547f639385f2a3f70dcc341803b047147e63a4879a81eb18d423387b281e303c400780f4a247117c89151eda3da18fa8fbc6310ed21ec28fac1d108a6040c10051c9889647228f9c7450e8219e28f8c42d0dd21e2a8f7c64123db11dc8f5c8cf11a221ca8f4c1d70419479631691e4a3cf17dc31e51e58f76478e22d87b2a3c316848be8816a3bf18643ce448b8f361e7439286970cf112262458405091147763ee91db80161f1c3e251d98dba13fa2d8c0750b61455e1a091568b6312342d886c10979475e23287b4a3ab1a0c11b51b5891a46d28e9c4610f5d47462d584baa39f0f1c8de51cd86c610628e5c35b079547262118476a38f0ad41a951bb891a46ea8e2c4d72361470e48987fe91e3244447851c19bce17ca440c8c7110146fe4898820a37b1c943b551bb8b5a135c25b51b989b246de35b91b0a36b16b426b84ba9053053c20c47cf8f9e20a205cc1db017145fe8bf8812a367123425b51b1891a12e28d7c6c5065146a624691a8903708fc01447d9903619043ec88d298ab18242fe8c548303060440948198a8e1f5440c51ad86260a728d5c26f0d7e1b0c3da51a98d8a12e28d3c22b04dd469621f81f08303248c4644171830205c401451a382da05ec01441f18c2e07c28d0c1510831467e24684bca33b460c320519b87e610cc1a58480a2f307548bc519984561b1413751978b8e34b28cac87d0feb24043fa51939aa21eec689517783aa45da44dc923113546460b2918f90fe200647a880091db2404476518d8e4a1d2a428c7d910a1462e307843d0f394626489887aa30f000434386ef093e23b4480887ca30b2324459c9231165227e40588ca8fab1f5444f4839923220e28c1d11911954606459917f9246245245cc8d1117145f63e988b6a2f722e44688858a2d707548b551798c3645de21a81f289070d1424151759102231c41351738c3214a2407c61b101d45c6427890b101945ae30e916aa2df21ec48988e0a2db075c0ed8118a2d7110c0f951698e7610a43c451678dae1c028b2c34522a9458e1538328a2c31ad4366515f8d261d3433486cca2bb1f5c48f515b81761b8c8a85159a232452a8abc4330901452e213914aa2ab0fcc2405153845a08bc20c5151854e0bb28a7c0f70661453622086fd0f3d44963be9124a2971df4304873b0f1145262249126a28f44b423a514590da202e48c880aa28744b42395141847a10e41734c398846107c61c513f82a60832426c919109944f624784910be525064a18941005144ee2b88586a27315c42d0513781ce091c177513586b644ce1538439083144c60e7860903c544be3be83dd0e7611cc3c3912da23221b2895c43b02ea11e2580cb0102062a6a62dc44b0892316a894c31108020ec2893c357076144963048788a247075c0d2820ca2431acc88fc6930d99447640f811f922220aa08ec11d002e047a46ac86b08e521d63ec88748f871f0c46a865a908323e4420483f924620fa0a6c14d0051083e0eb820ea237090c14e51199232245a88bc86b222b248c409511381760bb2888c3ed08621202887c43905d1203e0ea80e9087e07ca3ebc7d7101d4436337865f0886187423c81f10f3e05d43a841f183aa05dc0f8447b8cde199c0eb820d034e06943b5447983aa07c21fac47b07ea11e2885c1cf0bfa108410c81e28c8b0744312844d03fd190e32285cb0c85442637084170be5) (q (ReplayFast.packedGroup 6 0x7ba96ec65f0e394b6e5418af1086a07b296ac28325aa4b2a96cc2590676210e421882aa5af102419352d59fc613a4824905f0742061c149905308de02745788ae325a711541e4840709014b2e0df8fc2a593244440146578cae194c962c3a104b5490e1119242a53b1b44377527d8e5a106290bc5bf0ed5480e0a28198a3a31f6c041506f8d6e123426e927c90bb19ac336802887bf0bcc08d43c587564a34958929d11190f062c29072858f123435a84dd23a109be83682c706b209ba17cc3c1078a1062137c65320c6015c9019063258a41d402b906f006602043f188c7106609bc82492cb2562414c1d1829120bd09be13e905300ae00cc040828120be08ac3f188c710920f7c13782f305f10f7e13e905300ae00cc04087e3118e21743ee891310f641bc140905f006619ec36683990d1641cc33d90770f1e485c33786ff0a0212742be870925920d9c1ef52178f1e1d3490b836708d20f7a962d2c520c54b2e32b86530fc6231c419825905e64b2a962c05720de194c019924501021f743f287e30fb6244c43488c712221f144478833100612c42ca92c520924adc39292d2a58b00cc96292d38d1641ca962c67b0cae1c943b5839904be0f1c7e192c5028a3e942c88e3f20ed41be343906ea4071ae435a904920ea00cc90148d79226235c32d52178f1e485c3a552d18eba01fa967c0af024a046a966c1c11f850b1e8368359058d4b2e17f82d520e14b1e111805524871abc92152c38dae1c0a960c4650831021e0428001010d390e01984a085ab1b5c38e42c7a0da0b54163470d856a1c0a16ad0631c86417c140904900661ac41118057258609641798081248a1f743f287db122621a448888d7111e0b5483a86b5256e19bc38f865b0e1a4b02961c057257720ac48887db257300cc0404e4380ae00cc04087dd0fca1f8c3ed891310d2231c48888d7111e20cc721904904461ac491d825905aa41d435a92b70e3e196c38692ae9c87015c01980810fc6231c424885d0fca21a444787dd122621ec348822b0d72390c1cc83db04de09f41799053066e0ad424f85010e0619bc36b90710d5212c483b875b257241d2721c0330d22128424f857d0a02390c83a876f20e641dc3c79221a52a1bfa721c27d20a600cc34884a10afa41dc71f90730e7a4b3a71fc7250f1e1d2a163d06d06b20b1a47bc22304b61aac95d4813855e10623aed22110f511ae11186af0756096a1acc6b70603123426e84b8858f41bc836906300ae00cc04087e50fc621a4463888f10661d741cc92b120920b1c82f83bd077641d49468fc2858f41b402b803301021f94434888f25863f0c9469075058e1aa495742c780ae41b401980810fca21a444792c31f864a343f188c710661d741cc92b120921f6c48888031092217447b87dd122621ec92284b10b320b1a17cd2c906750b1e83a906d0d720e647218e3f04fa097c829907725964b348398775120a248c3d0881310be41c42a1871105f20c04163846b08de100c100814b03250b1e7218e3f07be0cf41b382c7258e100c0fb835903254b3696692cfa5920f7a966c73d09414b0e02b803301021f8c46388330eba0e649589049109221743f2886911ee4b0c83a86ad0ede4914839827d20a61ae41cc81a51fc611bc1ef836704be4b1e96390710a860cf47be82c9024202bc7a652c78d261c74366866f258d4b2e36786d125831c7483852b184461ac412d475d80ae00cc04087e510d223dc447875d1f864a3483a92c125611d763f188c710921f9443488f70fba244c46b87db12224b2c82f92cd0eba0a0482452cd8fca21a447b92c325634ac482452cba59641d435682d5209209f482992c90d7208ac13e905304de0bcc19d52cb8d6a4b0c2d790490ed6088c358871f0cb61b4495752c988de3f8a963c5c50ea14b160c9800b03ee029407d81211ef94b0635c822b25814b0e35c822b078e4b0613782f320ee1e8483886d10d521c423aed0750d62088c3ee87e50fc6244c43488c711ae223c41984b104b609643ae82f30cb61b3c36890710d661c7295fc4670c6a1ec2914c223074248a404252b18d6a4ac295ec2fd04b14aee3d09070a5731dac3d0859520e21aa425852b784461ac412d84b1073216543b552b585e60482958c6b104461f743f287e3122621a446388d7111e20cc25882590b2a0bcc95852b3911a4a7412c52b18ed619bc38f871d0cb61b4483852afa0e24ab63d09076a557237c36452a988ce4a9e31a91e8a54b020c951c7e510d2239436452a184460e840c9927104b54a7e3b586bb23c94a764638832a537130c364529985fe096294bc701252b19bc3a552938f2a1062948c37702c94a3e1b38750a4df01dc8d4400380a60664001808291170eac93b419589620654937888aa51b1ab42cd84b0a517020c944c8c70fc50f46360806b09750f3e1e7840d07a14a1e020812324a54a1602c81f9032947ee11091faa4ef088c93b528388b64442940c22305fa0964082927f905e1fe648087f8a4fb16b425d527b8446096493cd227010549de352805f04b512d624684b4a4eb088c0a283a104b649ce0cc9271906249be47a8806a4db01c425c43978486060c1c9c397080e0e4a935c5ab096949a6211841d083e305a933c5df0ea711843d8474f889a18948f647098ea619843a747058e12197c3825265923a) (ReplayFast.packedGroup 6 0x93225dc48d09750d9611783648af712442bd420b83ae082a108c1d7042108260eb82089c8310bc89248b788c247da456c0772331195630c914c837b01740318f78832b104c20783ca810b1954831819500c6412404288ad037a390482f4713833a00a232ac8ad010a12de033848d09be16b425b42f18caa1c4a175c2eb08120bc2042d071115a02140348fc300c222dc8315071915a02140348195116f1b1426f91b0810b22dc0424ef78bba100c77b88c2810b3f0c824905f010a017c0ca88ad07a24b32829c4df1fc701ac7d2c6bd23610f4626f848d0b560f42720ce4101093df622e91349e9b211c19d4ef791a221920cac195038a22b241ac869106939063b890750d8616bc83948e589fa149a45bc1c911591f1609481188b37088c17f921e864348743644195915a07240429063098622b40ca92ca841b177445b85a0832b417c83188ad041a41240348194841b021435192ad106a21a44728681253506567d2814520be021483186a3115a02747f1819504f6412411192ad254220b40fb81f912263df43e2803d0016029408c4195915a3f8c051809d1f4a417c04290630d8e414c14c846f1dee06547f181871c823df40fc8af125d62a6a0cac8ad013a05140c380af1e9a06541908e41041a04620cac22b010a1a8c928925520ea07dc2cd81949e9b097c92b4ef79fc63e947208f4d03be4b6a456cef7010a1344001482b8d8249aa403c8cb0fc3246445643bda28a11c20b1c6c3077a46f20a9d1fd0be6054c2bd4003810a3bdc3f08595261216ac83a85ad1f861dc482f816320a609e4824888b075620ac418891111ea1f6c40380028fc7088c18582588fc31f847e181c120e11f869869309010a1f943f18869118e239441992c520921a94445927720ea0e6436087e0a58b41c40b1827920a541c682f90712619096e111825aa55b088c35292c4a0e31f9443488e5010a1dc483a92ad260641c2987c43d08314ace11192f106164aca984d06326124c360438ef6a613021435187e510d22394984530b8d760b52984c085260f1a04364529990d21f940435073878e02143b9876b0e4a41ca71fc6971c7d22fe1119298916f22dc48588bea60b1a9495e53038d021a7c36447e1a37a1f82966c77120e949660178082897b123436285ad0979058e19980850d8e0a840b192cc8fc341cc33f86c882c73bdc0298333010a1b1c14d8163097e1f8424680770d8a00cc04187e510d2239492c90750b5612f292cc0850d0212fc35086c890071b5c3ffc78f0dfd1f860b184bf1dee014c19980850d8e0a8414d90630d461f8494684b120ea165436183bd0ffd058e77b8333010a1b1c150829b02c60e644019302910b49643f2480380a6021435184cb0fc24a3425890750b2a1b0c3ffd1bd20e619fc0e38fa5005e4a923f0c0850996221448887db010d058e02981c71f4a00bc0a2816320c6123403b86c5097616540cc880711ea1f8403e4163838e3e940a2802f00a6021435184cb01060fc41f983eb0fba1f943ed8fe319b2325c489886912221ffc4478803251a12c40c990750b2a084c36191bd02c61cf48395303a4de418a93ac6b720ef12fc8d8506f80ea41ba2c5c58b0be541b602f927489731adc137c48d09710216137906d0d6e021425f848d20ee12e603584b8a0ef41dc8248ef700aa09bc98180751f8600cc98290750d5e48aa982c08520da09bc35b848d097e49aa981c26f010a12fc8db906ca0ef41b413786b7091a021425f9076a603123483bc077097123ae48988ea84df418c83b826e8fef24443fb48f3920223ca83bd06d052a41da97fc2c90d0e144c94e527380ae05149395077a0ee3bda97ec84306714b6600f8120a4e70eac2cd927325614abe11192d884df418c836826f255e0a4c77b52f9905624443ed807ca55f41dc8315291897e1b32137d291255e3bdc0df826ea5ef18b4328426fa5224abc77b904920be018c8368fc325c620b448987ff25ee09bc97c52fb85920f0628980c884df1a4c83983c1007a09ba97bd2912092018c82f8fc3255e3bdc35892f720ea166c93a92f9838a3e9297bc085097e458483652af80f60a5a948d06d20ee0a0c77b5077898a021247bc6b90d99217e491885f080521ee40388f50fc109be0a29290810b41b4137887b11ee01c47be806b1dee01dc824804f003a02141489052810b137435b80850fc6231c41992bd0d5e49ac83a48f780ea01ac03b8ef7009e412482f8fc3074248a435790750066020c3f188c7106623dc83b487b84de41b4957829520da21ec13752e588720e5295ec223257921ee95781c120c64b948248ef7255e013c0198083038e3e940198fc30d621f743f287e3122621a4463887b111e20cc94684b120ea165435a92b1073246f4974907287831a4c1e052e585024abe04790631dee417c02792af00e601b48248f7d00661ac493d808305e60c2c3f287e320e221a446386b3111e20cc25892432562165483a83990e3a19bc3b552af8066417c0278fc325ca41247e18033009e01bc7be807f0fca21a4447928d25e24abc83a52f58d224b0a979c3770b0a0592978c6a90a8612ba977c10324894bb6337871ca5d7116410452e98d164b9e2c284a0a5cb020c91392e387424ac296ac48d0d6e138425c426fa0da09bc77b829525a94b862578889820e1fe444452df8c2e))) (q (ReplayFast.packedGroup 6 0x131c36444b98fe20322052d06d037e3f6c052828d20f61a3c141909709724cd441691bf266e414a063c4c12291029687e80a521c6130c06340a5814a425c03490fd262a43c427291a8818f43f4883931521e2193c063812b267d031e7cb90fd220e4c54878864f09ca1a0499f81311ec240dc01c80a70ac6140424f887d0fea031c0ef90528f8f1f1c24f40a5a1fa4d0498a90f1014a42c40958f97206e11bc9915341a1fa441c98a90f10c9e4cfe272856aa677019409180af26214c5699d907b262a09d484b533d88de0cf298ac4b9099a4c1c46f811f266a4c5299dc4b9099a4c1c47091bf23f6414e0e28fb4897312e487e869f0d46440482990e2897312e41419096897313a435884b8a67300dc160920ea66f00f41b98238a66b017c1d0825aa66710e48a8533181c21492997c1a102ad4cb605382c1006e0164110814503be0314995c7c10fe14ca644187cf04714c9e03186b1117d4c9686683731f694c8e02d82fd0d4a4aba990d285206d4c7e3529316a63b1a3c907917509414c6e8af88d0a62b06fc7ed40a5814a4c72571c3cf07422b8a959c68322bf46fc8af40a5850a41ec34781c9219a07147da803d06e608e440f92c9014a3e5c02d81bf206e3f6c0fc92b2897312e4871525580d64b52836c1c921990296032829304f60a3c87e9097219a4c7c92a906d0149495625f80a4904b200441240a5814a0a4c87e40a582524c547b08039038a07240df8fb5219a3f6c0a2827b212e0f3c111805f255a20b48ed80a52636495298fc6a5263b09ec84b531b80ca139426f90f121c63f049888878a62b4c54878827b050a425c83d86a5099a4c5a98cc1750876186c23c5315815e04a4032931522021a7c272827b212e0a3c14290cd20f6019498b906d8986438c0df81c523663f6c7da859520d94c5e01f86830d9223848c491bf093e483c28082b5250d4c5618c811aa0cb1a94832452b90aa0ec223ec7bf08fa1ed2292c5250bc614aa989c6b100c60bfc299888ea6231ac4031811f07be09628b7c3230d7e469a2c7d16f1f81162e2c7858a832705140c951cf8d86473a7bdc0a31ef54c361f48480a5bf0b5c36d92de9113017489a830311114c261ad838ca60b0abc33c504fa09e1dc482c52f186062b1a975c6670dfd4b8e36f92df81620aca96dc50310c94b3635982d4a597495c7e051958d0e029c01c82c90192465424f52c58c363e8a95bc50b24014ace0a283a103254ac62308418a543183c3cb529b881207ca938c05f255946ae35e919ea293016c8a45065a3ee476282ec467208f18d41074fe18c1a14827e0c039235522a6340859a8ff710141e947c98f92041a2abc1070aae1fec4544f7b813a3dec5814fa3886a11e27bdc1bf010a4944832828324a202747e08f7b1fc207e483281c9038a016494d85351f4641748238293028a0e84828819305fa49c412a529ba4d62a7a7f0c4c11fc14a5e576819116314a0656b83dd15e949fe329849e9f8313047e047c98ff21f22936c5ed0a4549ae31a820aa4af229c43e525587420274571525180d646ca91dc06b121548ae27e80b8a43f38f42f9521d8a1a127a7bdc4c11ef545be8b79306a3ef487498350658982133483251f5a60e1a0401e88e1231212828f8c6a3095d476602d9304a3ab1a9412c51bb8d221b328d5c50d2401223e4479072a2d3032c0145149a3321ac417e888e924718bc10749198c2207ba489c10724fe0962447c88f106a0962005c8010015244636284ba92171adc25d490381f2476a480c063256d23fe2fe863e82a744f40a948fd80a648aa47dc05b250123e602a927a8e9f085c3a7459b8d4a166a47ac6a925650b4e36b82d291cf08ac8d548dd80a24c1246dc0552579195e02f8656878b018c1e248d980c64b8a468c22123a9233e3be91f083c7073c0f1420183a208023c6c77d0f1908d61108234846708841194239844208e20f2c1cf03c9079e0e781e683c3073c0f048c787ae4522101c1d1040507fe0e881fe83fb07440fe425d8446097212ac22304a90966111825884af088c12b48778efa45a23c4c77d0f111e2e3be878a8fdb21dc3f6485b90ee216a408c8771021218e46888628fd723443f5489991a2233a434c8d111311fee43487fa8fcb21a43f244f9918e13e23e6c8c70f992236463888c8f9723e43e5489791f2225a448c8f91121230648588c0909f242c4274861923221823f4c9190fd1225648c88949187248c46146d592461b52432c92310c91f9e49187e690a7248c42948c591ea240a453c901114d2076480881c8fe7244c3f947c192221f02391c8ff0e45230e47d8722918323f439146d591ce1b5232dc8dd0cb522f646d865a9177236432d45dd918a1772449c8c10bb9219645d85dc90c7230c2ee4861917a177227cc89309f1100e43284028fdf218c20147e990c2100a056c7e901591f9e3f380ac8fdb1fbc05647eb8fda02b23e5c7eb0159002e3e5800a8f931f2400547c18f82002a3e6c7cd001546d63c78697252d466635880630a6a12ba8abc1d525bd453635e84b4a26b0174978512580c64ac283ac48d24d908de3448236a0e7018c91d5071891e4762831c62b23e9417e22b9156a09301d48dd4fc380ea46d20abc1d902ad0ace11682b289ff123c27f4645842e19120f6c1d503d907be0ea81ee83eb07540fa424d8452) (q (ReplayFast.packedGroup 6 0x47c95e825921620bcc1a982b5238e08cc83d51c7814a3cdc7da802f1f2e014403e87dd0fe60ad416c8f61014e1434064423386e608ca182c6d521623ed40a480a51e6e03f4866802f1f2e1a0487e92cf0fba1f6c14391bf023e41ec182837305e6471a99fd38f04094b3e0528f3700a24b3a182d301212e029479b8f9700a20c1412c46d59f6a029479b80fd219a4c0484b802f1f2e014417e939500fa43f43ed811f257a0c1612a86b10742438c7ed84d9264505260528f371f6a00bc980909701fa43347cb805100fa1f6c08f814921fa0c1485882fd0daa4af2990d33f21c50c160a490fd014a3cdc7da802f2602425c07e90cd1f2e014403e87db023e1f748df830505e6096436ac25507423f6c35886d49187466436ad06f21c50c161a98287056a483c83d4149814a3cdc7da802f2602425c07e90cd1f2e014403e87db023e1f748df86a523f64e548ea825b20f642c4179835307b20f6c11e8ad081fb3ed49a790fd2602425c35280a51e6e0f5401782231f2e0144102870b1d624e6404087dd0fb6462408f92c923aa096c182830901fa438c99090f102920e9c34084a1093e16142bf85030eee241436a88c30f8505267cb934f21fa029479b802f00a24c0484b939901021f6c08f91d504460f54352825b061203f487182050d7a3f6c03a938481fb00bc02880810fb648443ee92450962150407e91db028a05240a383b122f745ec2d05321840a1af426b8fc3096a3f6c2ca814526414e660528f37005e014410284bf09a6132c87890e30d7a3f0c25a8fdb0b2a051403e87db25924c829cad301212e029479b802f1f2e014497c91d8a71f1af47e1534f814a3cdc0178f9700a201f49809097014a3cdc145907b005e3e5c02887db023e0a4485892bd269e1ac488190e30d26081426e9204a69f1a341bc807d104208e2980d38f21fa029479b8f9700a24c048819399014a3cdc01992cf0fba46fc38a934ea603029479b80331f2e014498090b1040a1afc9c790fd273601fc3ee91bf04ee41ec34793391ec24e3c87e93950d1e4d3a9cac0a51e6e00cc7cb8051040a1afc9c790fd273601fc3ef881d0fba46fc8c4849f0a024e3c87e86932602081435f80a50d9a09dc271907b241e0ad49ca939d827e03c29cdc69325214e5698090b1271e43f49ca8fdb1f2e077481b81f9043611bc9ccc28121994e569c790fd1f2e4e549a780a51e6e0144018807d0fba46fc9cbc68f04714e569c790fd050243340dd8fb506e64d3a9c9d2e7266e41ea9c8c64f0ad14b9e33d869b25cd4e3e10286bf271e438c03b919f0b7e46c29c7c6a3014a3cdc26593011f2e01447568eb100661a0404092450fba1f6c29a853d0a82462490890f1093e12c428093630176441c9c6c64f026e15a29c5c68326714e2622a9110a70f02cc83853858b5a467a9c1c84706714e0635184cb00624df634192a4a6c31b7c1595301a60209f487e5301840a1afc7cb80a51e6e4df49b084bf09964c048715361814a3cdc0289360a6ff00c40405361814a4d8479b537da6fa09c483d537d840a0c540528f370d7e1a0c01887dd237e08e41b38279219a1c5488191fb1f6a081438e859126f719bc32f8750a2bf1a0c34f915f26714de6016937780a202029bac02d01014dce016869f254944062d485a50be5081610290fd014a3cdc2689100904b209411c53718d3e4daa9b7c501093d4406880820521fa1a7c0528f37010e4db694488e3260d4dae364936991c64d9e9448086a6cb1a0495253638d024d729b0c08326bf02940198f368cb31a3c24f920f0a020ad49294205814a3cdc32c90e3098a440432c90e30d52029479b8057040a42c47568eb100664914040853b0a7e14cc3ee87db231246fc08f9211117e12c484b827720f61a3c99c935d8942127c2ff85710a2a225c449534f84ee41ea90dc1990b2a467a45fc6ab117d196632c807106b119667cb80a51e6e00cc0528f372202014496787db2422486c32c90e2a43741b489a47178d56236a38ac37526b919660528f3700a2081485892cf0fb64404181921b11e21c5432c8716a437440429c921b09b243c2967c0a500fa3cda90dc0a51e6e081485880512202150c87191b700ee01f484b87db0d56047c46d4205a202029479b934f259e3d84016827d212e1aac102921b1f2e0c2c9add2f904b14c8e03a91b6a437029479b906d21c64d049914205a20209f484b8291219a029479b92cf1ec200b49a7921b21e24d147cb812d04094d4e28082078d1e127a102d1010d56029479b808124521f6c7ed811f04b20bcc08e8207040a1ed29a0c6b726814d16355802d2689486e880827d212e1aac143907b014a3cdc9678f61005a4d6c9a3921b26a54d763468238a6b712fc0528f37259e3d84016934f01024d663ee918926af1a3c90e46e189f61b829aac35b07994d4e8718f9726a31adc83a534f814a3cdc02a827d212d20964128164a69b1aac12c52cfa20209f484b86ab014a3cdc02a828720f60a44866934d04b24cd4179830b1fb64b3c7cb534d814a3cdc01892f8a6974a2403e52cf80da4b3a8e3d1c70465223e179888ea6930bcc93d53478d5601549a2c30b24f54d0e354853324894d0626c9074a67f41bc7ed52e7a5ce440a991c4cf21e14c56354921b80ae00b4299921aa0db02942628f36a0a7014490c91348fe3) (ReplayFast.packedGroup 6 0x152296cc17d07214b3e037802899671ce439d8cb2a55b0194090528f923e4a1644c863ca47f0384176523b8c0221da916c62f2245471e93282cca38710dc83d4f6188c63d82881c6e305d943f633386cca1e3446443b50e38c021ce43c450cd8e723902858c6e9171d425e22d8484a0f70d24836c457090d3f6e2c485f28b47129c2d14fc586ae217a7dac4250bfe030c7cbc16103cd3d8608889229daf0d4476b4f3786a21eec76bc3f309113ac627f85f29d5b03740f948c18d2e1d3433786fe91431eec1f484888fdf2e740618b2e8fdb097c19347eb8206311a3eac61103e51f2e03a91b28d9f11541f4848489ef13dc367806300c23b5a367c4f71e02017c76c44f780a6015402b8fc488071a3c99c42bf89c248ea102c8c3266d07ae023818503aa07ac2f940ad810608843ee87db237e047c908920f224a12bc25882bf056e0ea41d3818d0fde476c27b87ca8013081400480ad0daa438c201827d05221b3c84b90cd0fb6047c46c46cf8faa4d7c7cb40a5840a002405686d521c6100c3ea935f0fd61acc0528f3701061f6c08f86cf0e3a197c36647378d2a48120a6c06d02991b3e3f58009040a0bcc191909704371ac412c40ad88061b2c25f82050d6600240528f37006602b4858831905220a1c866907b0d1e1c743378f970fba46248df84a10e2a08e42be928f220502b60528f370066100c25f87eb040a1acc00480f71d5a3ac43f690e3043601bc03690971fb6088c358906d0fba1f6c8c491bf023e484446c912504b241cc25890cd031a0e9c17982f50b2e0a2c8ed871d09c641ec27b86cf21e21a3c46b9357094208e439b88c10159086e3f690e3014a3cdc01984bf0fd600241028ead1d62086c83d868f206e3d8405788a11fb641b43ee87db231246fc08f9211093e128490782390bfe109415b8fb5024e43c428190fd212e1ac4892907309620ea41ab86270ae23bda87ec32308da048423092a69f6b00247da8204a0db12fc7cbc7eb1f2d40de91193389143086c450907a9f6b4c4408d8323212d228634780a51e6e00cc25f87eb01021f748df823903760704992421b8fda438c0528f370066100c25f87eb040a1acc004822904ee0a2c7cb9097219a1f6c3ef86b1023e484440e933504b2096c2588fdb05e60e642ca871d220e19c40fb903708de086c4508f61009202bc38948a1880609dc84b828b219a047c35893351fb6077c0dd8fb48fdb137420147eb8806029479b805300ae4c82201c205014a3cdc201804f00a6015402b8fdb212e438c35f93848c77053c1b244038806438c10286bd001201c48cf85bf0da9100e0528f370066100a236c06f22dd100e87e80a51e6e132c7cb928911c641b210fc4f70fda1fac45085dd0806152431d846d043d441e03692d9036d41b60528f3721fa132c35193069f2f02940418f3690831a0c01887dd0fb646fc08f88d10472475421282a51081240e01892232715230e9b3882690831a9402a91d504b60d5c227831110821fba449c62d0f611f560048205097e1b5483690e28dab01c47d245998b32165c0c68233a312015411180330d02476c250849f09ee17fc2a4802f8faa224a004c02f038e00bc0dd90cd0012029479b8f9700a200cc04087db2592047c98090971fb623641d09229255a438c34e90fd206e07e40cd84dd0b2a12d2004c205014a3cdc26890fd0d66131487184bf096a16548378fdb2602425c7cb805104661f6c3fb92c9206e07e4942819b00120e8408290cd05fa0a44858447f8312476a119c0a51e6e00cc7cb819380a201f20b3c85f106e0b3a0a4d23f04b103f633492ec805f4c0484b80a51e6e3e5c0288fb5005e03f4866807d03263f6c4818f97014a3cdc0289301212e3ed401780fd219a052403e81931fb61f6c908811f0fba470c95e90b1046643f40b390f1099e230a0b3c2050d66029479b802f026640dc7b081df02ce440c349830589c61b320b3c58506ee059a119d301212e029479b80fd219a3ed40178f9700a2052403e87db023e4af4858825b04b2064c7ed87df103a13441ed823321e204cc99f90371ec2438c0ef92ef043508ce07e90cd014a3cdc7da802f2602425c7cb805100fa134434091070fba4624250858522061f6c08f91bf23f641ec973825905e64af485882051d5e3f048e38f6100924b8c1268305071248b20a4cfb5014a3cdc07e90cd2602425c0178f9700a2052411986d521e201f43ee87db2312047c9a792bd21624b3c87e829d1f8211fc7b052cf814a3cdc017805100fa1f748df8287259e41ea9a7cf97014a3cdc0289301212e3ed401780fd219a01f40c98fdb12071ac435290e320de43f20c9c7db2592047c3ee82230742051412a890303251b5636a90b11f6a029479b80fd219a00bc7cb805100fa1f748c4934f20f64e3c14390fca71f029479b802f09a21a0424f91070a024e429a7c7dd237e029479b802f259f0dcc9cb447f8fba46fc8c480a51e6e00bc23f867b0d2a4e4c26890fc88ff01243ee82051d5e09342188345050e4b8c87e8305220e11fc20c4305a37e46240528f37005e13443409393094209342c28381220508ce15a814908d23ed40528f372602425c0178f9700a201f43ef8847046642c417e833684670d2c0a4cfb5014a3cdc07e90cd2602425c0178f9700a20524329830521e201f43ee87db237e)))) (q (q (ReplayFast.packedGroup 6 0xb0c1648db9045200a4294944b2886292aa25c2c9091a37046dd944b00c61ac4a1d8d8b006651362629348a89719c43359449882e1044905534983b6075c9a48120a88f102c20b82ed03b2076c4e39445939200a24dfc44d08e926f60ec81db137a26fc01454438a16144c6e15441813a45b24e0c1d7138226fc4c281030a2636c2a1dc12b22d922360ec81db1b8e223401482291c8e0b04205841705da271a446c40b082e0bb4a1c8e591b8e1c2c0ed81d7091a3a2401c86b100c6223472382c10d1e483ca1d881e911b39642468e8900c61ac401c866303b6075c126888d1d3e0a346d384c501021f6ca1dc11f257a26a612c92b51bc9223672c848d1d12018c35880391b0a105c0e681d50822130c340943b2882220444684a1093e3f0425784b10bfe141c2b8862710c222742a480f705fa0c9c4b280c31351510603186b103b6075c41988e323b209643f88de505e63a54a1fc12b022d50ee2468e8909861b1c72c80630072369c14f8383070a02046fc8eab0fba4624974543983b2076c11580292872371ca1d8e4704e609dc73e8e9f0ee23acc3d08eaea87700e416089bb93763a7c3478039091a3a241418da7098a50ea4ddc931091a3a2426188d11376209c05092891b4e50f602b8080a87350e4a1b543b80ae40daa1cc2c3139150de246943705922722a1bcdc11b721a1c13a82771b16371401984d100ae50d635192a4a86707640ed89a9134e00a2a18c2c31b714a2e0ed81d90d3e08ac9b58029091a370426182750d92362c471803300ae4a2a9b5c0451b1613449b551f98c2a10f48fc542f81860792a16c25f07d60a7aa15c5fb228e1e2aa14c6dd0be5509e8b5804727d50e2e1c59396a84b0ab41965423891e14829e9c5f927a550863a187470cf1507e22f8633036a47a2a0ec6690cba1d42a0dc45f034a0822a0cc633034e47a2a0ac45f0366082244fc89f0c7d502e1009409830218fa9faca81042a2a62792cf25098a434a9f7c4c1099e3c3a9d0c4430f3504069f78bd902024e829ebc61d27ad4fae30e9408a7434e8468453d182ea0e4a7abc41f066a3d5a9cbc69b04994a3e30e940aa32f098414b432f87d6099414b432b865e103c1954fcf82ee455a7d7c43b27d5233e2fc928f119d04069f78bd9282a04027abc2a5059d04069f781011a1130e62b88864986f097c1e7410196062db49cb8101186e3d5c2de9411281a170c04e8d41196a1c2461c8d371a7650148718f131236021c3e9928927a21dec4718759260d04065818bd91a6630dc9cb864f02013d5ea088f569f0b1da49fa4c9787ba0f6c64b4101a82204047abc3dd1969040630894110abe170c0808f57232d040609881271e2a3e140fc810100663f3c03f81bb0fba50247d791890e124ba48684f57a2d63d5c3828513219d065612f81950651505e34a824ca6030f74980539f88ca1eca61bd3ef17b230dca08939ea82b084c6845413a2324332a08c6112255502e0ba9408986f4fbc5ec940b186d503e06f916aa81b183c31687b70ca1502e68482130c1e071c5b69409888611e2a03c44322d614748ef4c3787d64e5c5ec93ef273e3424934844d07aa07445818c37196a3504672877d06ae44bc69680df038e24629ecc0df03dd4e7e9cf8d08a25f1cec37493d9225e245448d885f109e0adaa02c73b0e7a34e2a01c45b0f764fdaa00c85310954fa630793e8a7df4fbc5ec430d907e0c329ffc5fb10ed4ff621b845b0f72121a9f7d3ef0f763b5c58153ef9a7e4ff41f993ef16054ff610a843516d9459622b9164a7271eec21b860f0f364e4c3dec4370f7a1b3a9fdc4370f394fe6308843508f2116c3dd81c709094fde21883ef09094f269e4891aa7eb06b41e653f3909e0dea9f8c45b0f7212129f7c351277d4fb622b834909014fae0ba81eca5df056497753db88ae4f6a7dac42b1f6a1cfc408892127b14fa63de879c8e571cac2bd53e78e5a18ea9f2c9091c814bde3dd92f6a7c7158c87945d586da079a28ac5150baa18f29f0c409080a101c12f83290f420f2a9efc35707b20dea9eec69b0d321e7a8bcc0df22f14f6e1a49110a7b31ba4302878ca7af110c3ce53cd8c0a233a41dc44303e10ff620f93cd10da11cc1fe83fb059e0df4427883aa79b20e442693cc856f100415b837aa7ab11cc1fd837ca7a713bc28a53d18e721dda9e7c6970ea219bc38153cd859e10041be53cb90a2243a9e4c2e50b0d4f1e0c385a0a78b09ac92e47cd8f9a22f2986c45526194f0e49090cca72f4e5c5ec53c1847a0d741c653bf88b61202066c0d901994ef611e838c819b033401453bb869a08f414b53b989fa148a9dbc8530eb6231a9dad1430f1122c642888b0a7670d5c9d8c73f271d4ebe3ee807ea75b44b43c553ab8c1e1e6a9d4c0e102814e9e3db879aa71f10a49c753a588a218a40c8875b04060ec440bc857102d4e8e2328326a72f2c0c9cb8d0904264e845b69399887e4e629d0c2171a7d4e7e1098b6c8aeb15d40ab539b902222c29ccc6111d594e5e2198b03069e116c8aa53958c56040c10153938b7a479422d862d0f621aec8de538f86fa213c48d8788a70b116c21987b9090e45ac30e82dd0f394d7e21786090dc61e2a9a7c17507214cfe3c782e8a64b08f41c7506d88660d04836532181ba45aa980c73d0eed4bbe3998390a5db03740f652e789de) (q (ReplayFast.packedGroup 6 0xbcc1918dbb0d624d6a002c33d111a00ac0028183238a015c35392fb1bc651441918e570d62513297dc0570cfa132ca1a52a3a696209a353c4c50d4d4a2e9519378a38b00ac89082c91d0e47143ee884506720bcca2881931bbd471633e91890a26134424f51218d7a4712424d289109137f62898c408307510c2f885e50a4e0b2403d840b082e0bb40c148ef80aa1a949a4450f897e134c36a8e86830705045594005867a223401581830d124ce4413928911de00141e0c05700f900163449339104e4a2441187f5059200ac6fe84bf00fa001402880c90a1e0f026fec6892672208c3fa82c9206e0014a2180c891df060c3449339104e4a2419e888d0056076c0eb91b91bfa40dc9bc805700aa377c4778e529bfb37f42629120a30f193c2b151218bca102c3cf86892672209c44082c90056105c1768e8d0be21794294851309461ce46214dfd8d124ce441187f5059200ac28980c9000a40dc25f91208783378436a8e8483070cf435982c9111a00ac205841705da17c42f283c10306012c34a82430a5237f48c383052885461e3598c0d223e12fc8ca8def00aa461a8cac1d5166e05842e28c3c9bfb17942f88529081607542f7879f0b26144c6068b37188630f439f81611bf9060e164802b0816105c17685e51c6e01548ca879f1c96144c03d85f10bca14a4621873b0e72013460681831879465634985130d661b3425f91878d0e306e968849e87830cf413b83c11377076c0eb88ef864604821e0c2c9111a00ac6eb80a711de1f743f983c091df00ac0c946a78a26465219ec417067a0bcc446840b05da1a9c01588ef1376362c0229431183636e271dd1bf108923be2f885e51b9236a416485290a26025455946a7882e104419e8329065a0bcc446802b11de50c43538c1b8d12483c600d383104523be20b8411067a0ca4196888d08160bb42f885e50a520bcc01588ef183638ec60082c906724d2c4244c01898a300271dc0810fbe211c19c82c90d0e4a2c13b8dc49837372416485130486097c1398c0d18360f6473f48ef800a23bc04387dd0fbe46243f988471c764bec6e44e3b80a6015c71d83390592370434386c5093e3f0ca214e3b8da236d41648513230d23be02b84bf180226ec4778e8a980312fc4778dc093770b2419c884511d64bfa477c6c520e91a9e01585f10bd617942f79431288a0ce44249289010e01f425f805728950cf6446840b082e0bb44779431137630043538d95067a50cc71b433d91de30043538d950816105c176888d137650c40159445234e51541408e3b28ae1f7c423833d08de385aa2cc6252815515e01585f10bd617942f794570102015c029921f20de3802a2bc02b0be217ac2f285ef097e01f402b8053243e38040d68910a8ab00ac6ca9445054239141dd8e0100a601f434f867d0be217ac2f285ef0fbe4a2442388e328721b246eb84bf0996512e83a921ea88b1a7436286b91c7a391402b867d09964a92353c6a70816105c176888d11de51144dd5109a8a204da353cc010816105c176888d11de26eca1885e50bd617c42f79109005636e46c58689241e207c08f86a71b76511e02a88be8d4f1b446dc86890056483c8df88e1103e0884009801508161054a238dc50d720a046df86a70f861c7c33c86931b960e3c1ba8c148d4f1a9c3548dcd058e3702a23c69f09a21b22600c40b082e0bb444688ef137650c46008db90d121b44015920f104623b442386ef288650fca1c8db0a87f076c0eb943e980317942f8888d0a52102c20b82ed11de26eca188c01288b08dc41188ed25fd50e618183389803076c0eb851318020c0c04a81171bad26eea188e490d12372411b8823104e1fd444089baa86f04848e049bb9b9200ac2f885e503ae14a42898c01172a127c4dd80991b5126ee2f885eb0bca17bc26284cf09a203247458e971d4203e49a091c091df2234205841705da17c40ea85e5009614a44778dc91bf6144c1648b3703be38aa477c5e50be214a4446840b082e0bb402580450056090c47789baa8670bfc355805526d70ce4421825891df0b240ea85130d0e4bfc6008b37181a23bc17f8881093e128c0b08def1b1e09dc2688df6937701140158d8b0d0e26ec6dd82771b8a1a7c9b549bb83b6075c17f86ab00aa096441992890242064c6d8488d8816105c17681d90822076c44689bb045208c4a1c8029288e50cc16494371b9236ec19482ff13d150ce24685e50be214a420b81d50822371c7548e8928660ca472c82ff13b2030c4b254338d5200e413a82771b4e3a7c26289c180ae4d924ddc88d0816105c17681d90822076ca259457286226ec194822b288926eea1881d903b650cca2a89c11d52391c17f80371cb208ac4dd8028938350cc0ed81d7024207640ed9453045627040145455a866076c0eb8dc9060604846d85431a8aa50c46e354578be21794294545585820b247235453a8a60c0c17e8e5aa8a717c42f585e50bde376417f91c0a8a3076c0eb8120a897102c20b82ed0be21794735944b1b79513e0908dda911b102c20b82ed0be217944468e6b1b7a50e4a25c5291c720b2c28989bca87336f473585f103b217940ed8229005214a424685130d0e00e47328949287228d424f80a1110636643f2943ca873130c2628e69051a3662446c88d0816105c17694390be207642f281db288e) (ReplayFast.packedGroup 6 0x362c08387ff1b46515c2c747ff8dae1b1c0ed81d72242367c35187a11b5a1ffca2d812105aa363435f805d251a12c46c885952705516ea2d806300ba365c1918d8ca8b707640eb928d096236442ca942d036d1ffe01c8681110e46248df849f27161db42808d951b561a643ff54578d3a1a843518dad1b3e16ae2d5919e82c716ac0b1544d9b5e1e3c3804de99b9a3934481915f00aa014475b8e5f137637a2a22d4450d7e1aec72f54459d6e1b0c72d4deb9bd61e846f44ebf80ae12c2741c7a11d053aee3d08dae9007200c75a8ebb0f423af2401c697288a3adc4018ebea88b1a5c3928e3f1d7239841e3c6d7245d0b1e7478e911c7e3a32083c2c71cd2041c1e3809909a23662739c6670e050f1e1638e69020e36f41e3804500864bfc71c8df11cce3f0444187cf23f6072473143c7858e39a40838681288a00ac1e08d99078e0204a268e630fba46240158e731ce2515ca2d804b1be24ba47378725070a1d42a2dc1c70099515e8c4802b28b539ce3ee918900561db47378e7328ae516e2be84a0a8af1e3c20b840b236a1c24a2ac24705cd51363ee918900561a04250857d289a1dc4738544d8ee639bc71f8e72878f07640eb805700aa014c7328e4f1c0a16b40db83c7077639c43b88e62a88b041c01582c71b7a0f0432e86990d2e39bca22804d1cd236642688e39289a209c38a9454a89b4a2444093571cce020402b80531cca3f0c70254459cde38e420585e5082a17bc0218df10b260e542c28379012a2b62083c1d903b6041c014866303b607640838029091a3994a2282c71cd2130c97f8d9900ae1a046de8039289a15f496884a0a89b51141638e690782076c0ec81070052496c6de944d1cde123473284c325fe366402b803901021f748c492e90ee637c4a2ac1c71cc5041ea2287f9058e39a46de822b1c9e515425f84c31cca3f0c89090751c0a39b46ed805f020d5156114822b05364bfe0eb84e525fd51363a5878f1ce5496e0ec81db0cea496aa22c3c1082e076420581db289a00a411486650ce60b9ca22544d9cce0b1c7348dbd0be207542f281d70a4614344b989931f8221f4453850d099a387410a8558858f36f42f881d90bca076c163944d0052123473294551cce148c28684c1146a13a40a08948a8ab0b1c3fc944f860a0f02a26c2c70ff20f04182840b082e08a4173867307821a44a22c5f10bca50d6291870290bb266c1098a268ff307640ed885c858f36f420b8411058e1acc35c86b71cda393c1948e65286a36640228043288a399c906850d0ff151160218df103aa50fc70e8ddb03be0c2c04a8a7aa86b018c0ed81d7098a4d14a2742c780560f046de841708160b1c021804b1b320b9c71c94351cda5114a25c3051ccd5116267931526ae3994441906f0fca38140298080a88712fc26e84e31cca4c5473354358d2217c42f286d723761c0c2718522858f0f0434882c70dae46ec27184e9241a0134a19c23f0e050b1e6f8802b078236f47369433008a36641828e67099e4c5473284dd058e09dc72743058d220c12a19c3c10d220134a18c4e90d991fe671c8df10816105404a82951cc60e341b98ad4858f0154837890b058e38142ca8e71028a37f41d5887b0331041e35580a70616096441787f9020e150c8d88e64a7070764208841503ae06dc0e083caa697075c97fc1011c3922360e08e62878300146de8e6b111a1a1c28983c1059638e40228d9900564bfc24f88830fca01140438d98a5ff12fc26884c525fe39a21e0c5e50be214a40028dbd1cd6144c446840b082e0bb41e08045009636649a5935b848630329a5cdf103aa2cdc8ca8161186630f426884c50b7239a44858e64878317942f88529000a36f47358513111a00ac205841705da0f0402681c71b3238e42898687046e209c1508881093e12fc26292ffa36e399233ec3cd234d0f060ea8b37008637c40ef8e1c800b2234205841705da00146e383c11b4e0114a18867ca5f71434559467d808637e40ea867d1c5149d60eb89a9820238a21e0c005111a371c01583c11d3e13444d492751d1223bc754930325f6237c362811f288e3962477d451064623bc72c52fb8d3e163c74a84d720e949d626881db03ae015c3518081251204849a488e31cb24c0c1918ea893530014446802b1b8e17942f8852907823a7c268807b1bca4de43ee91891f823a549c68eb287830f0425f84c5236e3a221e0c3c11c8e49d43ed811f25f64bfc74489a904ee39624d4c1db03ae1ac446d89a8a5ff0b1c0528277051639649218e7ca5f7015c0298e8920de383a93acdfd0102383c02b906f1d110f06201882725124bec74f927507823a2297dc403104e4a2426893790102457c6f280551d5251441918e58a4eb100c4138881251249d49bc93571bca4d0474a4dfd80a601f20c1c0a701910016002840b082e0bb40c1888c867b193c2434183867a060a33ec1df012629e219ec5e50be214a41648dfc8603388c2618e26830702646c54005867a223400281831b820c046e286bd00564484268867d1b864adc8c488e10d921a848cf85ab1b990c0619e80050306370435e83008307001419e888d030636c4262802b25f6371402b80810fba1f6c8df811f25fe09dc6dd86b125794bfe6dc86892862483c6dc51c580ae076c0eb8121064636ec353c6b12691060e02b802b28a2))) (q (ReplayFast.packedGroup 6 0x3a4c72b8055005a143426780810fba1f6c8c4811f093e194c46d825928be378a08cc02f020e046419e8dc51d42369401688491d4e46a472b8055117e20b441991bf2512020425f80611bc641dc3fc804b080639128d4c48d03b2076c11586c50052012c7228403104e4a2483b8de309ae018283bd07726f13a9e083802f067a3694424811909ae01846e28de31d4237dc75391a91cad3a9e0538051005a088c45f882d23b641240a28e0c909300bc19e81071b8a04641e0841708223a1ca2b82f306520cb41158e871b4a015c01681d903b61314a2d93711c4e02043ee9189237e100c72286991d4e09cc73d846f10920ad438287030f1e19c4751802925d2012c6fb545b83ae46baa2bc02f067a369408c8ea11b8a041c262888928a2378aa27c6b50f6947fe6dd8e5b1ca622246ec433d8816105c19e82e70232041c8ff827728a61044196822903b2076c11f8029026e24d29c0c32928a147fe2058417067a0b9c08c81db082e10440eb812104ee0ca2424c08710920cda19ec119078247fc9c08691082e104419e88f7065144262628e22867b04648ff9381289e44242058411067a15aaa27d451020e04dc9c85381820e105c208855d26e20cb49c0939195962bec9c6c33515714e06083841708220cb42058acb28a60a0424051ff89c60f0487ec69121fa1c0a064d1ff01914dc62ae916ca4e715743664e3ba23a096208cce3b0231421e018802d1b7135fe348920482330f046bf802f020e37146d2802d02323914201868f104e4a241dd903726f201546f189bb1cad0eee25f84c51f4a3a1a08ccda50d320eec08c869d0d7a1afc8438e5701021f6c9a4924682331b5c34c92c3023249cc02889bb1bc549ce34c92c30a021b5c38085eb082202043ee87db2312484424f86530d163a8c3c791211d0e3afc2ca871d0f62097c8de438b80960e2a08cc1d7023246ba923c11f11b6378a75cd2470f3535fe1e0802f020e105c20582b505ce1a641dd8d7f1c763ae46e251af8202389a75cc02d22423a1c02b8eb90d3a1fe435d86bf00963a9472b8df724e6020470687db270648442ca8ebe9d734484743802d0dae3a44752805701021f6c3ef9211108e1c7494682f31c1a0cdc0e08e2708de39ea748c7a11d4d38ee359944e8233105c20881db03ae157438e8119064d35fe01783c11afe36926f4cebb1b59372e0eb84aa9aff1acc18243bb897e3e941dd92051b490eee25f84c5240a3a1a017c02f077612fc7d284d10a7535ee26884cd1b450eee01784d1077516ae71d943887770eec01784bf020e362c6d48d9505824e2c411884728723634030853b8986367a1ddc02f097e041c20b841109a236a42618d9f00c23634196830303b60764114848d0052012c6c781d5169e090c62c8161190e16e48d94061882e10440ed81d7024246bc83a402f820e01842d583bb0a7600b40178d7b0e1a015c04087dd0fbe4a248c4884711c635fc98181370d02127c28093911d7135fe0ed81d722da04841798d7f020215742b081d503ae0ce419d9457056a030c3f78217171535fe9818e2a9af700bca2d49c1824204da44ec05100a63f0c6e9470d9d164da4981402f8b560eec0178061020e14ec01683c10d321c34890889d0d3a1afc7298055269202046ef87db023e237244ec6810dae00b438e87a11d1e22743ee9189093e14043b686ff0f1e3a3244ec02d26f202046ef80550646394a386d1211d210316280870c805f018408385ab077614ec01686a3248a015c04087db24223afc31387df108e1fdc08f87dd0fe646241e086d70e161a642a586810942127c2ff85710a02141c38186ff056a227401780a711ba03144e086bf0e3a0bcc19b810504264e3471a49c19cc21e843c78e5f0eda3972017c1cd0a9235ec017489d8e1607340ed81d701ee04849a48549064622746bf88608a77372c1e043bb8b56041c03086c70a7600b44e083bb09ae1ffe8d4829a8a7736e4341853b22424dc46e445ab820e01841e093810ffe372c6dc8683010e4a2447186c90d3a1a842d58de8a7030184a3085f10bca076c0ec93810a460f0434c8229091a00a4a2d86d72865517e1799450a8b7516c0305381820e01849c0808528be01828b7c7dd23123f021ddc6c70be217ac2f285ef243e240c8af805500a2014c7458e531bbe38248b783bb05415186016945f1d0a270635189c0a8bf3f0494cd2991105517605e87c0a8b74da498193070d3a1a842d58eb6a703230c9c54dcb8ffe12340ec81db04521a64014802b009636cc04387dd2512462447192e926064c1c6e58dc90d421a9436b8dcd1b761c9491747ff9b821a8c02b803326c914ee6dc8dc10a23015c9c0406180c2362c2f885e50a22368c291850d02822c22288c1d709ae12ae0808d9280c336bc08386810ffe36a46cf84ab1b2e08ac03081071b1622246c68d77039a07540eb853f0a6614ec8b68da30c9e364c080855d28ae1444a2d8b8b0c7a23242df85c510ca2e1c2b88b80a8b7364c6c5841703b2102c0ed80c303be363ca2d8c5314de0b9c0258028a8b7102c20881d7043208545ea81c70901515e0ea81d716ea2f8c10a8d5080c3041c6c587ff1b52367c4448d8d00c236a2255c0630b35018634f86c703b2076c0eb930311be484425784ab00c216546c881b7285a0482444c0a70a8622223ffc3c11b5e) (q (ReplayFast.packedGroup 6 0x3a1a451c1d903b600a433186710e0512f6160850d1c8a392496584bc8b07370c1608084867b0464141802e82330464a20802e837b17c42f585e50bde3704160921e8233105c19e8119020e0f0420883270b0606f4a2992cd038614b49c5882711023f02296cde305fa395a0e1ce3705fa375a0dec5830822105c193840b067a0b9c0ea81bd134e258c061920d13ad06f608c8411082e0c9c0de802f0be207642f281db0a46070c29680288b07104420b8327037a046401781071b8236ec6d882fd091a07640ed852d0ff200a48d880a1126514b62f885e50a4602545628ac70a9a026c56141bd823200bc083841703b210440ed852d0b060c9c0de8dbb1b6214d417e89db158e025401441bd882e160c2f8852d08160cf41738119005e041c2f284c10a46143445181bd058230cc04b92fa837b38dc0de8dd70d6214d405382fd25c1228e0ec81db005226f451f82c10a6a375a2c1c52d0816105c19e82e7023200bc08383c10be217942c1852309820754451809b012a2bfc54180c31561228e0ec81db0052228c04f916c9147075c08089b90582385a353c41708224e022c1cdbb241a1ac403181db03ae13049898dc925ea371498388df023e4ad412c452d8816105c19e82e7078217c42f286630ce250d219ec119005e041c1e085f1082e076420885e503b608a402285230ff200a40e1833d064e14b42c182d528a5160e28689d88a5b36ec6d8839f8a6a0bf44ee433d8232076c0ec85f10bca148c114802f008a00a40e181d7067a13048b68db7013e040219ec1db03b208a402280290a1a13044a4809f1469070e246802f0816075420881d71b8214344b989931c46077c1098df31436070c24042f18452011401441198232027401742c585ce1c0a15cc4c3020104668b68e551b8600bc083841703b2102c20881db064e378417e8935126600a402282e7010a0b04554402f820e105c20881db03ae046415c82f11d0a0cf474b802f0652395409082ff027637842a18ac6805f04641788da305723a1402b8033020e370c0178085098a1a3c81b402f820e046401782b904ee0b1219ec33d07821b5c083802f02320ae416286b30e3a0bc46d18e8500ae00cc20b8411073e0c9c3538e54873f0f04083802f02320ae41628417081614b413b82e6867b046415c8107005e0b141e084bf1afd0bc619e803305e20ae42c1854d0a1a37041cf85558aaa37022c1c33d0572160c6e084c9020e04641788501078200bc162869108161794922869d0d521ac43568dc91b76373436b91c504561e8437f813b129a122a2c1c50d05e10cf6178850d1b150bc61e08107005e046415c82c50be2179419e8d8b0b06365429182f125ea08a40ec81db1496206a178cd9f098200e40ed81d71b5214cc3548889097a363445288a30242462447882f305e2127a2c1c40b082e08c4173833d1b16041c16083c1005e046415c82c50a5a160a3f9c3f1052d160e6cf8da90a66483461d45379b5e1e3c6d5433d899e0ae419e85371b8115562998dc88a6f015c01980810fba1f7c8c488a7093e12f43298dc9248a0e7e29a91c51b610cf6083802d1d4e041c08c802f05720b141e085f1082e102c2f585e50bde0cf4173921f262a14da19ec33d005a041c08c83c1005e0ae416285f10bca148c1cf82770516394c73a805501021f743ed87df0fe6047c4238183117e15521cfc02d00ae486402b85f102321794291833d005a041c01782b9058a0f041cf8081262a1f743ef87f3108e060c2aac277045207640ed85550dae1acc97a871d047e08f4179802913e60f7419b439f805a0e7a2aac5f1082e17ac20885e50bde076c0eb8329286d12f62998554873f015c13b828b1ca2466435893491bb90cf604387db023e1f7408382c1056a04641e0802f05720b1419e839f262a12f429bce490a5b483497a44bda62a462415a802d0be217ac2f285ef0a464bd424f8653248a14d48e0934904ee396a1cfc2c1056a17c42f28e3d0a464bd474588bf073709dc729433d820e046401782b9058a015c02a8e5304ee38f2162c5f103b207542f281db1b8a36947498e87005a132402b850d058a0b0472282290a4613ac5b58a33146a02f4014804b1bee4ebc8c491db02b61272162cdc51b4a3a4c743850d00ae132401685f103b207542f281db058a3914114852309d62dac6198a350052012c1238df71962058403f875d09390b162868057099200b40ed81d7262a020481b8ea10fba194c3f981831bc64d2409083231cad0ae6083802f02320d6474994331d4236946c18dc503b60764246833d045600a401586c5039a133c2868ea71c8a012c6fb9195058a0ae425e8e0d00a6486c03f87dd0fbe46244538273093a155473d85830afe14dc296839f07363bda90dc053028a01fc3ed92c924354656083802f067a0d646e28da502323a4c267850d03b60764246822b005200ac7538e4528b6012c6fb85f10bca148c619919526b5516e0ed81d9091a08ac40d5433820e046401783591b4a3a4c6e281db03b2123419e822b005200ac1e085f10bca148c7538e450dae1a64a194ea7899e3a9aa2bc1011b6d4be60409227117d46a602a92f9117d0cf61ac833ca0ef41bc7014849805a212472a8e371d4f100c8ba9356909300b402a80810fba1f6c8df811f117e100c724433d823200bc0838dc51b4a) (ReplayFast.packedGroup 6 0x133c138937926b2391a004c4cf26f2489c05380511cb21fdc75489131c1e00b49bc87dd0fb6462408282fd1cd6002493b8e9f26ae0a1c7234009875600243d08eb29227396401680511b664de43ee87db231236dc08f825b0732244a6dbc653243936ce26484d31d1241bc74f49138fb648440ec81d723323a2403a85ad036d1fde18586ab0a72244a082c2230fee047c12a810503121f026c5c5c70b7a12d26c1c4d30d4a4df2658c093013e30ee3fc91b098670bf456249418a6a25025b5c07128a1143e264850e95ff495c24f4ab1842a2f3253dc1db03ae28ce037812093c735ec9b249dd9cce3a5c45f8e5493b71824217878a93b3399c2998e6493ab445c23a49bd80d6130c6ef49b9914e14e429a8e8a931318243c54871907a21c24b2c5391b9125065438ab501862c12478c4110bd61eca453c5f10bd617942f78de1238214cc6ef4237842638d208cc4c92629041e72c8e0f1d1239f474a86b1099248a204ac02f012a36340378d9700da364408382370516366c1d08d8b1b3204646d382c90816105c176841508220f246114237805e366404a8d8d00de04640278da71b160b2445380711b3e365c0368d911b2a08dc40f811f224a0eac6f448a79b2e36644218da8914b1e8424548a3803a006c36b8679001a102c2f284150bde1c0412694211d710466083802f012a36340378d9700da36446c58d990822105445182c11b2a0a2c6cd83c9074204646cb8d99082e10446d4832905fe3192451c02f012a36340378d971b32013c4218da90233041c6bf84bf09c60462421c2ff25fa22fa08ccda3020e00bc04a8d8d00da36440378d9700e2367c6c58d990be217941e293131b5a36a435a86d70a461434584810f0e39041e01780951b1a01bc6cb8d991b16041c17f8da905e636940368d9100e2105c2058d9302320bb46d382c903aa2d0414f81df038e363a08ccd9f0a761b5c1e2871d0d7636b2083cd8d00de36646d2829f1b1a01bc6cb804f00e2367c3588259105e211c08c8da7105a46fc9c58d950d32003408382b507e20932083cd8d00de365c02780711b3e1ac49b5400b8016059204ac02f012a367c03a8d911b3201dc6cb82fd082203dc20b8327020d0b1635e82d482330b2419c4095805e02540398d9101ee362c6cc840b03aa10440eb81371b2607e453b81df1b1e071c2408d9b08de2a62083c0f703ae04dc6c981f91525025625280f71b3200bc20b84111b2e0c9c03c82fd1b16075409b8d9314f6077c0dd8d8e805f046401784e5078200bc08c8107082e102c0ea841103ae0b1404a82e7048208fc37a822904ea0a3414487f924b619e424684811146210c18048a383b2076c04e8940812b0b141e0802f0232041c0ec81db012a08a434c804504ea0a341268029091a1fe40ec81db114622941808940914b105c208812b1baa0c9c1808e1b05fa31d2451c41703aa10440eb911110870cf4095855f064e0b54a2989e312ca08544c4433d83aa075c493892b042624fa04ac02f012a0cf4421809903ae040408382c107821fe48d881bd098646ec7224843813a07640ed892f1262229219ec107005e046416280950a0200e470b82c10806208c3fa81830679155601f868f1146100a19ed43b1ba902566db81d70202210c2aa802f0232075c0808843287e36c41e081070816104404a87f905aa46c46e4833d1b820c0c14a85431b7e12042378c6c908700bc20b8411114e0cb419480611085229e0178119082e1044a1d8fa5064e210e141833c8aab00bc08c810708161044a1f8db10aaa0bf46dd827f0b0712049c8455583b2076c49a893311490cf66e284c31b810b1601782c5023202542b342c583b2076c16286630cca00a2162c3c1005e105c0ec840b03b60cf401486710aaa0a34162455583b6076419e80290ce20f0438181db03b20cf401487f9078200bc08c8107082e102c15a82e704ea160c20b84110aaa12347438e57082e10441948ea1287e0bfc6f1854313b9160e24684170822160c194943f28a627542618e531bbe3a2c8ec88432871160e3fc841708221556a1d832705a90cf61e08417081608a433982c4830b19c4331855d0e0504660178119045606141e0833d0dae17c42f28523020e105c0ec840b03b609fc13a82e70b06155401486630e0515560428e770816105402180951bea0e341b98aaa830b00bc08c822b020e07640ed8185050609d42aa848d114b026401445558aaa3914743850d00720b04347920f0982228e8ba849e8aab17c42f585e50bde13347e0858f11061a8c3e7938b243d12f6959938a830b00bc08c822b03ae0a0c13f82751b8a36fc6dc84cd030a026ca2b4185807e1a0426681d903aa076c014848d1b821a8c3f888e1231246fc250823923f615f41b381851b650cf60178119020e07640ea833d04fe09d445284bd1b7237146e48dbf007e1a0c266930311c246248df84a1047247ec2be83671b66010c0c244bd820e00bc08c833d04fe09d4452840b082e0b9c2f885e50a46229c4788555037a133425e45558be2041c01781190bca08ac291833d0816105c13a82e704fe229445383c1114602542aa8ab491e33a1c7228ea10a660b042868c3a914f08ac0ec81db091a1b14014809b236122966e18e971d2639dc042915f09863a141e887711d3915562aa850d25f6025c61984c1099a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c3f287db24223afc02b81070c4e218445a8e0f0b4207043b88e7c8fcb010c28480451b4e015c015807f897e01fa3e2c0430a1201146d38057005612fc96845098086002474a850909c63a7a284c0091d2a010c284863989ca369a284c04300123a54284859989ae3a22284c6a30d02010c25f8509251602ec02180570d4600cc25f80091d2a36140e68de50c7204b40409245005e1f743ed928900da01bc08f921111c6383c72c8ebf2606166493b463980ae00cc02184bf23a2015c0eb811f22da047403782f304b23962284c0570066010c25f80091d2a07540ed81d71b8e14246f2812701da4dc4280806f093e047472c8879073f0bcc1cf4509808612fc0048d85039a015c0198081248a1f743ed85410a7a4624908935d1d7d0f06346837910490e7e08f8258815304143ed404383ae26a40548da7098a00cc744804300ea383c00e800d0136396441580a505b31abc47e41fb85fa0e840c9922704a902a6021800d00ca01ac0338de51d12130c74f828d1c1e002474a8417081607540ed80a91b8e04c4075829305d102a67238e29015207146fc40a983f2002474a81d503ae4cb40ef8e6b026a29da021c40b03aa10540548e9f03f6371c16c839f24ea13446d38043008a07246fc8e471c5239f41c681df06e629f21cfc2d922da0b640548e9f03b2076c93a84c31d1212347d280291bca08ac72c841708223aa4198830b12650b660fd83c101523a7c0048e9503ae04d416c41fb81523a7c0048e9503ae07ec09882d883f702a474f81d703f6010416ccda709a226a20fdc0a91d3e07ec7448fa51d521a7c246868103b207540ed87f901d6026c0149075056a39641148de51c8e016c185803f073d087688e920e83f702a474f81d7098626a20b3c417081607540ed80ed01e2012417440a980123a548dc8e8903ae38a40548100820f131425740a980123a542628da7082e102c0ea81db051a0a4c01782e902620104075409b83b2076c11580770051002604d8e470d1e00fc2a585e50be214840838de5044200246e38d85039a07540ed82d90f8a369c267805101020c4c3ee87df056a46248df881d01e6081c2508239008e142428184251bf215fc1b6816102ba476c054813f1c520ccc0b382cf03f620dc10e863910c91f1620b840b03aa076c020812f05d203ca16cc54b0bca17c429081071bca026c72380091b8e0b6492782b50082369c267805106271a3c178c03f2446483a083c09b1c8e00246e3854b0be217940ed81d7020e39ac09282d9056a0bc403881170a420bcc18c8313007e1a3c9278ea91cb201043558da700aa0e7e71d920e85e300246e381071cd604948b6806f1cb2041c73580091b8e04940eb82f106320472178ce890d62018c0838e6b0012371c092916d00ca369c26481d71d5214cc447811c820f041c038809b1c8e00246e3854b082e102c19982e905b2048c6d380311c52075c2678101010e4a2447184dd1d3e23bc9818ea8820f026c72380091b8e152c20b840b06660ba416c81231b4e38a408381d903b6075c74484c902020bc472c822b00de00a402384eb1bf21a3c10282811cf90bc60048dc70a96105c04d840b06660ba416c81231b4e132472380310be207542f281db00c61ac49a4800d0a4203ca16cc5f103aa179429080f0820f07542f281db002a508c079409b8012371c2a585f103b217940ed82290092026c72c82f1020e00a4290848d249e3a2403186b105b2048c6d3803326910b660048dc703b601240ea854b0bca17c40ec81070a4203cc16c8e6b045200a42468e890136396420b84111bca0c9c1cf41078f8a013c178809b0012371c024854b0be207542f281db03ae148492780f305b239ac3f2808b1b4e38a40838101051613aa3f2c7c51d120bc404d8e5900da45246f247c5809e0bc404d8e590012371c024854b0be207542f281db00d601c403a8da71bca383c290803301e60b6473582fd20ca020474f87db023e09541d0828b1cf90bc63f282f100d61fda178c0091b8e012411481d903b62104014409b85e21f146d380690136210624687f789823a223e2c4cf05e30bc4027806f00d201dc6f28da71d1214d413b8e9f0d46481a178c0091b8e0124114854b03b2076c014848d1d121f146f28535147209d417847c58012371c0ed80490a9617942f881d90a4208a4014848d249e075c0918e2902020bc613b84ea801302ec0048de50fee0bc44898e5885e31f141788da7001237942a580bb10823a7c4a082870781250602a824f00e201b4145810690830bc46d3802d00aa45bc04047c585e2369c01680091b0a073472387c51d3e134c34189411cb201549b98081120621024a0c0091bca02ec489c06f07820c4c53d47c58f8a391a3fbc2f10fcb133c6d347c585e2369c01684cf1d4e4d5c735888304fa1f9472c852780aa0202178c0091bca02ec0ed81d700ca1f141e0409b83b2076c17840098a9617c42f280bb0a4e07640ed80091b4e1fdc29c85351d523a2424686bd00d646c4286809b005232c44a347f78012369c2a585f10bca02ec29387f700d63a2428684c1160a023469547f78012369c2a585f10bca02ec29381d903aa076c2868a3f14822dbc0148e290086077c6fc400981ee152c2f885e50176149c20b840b03aa01ec00487f7005e0bb409d807712823a223fbc009005a) (q (ReplayFast.packedGroup 6 0x26c401c07b04620a6a386c7dd231248022a0c117006606f40ea81db01e60ad42a088c311a1150600481db03aa03cc171848d013638dc110c0550d4a4d9208bc1bd0a8200cc38681171006015c04087dd2312236c02b80810fba462400480bb03aa076c07982e30441200e00481d503b63a1428e8509024e03cc6ef82b505c6014471e808110422342386c117100602ec00485f103aa17ac2f285ef03b646248df92010a0203cc15a82e31149045e00486d7001a2304386850101b6045c8c488889183012400680bb0be217ac2f285ef056a036408b9189237e22964688221243d045e9d781db03ae015c02a80511ca6377c19181168e1b012402380bb0e1a200e3ee80868e1b462400482211be64ba474686970e05088634081cd00ae1a8c04092450fb64a2490888e30962132c3bf87811afa08843e14541837a00cc38680bb039a015c351924501021f743ed92892312484447184b12606361c265452d856a03ca265c6270d461a043f8849f09de4d721cfce6500de00cc92289d904d3049c8b6423380aa00340159348837b00bc027852d037a01bc11988ef04d236ec01680812512238c41b4269805e06f403782330a5a23bc13480330d4a00bc027936484d300bc0278e691b8a395c750802d25f108ce29688ef037a002436b802f00da01bc296804f073e08cc6e08e531c1200b404087db023e475444582f300863a3a119c02f009e14b40de806f00da002436b84cb073e08cc13487a11b9d08ce35180090dae03dc2f5841103ae00b404092450fba1f6c08f921104663814701890323aa3804179811d008638543d88dff0eda490c0808e131c0e15743c78385118108ce35184b10c4e152c00486d70e16073494685970a1e475489282f3031a010c6c482328a1f397c3d08e60873f3a1c6e28e571c1a00b435883c501023a943ed839f0085132e00486d7005e06f4036806f0a5a132c401850f1d0e395c70683c500863a92287c52d037a132c287852d037a132c40180090dae00bc036806f05aa010c2a08e531c12222c7474541805e06f4036806f009e1502446ce05251a39c2401c02f00da01bc02782f3021e200c7438e530a1e4752401c02f009e200c6e28e57005a1ac493d4803805e013c03d81d50a1e47547278dbb1c0600b44a98a8d01020a7c3ed87df038e211c6f78339028a5172287d3671065132e2878e9309963a122a0c269005a15042628e571c1a0f1475245418d3a132c9b242699b8a36d46dd8dcd09960f120dec52d037a09a47434273914a17ac20884150bde1cc43c787b084d3377c7328dc1001213449bc87db023e4764729802f100637046ef8e8b09a24de494488e3260506f600481bd0d3214b4017804f04d2132c351888d0a8200b404092450fba1f6c94491892422238c47e82732606379a139c0731ba61c2c13948fd805e01cc004854304e63844401c6d70d7e4822139c04f251a093c00e8681093e1284280857d100609cc47e49138f421b5c24586fe900700243b9880291fb39fc7418e808a831a8c26581cd1af236c404387dd0fb6462490884af096214f42a0853500664d8a446c03300f600bc03c84cb009e17c42f585e50bde02043ed811f111a376c6ec88bf238237ac04087db023e490c0e08ddc911b132c017804f01021f6c908811f0fba46242088417064e01ec03c8009226a23f47368e4f0dae010c7389243111923f626580090bd610448ec91ff0dae1c7402194450f621db472e878f0dfe236e28088898d02127a134c02f009e39a46e28de3005a131404087db023e09a470680731cae144635888da84d339a46f18dc5005e13144448ea1009e00b404087db24224a347488ea4837b14b4017804f082e104484388ef01021f748df81bd04d2098419341bd9d0e39940de88d11c7909a6017807b053609a402790870a5a23bc04087db242223f448985111169244e16a800891fb00bc02790870a5a23bc04087dd237e39a472284031b8923be26284d11d0d22d66eb91351c9122a62a19244911f1da42d9484189a239a238bc6ab117e09641858dda8a5b10440178071082e01dc1938075009e0024162852d1cda393c6ed8e691b7a13449a2452d8a5a1c5c6f38de31152376238bc0870fb64a2408f88e3106e237438b8ea0906f395c9818e5a8a5b13442964825a51237f2296c52d09a2378a296cdc51c1a395c296802d014e04143ed8dfc815337847058dc31caa021c01680a705fa02a23fbd19d0f151f968ff8e4e8f8b1da41e945078a0e3a4a2ccc5990c7318e4109821712f118e64b78215145116660ea81d70aff26444af82191339142628e924e8a0f130474340bf8816179438287030d2e1e6a03fc1d903b619c4339802880871aec38e40098086002474a86390a0e391c347803f0442010c25f80091d2a36140e685091d12015c03f87dd0fb646248df92110942127c2ff84e31d3e1a8c92284b1062608e431384ef0ae21cf4432935d115602fc2c3815d23b501fe2848e8900ae141c723803f00fe010a284c0430012135c74a45078086002474a85990a12012c6fc80451b4e00ac02184bf00123a5402b84e31d3e1a043e292e909423aac2be869b0fca1f6c9088507251a3abc39282430ea1141e6c281cd0a12012c6fc804300123a542718e9f0d0200ac25f87c5094215fc24f85ff0092371c28380451b4e) (ReplayFast.packedGroup 6 0x136473284c5022e00cc1cf86b5111a1fe21cfc8ad022e00cc45284d91cca13141e2839f0d5a376c0378e4f0d62230400d801d00121a4420585e50dae1e8433c848b0e4a1bfc3808e6f0a020ad4171868b1c72236e24f9175241d1ab600d801d00662294733800909b239942628057022e1a4420585e50a6a020492287dd0ca61aa48c4849f1cda1404489439f878a22b401988a51cce08cc26c8e65098a015c20b841124b601fc04087db023e48444808e4f073e376c89a85351cda12b438e85950fda1daa1cfc4d91cca13144dd8e6d0d520e7a1e2c033114a136473284c51ce21ab41e288c19cda276492243c589b2399400484c5114a399c019888d078a39c435686d7248a14d438e83231bb50f167388e4f078a38142df9382911b39c43568057010249143ed85352422376c036888c915b045c01988a51cce002426c8e65098a015c34885f1082e102c2f2802f1b7a148c00e801b0102510c28687dd0fb639b48c4811f0dae1acc97a849f0cf20b9c345828b04ee39bc7318e4f0e4a490c73848a5822e138c420c4d91cca13149a544d989b2045c00486b7099e512a296c5010a590e0e34892908467045c0048233070613142678e650386399a1c1c2330706399426cc11703ae387426e8100870700340178047046637c40248e390056004c00a8009022e1a4402b88c31cc60a044568e4f1cda1a9c47a8dda846700340178049008e00ac08b8009046621041c184d9114a0a04460805711b6237404188c30fb6484445a48dd801a00bc023802b1bf6414c6e848db9cfe414c6ee48c3a44609a2460cdf31c7a0d6473a48a98fba1f6c8df9211095e194c354920f1c91229608b88410706003401781db03ae45b409080d901b61ae400486910e0619bc366825f0bd6104490b87b489b31ae418284d88707045c42086b9001a00bc00a80090d221b5c1c1922e90832104119800d005e004c00a8009022e1a44456800d1ca613140158e5b0d4e1aa44548dd8908308cc006802f0026005400481170d2221041dd88a5115b1b5c359867907070e0c36b8013002a09ce20585e504e52296127802b001a1a9c44e8ddf1bc24c4c6f3489d80aa093c04087db023e484445f89dd23323a2a1ddc00d005e1a4428e84e307752106006802f0d2212fc26c851d07770c14333870301b20eea26cc4c5099e3a121ddc51d0acd0e162f584111c7e1eca1c1c6ff01ce1c02119c233022d0d66347820484d31a3c99b4233801a0d620e1c6b70d2206f626c86cc822f045c2688117037a00244208417082200cc26284cf1d0e3a4c24681c30136142472b8127064e0b148d48ea08387133c74984c51d0e00cc25f84170822003402383bb1bee3a840308de3065a014403e91a90fb6395c96486c5122222b47e185950732480c7064117822e39a401981c31cae09a474383830d6201540408233248e1f6a1c1c1170386395c02a81bd006601ec0048163010239143ee869905c609348c4829f07060e146fb92e91d4509a608b81c31cae01540de8e69006600240ea81db04d2003403881631bc6020472287dd0fb60b8c8c4811f01e64af441bc50124fd09a62468117037a07640ed82691c8a200e1148049005109a640181c3822e06f4134848d0136011c0248df71c8a1a3c10288371cf6014c0e14837822e06f4134848d01360124722868f008e37dc019800901020c4c3ee82b5231246fc24f84a125d208e4280857d1d460d9c9e7470d937604fa134c07b001207540ed81d71d0e09a472282e3009203cc28e84eb235d150629a924484d3015c0b180471bee1a3c02b80330012020410287dd0fb639ec8c491bf2422128497482390afa3a8c1b386970ea21c94752928d0387070470641638d1e00cc0ea81db01020c4c3ee82b523124dbc07941178066058c08b81bd0012105c0ea841103b61c34134800d009e01c419385410a3a0b1407982b505c602041898e39038620da2a0ce67114a3952134c70d02c6045c0de80090a8209a472a8055113909a620b8411058a09a4193489d8d4a2272452cde124f2237244ec009082e10441629349064d1506386868102c6045c24681bd00f615047278e6700aa2274024829a913b002428e81d903aa076c01480f304520ad41898e388a832274a29854100a2020441bc7db2512047c47191d5106d15066ec854100aa166a44ec07b01ee45b42a081270d3e395402a89e28e1b045c246809b037a01249b4807702c601ec0ea870d0fba46248df88db113a26ec890808511a20ad49ce489d80ee123404d804900f6105c208889d065a22b41f582a0913b03dc44e470da6d21b1403b808100a21c344dd889da6061502386c051113a37822a0c5f10bd617942f791c104d23a5a0b1c117037a00cc2a0800d008e012438688a513761a049b49303260e39246fd86a1040a3adc73f929926064ba40b18eb4914b0124023854b091a01ec00481d525324804280813f01e20ad404387dd251246fc47188d126064c1c6f686a125d239247268e4b0dae1c9434b922e8e1b021c0de85410092011c0098033022e4a24471870d114a01546c148a5a512238c3ee9189091a002441b8def0dae1af497493071cba1a8434b8e5f0e4a19e2386ce370d021a9436445418066045c246809b0a82140445288c10e1a0202460c1d903b6013c02a8029045238da452c117091a))) (q (ReplayFast.packedGroup 6 0xc20b8411065206f408b800d009e087c0329453031a09cc045841708162aa414682e684e7102c20882b501160a542c1418d8012045c00680030d2206f4027821f0466019404580c7831a17c42f585e50bde396c74b8e8b018e47020c6d453082e1044194818c846704c4284421f800600240ea81db012a36a46cb88bf00f620b428e91bf01e60ad41718d95040b00fc347920e822f000c0048691037a00bc08b8041077601ea08bc0090d22045a0decd99011e00bc02081178ff21b3203dcd9f1b4636a46cb84c12625000e0048003022e01ec35c838280f7002408b8003097e35fc03d418d83ae047456389b9114e150c742407b800601ec0c6839f006613148d48e52831b131474541639caa376429c8e5a80ff0eac62e407b800612fc0048117005b1adc8dd40038012045c348802d00061adc0de40038012045c119802d0066000c1cf869100f600bc00e801b009e02043ee87db2312047c03f806f1ca622fc74586d70d6619e438e86ad05e61bfc41b825880ff17ac00185e50be217bc0048117046600b403d8dc1073e00cc017804f01021f748df8403243e1f6c08f87e51d161c5c1cd407b801207540ed851d0a12049c0798ddf05c6014403f402d80f6000c08b802d031a09dc71e82330d1e058c0298e09050239d410281bb1be50636001807b005a08cc004811703aa076c7298055031a0b8c14580f3006639d428080810fba1f6c8c4811f093a127c921857d0d160b1a0c6c07b0006394c02a802d046601fe0b18e3c80f700b41cf8233022e123404d821f00f601fc246809b03b607640148229031a075401980810fba1f7c8c4884726922dac32982f3093e140407982b5067101fe02a805320ed01ee2468233013601ec02a80511bb101ee208848d0466026c20b8327073e076c0ec821f005208a403f802d022e1adc38e807a831b07540ed8e37031a14b4189421f805a045c004848d0466026c1cf841703aa10440ed804f00e20c9c10f945300f60b8c0798501006602043ee87db2312047c24e849f04e615f432991b504b23982139c033093e194c34582591cb9087e35b82d480f701ec0ea81db1c9200c41898081056a1f74079918926a501ee0ea81db00f60ad40798501031a4aec45f418d9c6e00c4054d2d1040d01ee42183131c6d00b6001839f0466002408b807b082e1044017801d01524834016809b00e2087c193813b24624bd4a298849158e25946d8402d84660e7c001802f01524834027801b003a002408b869100f6370401680810fb6047c139806f1ca622fc74586d70d660632139c4170822377c09d87e51d1626e419692f0843f08cc1cf8003005e02a4906804f003a045c03d84170822026c03a8071064e04ec01980810fba0a2c10f8dbb1b6a36c40fd8dbe843f105420883c903ae087c7018dd90a1a029c4a28a9d08fe2b9210fc2fb043e09cc6e942fb9bba09ce2868c32843f104420a83d507420f242868ae48153013c00e8e85013601d403880a8800700cc001418d8dfe1ab433c400380ae08cc00481d503b6143c001818d0a3a142409380f3056a0b8c04087db24220c4c45a418d8006143c02b84a5073e08cc08b818d04ee087c04087db242222d413988a7137244d474b427380ae02043ee918903aa076c45482b526a603ca10fc2770176015c0ed81d700de496c09080810fb6484417d8273248a12b43548595043d0bee02b80810fb648443ee9189039a3a5c6c080850d52081c3479245096213bc29f935c84e7015c04087db2422496c0eb85331c5604042df821f83b2075c10f8eb7251a384412f81b6843f1ae412f876a831b02ec02b81cd108209cc07b86a700da020492287dd0fb61f7c08f9211103a13644ee84b10a6614c46c38e5b1c22088c10d91250b2e0bec17a83a7031a064410f91da84e721042529245114e26e444e8e548007143c00481170d221b5c35982730dfe1c04280851d056a0b8c456805700f6000c04087dd0fb6462408f849f0ca6491429a871d1bae0bcc191821b1c6d09ce08b86b300121b5c287805704661a4403d841703aa10440ed827301021f743ed9189237e047c38e82f304362234193922f0b3203cc13b85010a3a081c24f8dd70006194c2a0459980ae0024119850f114a02043ef8847073e0ad4171833708d223042cc83131c2d16660ea81d7020215842cc48c180f604fa456c057062522360048233114a045c0938323281a223415a82e31c6e483c730868d0f1e3972446ce1b0d221b5c3598273111a07640ea841103b603cc28082071c6e08a4126802922221662452c1d503b603b437e80ea911b007491e42738d661b5c33a867704e51ab636b82728a1f00bc00481170d5a1f94036806f0d661b5c02b80810fb6484408f871d05e6086c701928d0a1d1f9635986d7082e104490586b30dae482401746ad8d5a015c04087db2422047c1cf8117111a1f9445286530d52372481b8277116922962f885eb0bca17bc92288a5238214d42718e96914b14cc2a184e31bc12236017806f03ae105c2088329023a01ec271814090831aa43588e5a8d5b002408b8d7f03ae040402b80810fb6047c1cf86910d5a23dc3f2c4a50fca514c10d46ad80ae02043ed811f005e01bc26cce2b117e386a1cfc39f10810f1600481d503b603b40758501056a0b8c71c868f11b50e7e4528e670466) (q (ReplayFast.packedGroup 6 0x1daa40ec68d0729200e47688228fff10648a982ab0cf101ce03988e68ff347a410787f180da046a3f6c0b505651f9e31a84670f691f9638d86788fbf1d8c33c47538892451a391c87508e91c5e31482008e231134100470d8e321b8237ac1910d4f18a40ff46a1848a0a82346c41305dd194e11e82a0895f12b425741fb80aa07ea2f7c42328550ade21282b68bbb1a8c3f8458f899a163a2d5c4cd20c9141e310913880f71a3403d408b8116141a083c057020d16662308f84865f023c19745838a9e4f4a2a1c43b269d150621c93248a7f00dc9ab453b80b64af229cc77f0e45074e0e987e689570cfc255449d885612720dec42f0379081e01f82068437018c10d40058666001229bc43727e114ce21f8eac8a6316bc8e7452d891a20aa287c4591245142621a81f0822f1a6408b44d9886e4fa2265c61d274112c603b8910895f18d407a92bf22461aec3b544ad88b25062255c4650e36098c8b1449d8c0e50ba1dec607077a50ba23fc60708ea4514a174415885e1824405911903c64bbc72043c5887a05f43a483908777097c92e43b58c5a1d4a1d9c0dd1f5d0e9e06f8fce873f1efc07a439b8c4223fa1c2d1e103fd0e0e2078405069a0ba2190c43b03e10bee053800b806a002a163c34f090d0ae622e87ec84e713bc2ff85dc846747ac320421f834a117c1e441f98826101c11e82e883d70ca419680af259d073621190e2837b18240f2418d8c3607ca0b1c6fd23bd045e02482e30499031e34b83c6818b0ed41fd83b2817f1b44388409b80aa475204ac03f0d1e1282048c1d903b6200a03fc697244101ee1bc823880cf0c8412c406180da0482016c3f3052d000e001806700d6137c0638c3a8057038437f400380ce1234001800903aa025401684bf09ae13746d18da50d02018404d802b008e01246c78d95022e36ac34b807b00fe238498186c91b521a8436b922f0e4a36b203fd189237e48041028501056a03c203dc009000600b425f806709ba3694340848d00c2026c0158095008e363c0248d95022e36ac34b80770456076406680db00f636a434f930323ea23842be91bf04720d9c38487510f1e19bc05f407b8006019c016806100ee135c386406189ba36946cc84bf1b2e1a9483293071b1a237c038811f00c21af45b5919f05e616b412c805f1b21018603886a6805b019c001802d1b4a4d44001800900ce00b46d281c31b4641bc6c88d99091a105c20884151b1a35fc6d4832d0a720c0c8db882b00ee36b41e9807f1b2d00b6016807b000602540048d9900ce12340ea81db1af614740938d8d00c2026c0798d97056a0b8c8ec8d95105a00fc8df88d080c3000c04a86c700ce003402487fe805b01ec00180950012366403381d5005a36946bd851d0a1203c4006802b00920ad489080611b2a23446d485ab1b1901ee0018dca80cf000c0eb8091018a019c29d84aa80cf031404881d7018e019c03d808b0202388c71281630a6a51046ea416383b2076c51b8a390051022e26684c31d0901ee03380c50122105c20881d700d20194193808b1d0a377c266807a81170244062806700ca075c0458de1098e06f2045c091018a1044034841700ca0c9c0eb84c300f7022c5808ac280cf031c062809100f6002420b8411046600bc0348065064e07340338e6509864bfa033c06700d206347298dc11c4638243528162839b01940eb89bd037b04046ea418d80d206341808e1b05fa022c561418d83ae0ae2062c07b000600247348da51d0e031c06282331c4e00bc6e2806900ca019c72b8de31c1a1ac40b1c0a703f223ea062c07b0122075c28391ae812301ec0ec81db097e031427280c7012239a47438e9302c6063472b822b005251046f18535014225320c6c163229251046f1416380d2019472b91491bc5031e0068041005d024606380a1001207540ed809105c603aa063c0c70123024401740c7897e002420b81d50bd610442f781db014203ac07682b50a021bd40c6816300d2019403380c7064e010c2d98f7b0d0606f20b1c1db03b21fe40b189570051058e8b68162837b00fc46d418d9c7200fc1e24163845651244a589b9114e058c7428e9700c623d2062c07b0006367c6d284eb0d46000c04a80bb1aee12fc00481cd03aa076c28e80c5024e363402e818d01e60ad41718d95007e081440f8827237e484444088e1095e132c258418d8006025434080090a3a12fc0158047009203646c78d950e0a14dc08bd2e906f24ca2062c0090a3a075428480f10056011c02482b51b1e3654102931d104e16144408dab0d2e36bc3c781bc80f7000c08b84e91b3e366427184bf00121a440c68d9700f61b5c35981eb0516365401f8149103e21e410280c5040d05263588063023e05220f5c6b300121b5c00184e91b32025425f869103b2102c0ea841103b6075c6cd821f03d608a41718049114600a46c9848108de26442e38638843f0254348829705c651320c6c003022e13a404a84bf001209dc140818d03d63aec2e2838483d7366c6ca803f0d1e17c40ec840b0bd610542f7838f1b561c54413888109424ba42be81eb1b1d063614084e90006002413b8d95097e1a446cd818d1b5e1e3c0de88830f9e081413482b51b1e16448da41bd807e1a3c10384a10a0215f4910418d9b3636b43b78daa822f002434888f700121a4490280090d22) (ReplayFast.packedGroup 6 0xc0c17e8ff29d2319a432e874a9b0708a41178d829b77108c6dd8cb08fe708f43f9418d81be06326c1c6770cca360a3c6c7390dd21e32747c1cd0846451a549ca91066a2a4a746c625089a0606320818104013a2e057804101dd3a264ea82009d0f264c4c293cd13493a161ed8b909d07112c8e48dc3173d3a062fd85f90bee352a73fc625089a502a488c3910e4a36f44884e7d97fe10b46394e7b8cea19ac3b54e77a302141a73ac6170a6539c63148191040539be24e91451b8538a633a86630ea10b1e22d82c686fb50041be42c788660b1a6ebcdd710ed2626217880b223206f44c480bb1c5138ee39e8e3a9cdb1ccc3cd4e6b835209ac1e74b0583aa18745824d6b83e21d4266ac71b0ed533266648d6b19a9332639d8cc8918700cc4614dc7886a425a580c46703aa110c8a98b008787038c0b981ec82a30f0c0a8400f801e371a734c8ad0085399e14c9431052d3996318939e82a305447304e6387e2090c04c82969cc31cb41b2481788a2205a72fc4270c063e5a72ec11b0411396e0e781d1165939660f6873f02b24e3a725c61b02e6392a703c19f1c0d395e21183d724763956896891699931ce46644e5387ba334a728c41d06f9393e0c388c69c9b21ac6e14e4b81ca07ba724c4230f15391e42682b70fd10bd617a83ac91ef1c2482048398bd223da1b7c2a5084a1fa216bc41905ae45aa166c8390fd20dbc1664dd99aea376462941638882058a722c4410831087e12f83eb043d382e2138e0a9c7f0f741fa4e3d8c2614a271dc4271bd237da71cc5cb03c538de3ad87769b33119c0eb91531b321e72715c73d227536663798d989ad71cf46b54e298dc60baa66fc44f1f8932ae6f7886c993b337c64e8caa99bf0f741ec8cde86c70d8c1e54e2786ae0dea0cdc33f04be11748b141978ad640aa003c19b000e065a70dcdf722ba48ea70bc22904560a626f4c1611bd1385611f80e705d5384e22c915498bb118462e4e1182c21cf41be4c9d87b632720d9c25f05720cac20981b29c1b383415c490383fa061c61b83bb0f42240a707c24f01ee0c9a706c4130775382e8ac886d1c130f7423a4df9885e37e2703c3610775381618c83529b8b106418fc31f1b89380e07a92bf08f6010a700c26b064d37fe1b084189bfb204449088769bf71a541754df99016446489883771c8137de213860302c2078a6fac60902c24ec26f9c86d1be3112423a4def885e182440591191bdd1bd622886f49bdf06f48ad878a9bdb202c0f14817832218a41d8881703fd37ae349874c9bd345c41be4de78092011c1c64de587de14da6f1c41f05991f9638c87e486530cb4194806f2495378600b800d01dd377e011801501d528de1218a369bbb10f43a486150f3d376e30985290bda164a6ecc6e91aa1375e2e685a09bab0ab4069922a8f0f0af43c34dd38d2a1a4c1c9490f8cde199c3b5485b90b6243a6e8c6c30ed506ce3d081b29b9f08b411583289b9b18c43da431da4ca0b420d9c31d079506be0d981af0051372e02380490725372623389329b8f003408d4dc5816a4d82580c61d03aa4f5c6cc86d701e905fe21d817f1601370e20f8476948b291452380289b8344648714dbf922a438a6dec38d0d360e423c6c42d059e49943c64a7b885a438a129c17914f5094612982510f991766313889b116615242ec85a09b7744b423b4db9a25a39026dbc50b040d36d63b587e69b6711641074db18c2614826d7c75b0ae206442d04dada3ba020a6d5c635227936a6359944e9b4f451423a4da58ada40aa6d1c75b0ae20e1631483849b3f0a9c19f82e8870f18749f583870f3d366e0d493c49b334afc07a86350d762c126cbc7b920d935e621c82471af1365621c87470df21e626c8c42f2261363e2618f169b1b0d6c1e449d9885e18244ec4d89a3d201b41074d87887205fc07181ec9b0b3fb47b8830b1ffd360e3a5838e9b030d543f44d7f885e44c440893c29afb15ec2f94d7b86964442451c46511450e561aa83949af3038c1734d778f7e4012473c63508ce239a695c63501ea4afc8f4820f0e161d540c380f7225132c6211878898bb1da43da4c3b883218d44894c3390d60fd25b7c17d07251a3621c868d0719228e38d871911450c6e22e81d7034a087c20c831b24d52dae3aa93c6960b44f42454b0184860e3253dc243072528fe232871b06521b0c3f34a3782f20e32514c70b0eaa1f9a4f1c4670c6a25024eec1c123d127663c5915d037926f62fa912a93770aac20c471383461c4a420c423108211da4dcc3db213926a6480913091fb18a447e499d8e66150a4bcc19d0ae925960ec835d22652516304842f128a078a456c1151159252e3df92be928f08c41c64945a2ba39024a0cfaf1267083c05787f8924718d4891430d88964724152830d10d5244e10780b50ff124463a5839082df05bc0bf80289207104c1944901a28a11da47ec477222e080247dc44b089a2eaa47bc4fd0ff1239e473806f208d23d643588efa22a418c6af48dd8cba4b7246dc0bb0379230620c82ab0e39095e08f8256916b104c204838e915b044c014489d848a2272454c16b00511cc61af8730914f29bc5368678914b0d7401448a3887244cc8a9835f0cf1227605182a08fbf1d9c3ef488da2a64c1420c4849889a11245e3484190da44640e6483786be1062415c6610cba)))) (q (q (ReplayFast.packedGroup 6 0x298a3fac9fd2522298a3b8c775252a49ec3b884c50986408477487f5017604c40de880b12a11fd63ba877109864a5493d84c51dd2072480587831e8a00e480b87f5038a06fc7ce8fb9028a21f44a8c8cb0c86254243ed28b1bf2464480d47f58eea4a5493d877109863d142628ee920421e0c3388663026a3ff43fa82b505921c0481647f58eea1dc4261929524f61314774902102563dcc3c18f45202e00e4338866b0cc619d40c187f510fa406c4658643114d406e88c928b1c821a2c25150178ce2198c28085130dfe40b23b8c77524f6123480b84d11dca1dc40e490068ee31dd4246927b202e407c18087830cc6123c33a901b0e9616343b887a32039406e3ba848d24f6405c3b9901aa23b447438a52958eea4a5494cc48d0982133480b5295a4f61dd2948c48d0982407a93dc4bf24ef19ac33186cc9b1f13446c751c186b610e49de4a43a38212724ecc225044e1fa23baca4313b21dd4531d27b1c4a27f48154a5986924e22527c34d047a0baa521c7750c86293c52188cb101644649458d91037a39044ed815901761ccc3718ddb14b9293e52788cb101644640de851313b5293e3ba864294871dd43218a3b11964a2c2e28a42948f1ce49054a0f9196190a4fec64d0c9244f24ecc6710cd6198c33a88a68eeb28ec2a5860913b21dd450789fd148e232c4059119037a276c05d86e30a4a4a32523c63f14a2188c2db8a4e941f152c2e09291148527f652c8a470c2649da3baca3b2516232c483857d0f06198c33a874b0b8e16fc6bf81590e72386c2a58609091a294494a89fd14c613ac363877b0eea0f543aa875b0726283c13b846123952946528863ea52b027c4a852918c1a49da528c6230c422942946ca570a9e292a4ecc50d0a162762945c80b223236442c28e40928b1ccc0ac8944a4ff18b489e527b8c9e38d4323864b227949de24794230a461b8c05d89d89b6317b46d852758b0a128a739c65d1ce549b602884d301014996029937e85e3015c17852598e921e122aac50d0aa920d63438834a3e31a2492746398aa615446a2457f8c7215fa8a3c6830bb9390e316856a95ff00fc2504535885e451c4ed45278d4a149a02ec05d0a6a47c241ac03915fd083627785ff0419196e02b925884bb088c39083ab0cb620d412e4cd980a62a8a651c033256d221634084d11c85149e36488850a4d325e64b8cd907b2328a92ec12524a5496e471928915452bfe289849e9547134495c4a8b9d462a8c57c821315151f2e2d687ca8ab3142c3438aff0ab1495e358853b223a0812927c2c3241d491e00b84fea483016c17e8066a47b192c8805237963e1ba45845231886a07b2914c61324da164a033c6a500cd488e226862523dd37c61ed8df0a44318bc22c91e8a43f00cc34384a084771a3c11d48c1887244cc460521d81be149290dc6b1246d3eb61bc8faca42f3d8438e4901a2160864480521598961ba46a450f99606154c584423b8476128a864c08521f20dd4864520d886e1e6240ec439047a2072905c6090c7a460c720478586b60f9496c4505921232c21fcc7390c0a1df42b8862123ce232446591190f121e141fc850510c94826231863520ba47a40ce88aca40f0f5c23952038d6e12d28ffd41f14fd47d62fe8a8c8dc31bc437051e18dee1d143cf4e09883a38228efd23b0e7e4f228eec42703c536be3148dae9d73108475c4e7188a239c2703c3eb1c0d094e1f8825292f305b44bc470d855e1c3203dc03b00f5475620b80030dc6102c176512f885a44ba32cc03f0cb107ae6e781ea820b016408243bd88560ef2356c6690d59369e2108da680eb16b403a51cf885a1e22894c42b03c9257e31b895e9d7310ac894495d92ba3ae27d2c017001a03ca619cc330c89369e6d381e4932305ac7d2495f8c72264410c895ea38b25d439c8980a38345749e651bb901606f405d843905da104c20a5113882a06f420991128977113490a407580ea12ea8d7c42123dd467621581e2a33310f43cf5195881a10141c74011803e0044077517586be49327a1c5131e85457e114915ea2e318743cf516f88624902894c42f186111fe215847e82df05bc23c480385fe44a2376c8030dd945b621081e4a2bf08b4174515b8bf217dc6874c798bf217dc63c4dcb9b96494a8a2c6e300053e962bc8fa4a26b0b0c1608f5ca2631a5c94a8706a2531aac95751218bf617dc690509da22e370a5b8c5fd0bf217dc5b850978bf217dc5215087887a50843cf50778c321482832c61b0a41411e0c38eae952308a4115829c8fb31f645484b2784522c9a3ecca77093a2a720fec6250fb207f27ffc24300993fce5cd8bf70dd22f827edc0db00513f161ad846107913e961ae932e9f2f4084813877320113e162fd85fd0bf22dda7bdc5fb0bf22c2a2c6c58d1fb53aee578821915051ffe21c87fe9d73263c10a896c92bb085c10c895c9d6f17ec2fe85f7170522a602388a8964f08ac14b430d866a0c32558cb2715622d7a593c21704322c9a1b1c4610ec60d8a75ac17900993ace210841f08462d0a757c625281207fa756ca9d018629da755c35b25613aa6415918c9d4f188431f4c33a22a30ca752c06d00de3632751d3f50432085c53b4ea1958a0cd45594e9f8bf617e45f24e9d8aa6233a74bc5fb0bf23452452d153114a106274ac06b027d3a4e2d685c88607) (q (ReplayFast.packedGroup 6 0x365c6ef93fb0ee10dfe3c8837f139b19c4331932f0e050dfe2f289571bbe1c1c22d89cd086e14dc8e1920d14620dfc71449cd804e2734836c9571bbe1e44982907b0ce218b483653058ce219ac8e1871ca28719c433187010c5a43ac306864b1286408a875c6710cc61c04247913d0a52250c004507b8ce2198c380860d0c963ba64a190f29bbf009c6ef4707804e1c1c6efc7bb0f72273653789571b2e1dc64bf8a75262a1dc24a1c94314e91c1e77486710cd61c1c8a1861527f61b8c4e680028e0f009c3c886710cc61c0483d8ddf260a1c1c2e18a6e8e0f43ac3835305891e38f2875c675095e24aa83dc7910cc6009c3358d9720f6182c3098a6f0e0e171436681010ac643aa83dcee90ce241b6335913d0e3a102c83d4ee9804e1e44338866b0cc619d424885df0bd618d43d3862d0e3a29bc2e28ee90e0241b41a493db09121d340e38592a0db123c6ef892b0a5241b2774c6710cc6123c99493fb1bbe3ba4a1a52f7802a123c01185210a521574075506d8ce2198c38193fb0e0d402e1a883f32659009e21a81d508b61e443388023004e10648b282b2804f009c338866b139b0d1438e4027886a116c01347918f22273421f845b0ce219ac38e834103aa0a9c20c8027804e19d4986911106c91b3e2df86cf1cf527363c8900b0fea19c4335871d08ca2734299880f0ad1273621f81d50ce2198c30d861d0ad21bfc1a189cca0171e443fa93491ec6402c3c887f5269229bc338866b0e3a0d0c9a9500b8f221fd49a486710cd6402c38e92f70bbe10fc9a28a6f0ce2198c83686ff260a132a836c43f20d94bde338866b0f221fd4537934920161c749a2843f0cc627dc37f906da2a203749a9500b8f221fd49a48f638c6a36aa6cbc6710cd64c924e6c2a70832009c33a82ed05d2049c193825f047a0d924d7c5bd0d9e4a7a49fc219127d1e464ab89af14de25fc2fe870b0ce219ac38e89cd263a4c543b886432056389453a88cb0f4e1ee47b1880b227a450c5168a4b0f221e4c52e8421204e402c81149cd94de295c311834312fe17f498e93150ee2190c53a88c911963d8c44d880b1496158c27784e50a9203dc09b80bb03ca10846cb8a2c935f25fc338866b0e3a255c7b0834313424d644e685610c963cdc0988a3b24fe28b410989ae939b3d844d0906d0bca2732836cf61134227f483692f6a6b318b400e802f227a18343258a4b0ce2198c307864d0dfe3d0c10982c714593d0e7a19022a5ef28b41098a62939b4bdc93f8a2d04263892383c9cd0e0d43ae24690dd098643aa0f0c159017607829abc6710cc6110c9908703260a1e7a9a9d02b20da49ea4d7c48d135d450e24784910b1616348a1534f8cd6198c24686cd06014d2e21582c903c94d263d389f70f7d4d16247861b01d2148a93dd27b127d4cde3388663091e377c2918525265f186438052e18c364b82495c927042a24aa996c43509014ca6013867508b61ee421b907b27ee1b3c1b28a30a64b1c7498ec11120b9408694c848d202a130c8104a318ce2008c2438419069e0aca510c5fd0842488a4f8c5f90c4a085c31e88cf1442232c4db9119076648ec4f849939436085c4c949a5934a085c5185315934208544bf52d981be45ac96c49758bfa17dc4ba50d3891a434c2618f24a1a712346c790d28a8b129c2a25305a25607c4714527b842e24aa884d1eb08e9223e318848d0922223a534c54f0c812866246849114d22864318888f835a223a6d5d2bf1b27448c93d49f383ae36aa4d7d1091b2525a64f989af093a25a297fc63d21e343c446549978c4618944cb52fd83aa186c89e448587c2121297dc45b08314b7628484350c3a4a3c71492dd0f3d4be633186750e9a0c843a552af831a4c8495749718ce219ac31a846720ba448c8f481110e3a25c2978c6031c554bbe6fb939b0b0d1c8e1ee873b084621dc9c7892107f61c8a974c74d0e7640026e2c3651b894b8606f8522a59f4c8496752dd8ce2198c8bc93210e054b663388663091e186c06f85290a661c02967d40f0e054b2e16081e6a5931ee424452bd8f7247e295dd12d137d4ad6221874ca5670d441f68488a563186c06f81f4a55f1c0c9eb5295888607d2948c6170b2516ce31885b2a5171c743f3527b8cd619d4927c76b238b119ca0c5191813a072a8b9c61b27b1450e30a8592902f0d5c1ec875b102d3d8e24786fd01c245ca526c4232769283e2149143247527de0ea861d227926060fc854092e71ce44fb470792e626043388663002a008c079870712c24f34374891f1ec622642868642939b1dc452686710cc6005401180f30e0e2734061849d1ec6202c2858a0ea2df153c467502d891a407c93d84c3206527de39d89f6929b226c4044935925625348318934a03719c4331848f0a42148c16e8700a02f232c88c923aa017144c2c281e69ffb183c93f4fb98ac21b323fac1d50fe9250e52586e91391156e2ad855f12853e761ab8df49ee70fbc8b74f4585860812774c5670ad6183493f4e2d88c65062711c5df08f129863559334836711840d946ed8d0e00fc16186ed249d08ee01f823a940b298439e8a0492e319ac33a81a71b692546231820e90fb1834a1145c18f061dc43ba85c112fe1fd6308927e8b8307544b881d50cc619d42e091c50e9638b23bac48d0fe91dc624687750ee21fd63fa8e230982) (ReplayFast.packedGroup 6 0xf74884448d8b8e009c3ba848c8ceb21d42bfc4211be1009e01387f514de00e43d382171341009e33a857f0cd6198c3668039124e009c080457f802a15fa493c5bd000a249a33ac0150b8e15fe01c857e81170c84331867503e24ad404549278c5a1eba44fc7550a0d21f6153834306591706211874e8b6718b43d6448d8b82298c51e854b2819009e246864f0c9a009a248c48d092216ca3d7c7b30f5a118473d47ab88c21eca3d3c01514590c0e07b8302802b116c00a8957069e10cc8aa47938c6a14823c8c0391341123e22a848e87c30f848e547719fea40ec1858f768edb10cc8b2430386063612367c0dd05cd14863dc91e2891f0f849aa4039800a1f9c31a8d92802b00544ab402387e614da00ec73b241500561f983510a4229bc00286cf002a115c8b2932d08120cb40888770802b00e43358663002a49cc011401587e602741a8866b0cc6007400a82a1053e09349c491a680470fcc04e8351003a0054011845b12e24cb424746cf87e602741a880390cd6198c00e8015004610dc96e9165261a384c8d3829f0d9a157424746a988b61eba247c0f3138100e6354848f013e16fc01c80050ce2198c00e802306a23b5c1f9813f0d9e1c04a11845b12e2177c24087b502424f8473d46cf8d52123c04f8351027e0074011843722ca384c090448f8d5200e43388663091e4cdc8328701086a001422d87b90d9e1eba383c89f22511aa651d870724ee1aa486947078072027499b81c525891aa62908a6f0aa2295a19ec435261900e62908a6f00720dfc38386710cc61c0c19e8039091a435487484c314750cf601c852114de007400a80230e0e250c51d90d3067a0d441a280ef037e45ac810892b08b2397219ec70700721b8c4a18a3b0a4229bc331801514961aa419e4707807249da354c9c909260b0c52e80851bba093201cc48d007213ac050895686030b2c16090a6807319c433187030602001401c86a927f6177c8f1448388ae120a354c6710cc61c0c7744039802a008c38380ef09d219c43318703060212fc2908a6f000a12343dc894321aa43b47ae8f270d5200e44a4893112b6491431188ce8e0f1c1c3b6861d26ad1db633183510e0e10d427486710e060c0425f8005091a250c86a90ed1e4e429c22d803300ae020424087db0502047c45f908c8e0f005401180f309d2187e1a8814086030c04290c00523c9138e070852286ff0dfc520855314710dfe2a7855114690cf62468553214a130c84f408b892205dc948400982222542002c08b14de0014004928c860b14342858f4680130014004808b060a255c537854b091e0cf41bf8523017603844cb85fd0c7e232c40581e5085627221bfc1dd0c321dc219ecd9712ad0c164ab80050a960c144bf848f25c10c160458a6f251a0012045c005001219ac33185c714761b3494c4027811649fa004c005001218b401381d713fa36aa013c54b060a49fc30589fd281a009c43e862d0fea19d419e845b28061ec44d7843312fe29d44e48a4b14ba3ed4500433d92fe28b410989a0860b19ac331848d0b8e1b340458100804f19c433186e30dfe183480d800324fd002600286710cc60024013833d12ae4b3c182433d93e61e4c7b1430594de255c4af81858f723b5a013ca6f0a96123c83b928c801329bc00280090f4e009c97e928c804f29bc00487bf0f5200142a580270602061499b4301a51a29ba013ca6f251a152c2198957069e038424081c90281002653780050a9619c4331802700121c049a286fe804f29bc01381859b2e4c52013ca6f1ec624aa004c0050a96123c832928c800b123c3c88027030a00140048301060a29bc2bf927b03aa4f5c19e913d0c3e0dfc06f852886ff26942fd863d119644644c98e87119e085c4db433da7ae269497c927b0c36185c4c9894313e2441439c8998860b19ac331848d0fea18b418285c70d9a040419e860d0c96250c86a84c321d10cf600a802321d61944075855f01e50c0600281850f220054247802306021fd4182914301d603cc2af8fe0860b183c7fe840b0f390c060048005030a1e44537833d13921dc4180861925ee0c1219ec005030a1e44331848f0cea4f5c19e861b0a52148497e80df0f56390c27185c50e960dfa2adc97314090dfe82190330eda410219ed3d7128640e2004cf63000b061401387910f521e843d380050c9a29bc9a487bf0c2a186419e800906fe25bc4b8893e86ff08644b889268013190c46588d3101621d4004837f12fe12744b8894886ff25842108df1224626ca19eca6f0afe190c46488cb11a64454405887500120c044b089c3130a10848858df102c219144df89b312d2061c1ea93548603190c465880b12fe1274525400992de26dc24e8a1a800b007400a802313e644f40ea8009060203cc4a180050f6e29bc2bf864311a621d451689a1089a28846e18960860307544f9848f25ee1484327857f269e28ea0c2c0270f2219c433186e30e061c044e689f3030a1e9c3db92fd227a29bc2bf8003066625fc5168a21134106163c886710cc61c044e689f30e06009c247830114de255c0c285232056037c4af41858ce2198c3808703030a14748b5857f060b40b451d43018cd612347fe940d0abe0c1419e83010ab5009e3c886710cc61c1c6ef895706fe009c38084370f364acc714402786fe009c8368a6f12ae))) (q (ReplayFast.packedGroup 6 0x8b4117843322be451420c4a6393fe1cec5394a5f93f61cec5384a5d92b21cec49b49778dfa11048af485d92ba21744bb4a578dd2441251dc6730cda1ec451d87ac93130f5c4c44a518ce61994407843f0dfe457a525d31d0e3a03d2520c09d164d26264c48df2947b112422589d09477119438e4a39927a084c4924a3583aa110c8a94a3194061cf452f49f58e7227d2516c7df23a5286e5818551161d27de12f91ca93ab48dc55c49c9913221621e3c32d078e0c9a4e0ca9f0a9e2a724d9cb1b10fb153c58747f7865a373c45640ed802e003407646e183220f643ad8451224d17be4ea81fe8a1f005c00689b286ef0d6c1f2839085bf1df43008860857718bc32842af855e1b820a5caed138233fc67886230296143c6708a131f5e45ac7e78c9f1a0633dc2fd923b123e226415d8217179218d4233905d23d204243898e4b13ed0aee0a58faf193e3f3c67b916b1a0648ec48f8899138233fc678862312d5052e509814b17922bb406b80cb0e264aa20f4c463022208220a5c9c119fe143c67082170296187430d8d0319d62bb406e8c230dd21fdc678414b829607a415d917315d90aee21d8c9f087e308c2218d0303d2143c67089c119fe085c2268ceb0e0a1ba47cf85ef06ee0dcc81a82df1fc9052e50d8aed01be33ac2878ce11846107c23c89c119fe189410b844d03a202ec50889c91192232c4699115112a446443a820103fe4f346e180591a0633c443e854f01f6160c3cf82c305760e2c70c80850fd204c42b1814b1dc212fc0198dac9393270467f85f90c4a143c67082171391286e2998aec9403445c83149c193822bb24e1c335122d27064e085c319ed2706a088c9f138218b42e3865119ca124c67549b38c5e1c4c086820a8a1f143c5e48aed136645e42848cf714024fe43dc8cff1a06270c06e809d069e0ecc0a08c9f0a96286691d918323cd270e6818ceb1846270c4674a158d264632502c457068a4442500c3f31b8d27ce4b887b08a1f284c4f984350c221f54287847893e727cc67f49f793ee18f24fec62112d527ce21a81f1095a33dc67d89f30bee1884465863d15da45e467889f78a9e33aa4f9d1190fc210d40f88cf70bee116450989f31a0648ec64f912b26323ebc2ef8ceb041e47a49e680af1846361c38949f3886a07c467b84ad19f615c494793eb193e056439e858693e31d943b0867893d347ac31f450fa44225fc28749cf88464eb423b487d8dc633fc2fc8cf10c46153c32088cb112a44642c180bb1c9245ac68147f78bea184430e861b19fe340c675854f0c46108c3fb43af854e21f41a1832722a20ebc17349cd8c5a1eec22d87b0939319044e1c54f19e1270650987b70f7618b46818ce10c021cfc91d83dd1236247c49082e510ea27045e4846723d23624a0c819d19f644ec0ac816116b624642468aec93831804211877d03a211344df8a4d04260ccc5ad8aed136602742de864f19f605042b880df10c633c42778cea936f18c43d649b38c5633c24d7c7b7134b10f43cd49a18c5a183c3d889710f65266639d83dd0a09265e301816125dd08760188055043a096a4c9c6b50e5a19e24c2c033099e015460d497f815e011c0024975841e25ce20281f292e31aec3ce86d709151d7634792650eba2bfa4b7c071236525ae2fb863e85f7364417d81bc8ca318342af86508713067c0d4849085bf012416f8389272d25a60939252829b1b6405984fe800b00140a64961800a48220b7c00502dd1ffe00287fe92bf0014843495b800a39a2452c005114922a600288a8835f00140d74713800a1c4a3f2c0050fc922b600288ac91470014451488d800a22323efc0050fbd07ae00281ea878f00141e340c7800a031a356c0050d59255e00291a292a30014a104171800a05c2066c00501992526002924892870014917493f800a47ca245c005091519e60028678805300140144935899e36da498c2dd24b924ae2b889278c02477a447ccd7182a1ba465e481b97ca10b45ca453f8a7e1d749ba47f580aa4dfa3d7c687007e0b0c98d47a78e7a08e23c8d405196632da338c00505da0ba4057881a8cd7001422e82a706b63df44b281db23aa379c0148ea51c01198e22d8dcc8ab7104c204838c892300140678fda891b001406b9168875f001434c83c681230014048802e86ff18e4696408b800a0d8c3f240398aa6153c6994027a1821dbc8774005807200144d0401582ea4ef2002c957091a29bc31287a7089a009c1bf80050bfa108473f892723da37c423a80f7030e0ccc1ea801513d2383450a4015804e123453785fd075e2944464911520c6295a002c97f0ce2198c04592d9000a177c299912b0e0638a400a84430f3d00562468e29004e00543df855b208100161d7848d002a00144fb87bf0f5d0dfe2468a6f0c4a009c43988990c8618fc2fe87f512fe17141d3837e875f12443d383db075d12464478a14875f18c42dc892b0f22249c0c384910eaa123453780270c4a18fc46988751192214c3d3844d111e165423a83f507ee1084211841d0cd60ebc4b589f7143119ae199848d14de009c31885b912561e44312863f1192445400287a71cfe03dc33586630b7e1b3401c824f05fa0cac4e78935013a0fc414f4927891a29bc01389270f4d24ae2468a6f212e4bf44ba4927889a3aba3fac48d14de425c96c89748eeb) (q (ReplayFast.packedGroup 6 0x496202ec4c700b9282e30c91e08a33052c5ad414d8a3205324ffc4db1fc527d62278d2a859b10941664251844609424f9c77d225d05be21d816e93d7085c74649b1842e39fa44ec3f1113900de01b9036934711046cc49a187e228da356c6770d59262631891d7055e27c24c1c63113e21ec24bbc631086e116c290c7b913e614824b1d1090c7d253e3db89a0924b110437e923e8d9f0ccc52886cf129e24f410c89248d9f0ccc52889828607258c4e9821902322782015c02b138e08b41148333060625543678977145525662208db912b125de19987a512fa0464109895903ae267a494c929147204644c74959845a08bc0a48e448057271c015830388660ccc0dad15f0dc6000c094c22d045e4bea015c129138e08b411483330056457c175910f088210fc05d86a7036a25dc51741b58d4e02ec199897d023206d4225830301c228344fa430392fa256430483dd1b4d06d64be81b513d500ae4e3833314562624181802a93130ccc3718003045a08bc722802b92aa0ccc114822d0d9e00ac4be84390d4e2624539497792da06d63048dfd037904a609489c7136228aa094c9c7066625540948229045a1b3c4be41298666255449781b5025225761f58a40825304a41ed898d084208a411686cf013a27fc4bb895d1966268a4ffc6730cca08b411489ff01760bac17384410dfd27fe4c6898713eb004c00d80250042369c19285fd148904a64c6822d0452285c220897714820fc41738a0b025229220dac333045208b44aa86cf0f0600ac21c81b51313262450983eb0cda199411582291ccd2626210898893af0fc46c146cf887e1b3a4e8c66d0cca3ee2015c6730cca08b411482e70056457a064c0370192483a1c3c60f12aa19cc33283868f4b29b410c897c870f1edc316879d0ca21c0a0a4c303029210144ff89550ce6199423387b710ba4c840c68703148218743cf86650cee0e1a181c46713a20524223840513fe2554115822d003608a401084650f52048452583030f4a275c4fa4a4b888e10144ff8955045608b41148f711eea3dbc4fa82ff13af25dc99082e7141a258c4eb8a4981760c924e8c9ff1455261e3368665045608a404e85c714e91e961158fed08ca11843d287b7130e274480189e107460eac6194a0d87aa2902445c05f117e40ec445902e864b181c6d34149880a25540a4846713f227fc4aa86650cee2174307879b14820fc42e18750829319cc336822b003608a47fb8feb200a027414d8eef00aa00c403e91a90fb640f40a4901f237204fc192871c870f0e1c6b549ff8f7227fa501ca6f005927fe21b895508b60d4424349fb8ce619b452549f992aa19cc33292ae93db0f5c1ab8e50938b11944f349b59336418c52949b188ae0d0453749018842240210fc22f0892112c506821f13c126b631687b2934f15ec758498b9412113c4e949299252253c10b893c9307046451549678842181c0f1495d823229c2353c1b513dd0efe4da89d3127a25741a1892e836b04644fd8a0312fa259c53185fd084234b448f8921113221d47538df113f227b40da8c1b131504662de811882530f741ed89ec823325f408c8213133e19b433b922d0ed636ac4aa411994e625f41df8129084211a453389550232267c22686290bde29240c3819114c6363450943bf82520efc2268449133e48b450943bf88423a3c5248a5b0e66298c0be8dc682530f541ed83dd02520efc15a84690cda199411582291cce0d4c04e8a910b8e1b321dfc1290cda199411582291cce0ccc1df89a7138a26b44d8844b23923f14916886b030e260c88a86a6877f27fc21c8db6825325543368665045608a41a38e668233119c339866d003619dc7b08dab242e4a9c82e919f13ea1dac1df8ff9200e4034092812d02523d0480481191dc5371e117822925c936e68a2915e93ef0f8c4fb4db7845e08a41c789450719360e11782291b0536b630087390a0936ae339866d1ec24a2a6c6c22b045e08a41f28d8d080a360e1c6817d1b05368e2fd82171b2f108c1ee92bb10ed364e10b85fb1a5a36168c18ea69a67188c8f6496792ce08644fd498d8892112c4c6892f13a134b62fd8cb0996f0cd42384a499b7211d23e2c1d71491117e0c88da2836b117c115822f036a1f12659c6250bfa11d46d3886b10e602ec88a88990402190407b854b0275263622684491319306e3128b278bf618fa497c22b045a118c4974aff8f6e132a53ac6cd053529762fd8dba9493119c8a94a318c3a4a524fac9e7138e0cd4515402d88b600b22f8c2151bed0b2e1b989c6805f0854383402d805a28d40098021003608b41178437083200bc07985e500061b8c3cf8a750be219b4165911f0aba41da165c02d146a004c010801b045a08bc21b8419005e03cc53a822b04520a6c00186e3003600bc2f8813120ed00b616581c900590b2e4e382cb09010dce53986e914910b2e0168373086210d433b8e171bd619b433280130452008453186cd0596028407542cb93ea0b2c164905693eb3d3c1618f52926f28c439d89f486e70dcc016492f82220c9a1b9c00322a610c421a841b0392004c010809d01d624944ac89db123e1f5c304892f126e19cc33286770452385c3808deb15fe29741b94affa0c2426c1608f5486e742bc83c8373259500b61158229005929d6009801b00420754075802e94df) (ReplayFast.packedGroup 6 0x14042be82b522610836023827b1fe907ee023812a823700dc81886a50d02177446f858f0cb23d2a023c11b1fd200dc81886a50d021b2446f811f0512011c808411b806e40c40209003051e404435291f7006e40c4023d271023500de0238eed006e0a347fa4047808e404401b8ff503f63fa40208291200507ee023828b2021011e01b8ff500aa00cc02392790419011e0238fe9006600dc7fa84c5099e4074814906f26820a1c0fd8fbc841b00dc7fa805500664b44106901d04d241bc7de4269841a40740238fe9006e3fd402a803307424cd432b82550d56127c179903b259a02942859029050e4d040fdd00303f63dda106c0371fea01540199219006e3fd4892839904360bcc46c8fbd243641cc2ca820d014a4b343b887e7220d083631380331c5e38cc343921f093e15c41064047806e3fd402a80331c5e38cc347826911863e841ac87dd0fb646248df811f2422081c04a820504721c542ff82b506d20dc40239029057a4d0480e821b224a486c83982a5073a0c262b8862709de3bda15ed03f0d260ad41038501012a484408f80371fea0104801868f044638bc7198f7707824b0c0528835057a1b9c7a581331bc246e480e86b10436486c3e183090ae2219c29c43c19fea40ec3b8934c808f081c28080371fea01048018055006614fc49a8f4b014a011c97a893120764d1c7bb4359806e3fd402a92b904d300cc25f84c5203a1adc8378fbd223e40fc38a8825104d00de35c828304ee0a047768fe9202200cc01b84bf098a133c80e902926823ddc0c987dd237e1c54619403784d23e8413b8fe90d1e0a0c776803304fa400c1158359203a015c01b8f4b08061f748c491bf040e47c410283c10a02029415a902925ea4d0c81d440380664ddc9328402878309dc7f4868f04fa400c1418eed06b2407402b80371e9600cc8f88205014a0ad428e92f512d240ec8298f7686b30a0c77680330502404413e900304ee3fa41ac87dd231246fc04a91f1040a1c542be80a5056a0f0481f435984d23e841418eed006609f480182771fd208ac9bb92651eee3ef49a0897f205215547a5426985063bb40198281202209dc7f48269104e4a240c98f77096e40749a09029099e0d6225bc4c50cb50a36149828d200601047f444039f7a25fc7bb43c1a36a410a189c1c91dd90b1635281c384f23fd2095d26f1fe90416471928909a6021a064d1f105863002056c5ad1f79026e3b9903e8083026c77680ad1eee0104814812b019101060568f7701363bb4020901d020a40ec36a84bf09c21554818931f1e9504160568f7701363bb4020901d0d5604142aa8f4b02464c5c81884e115c50416020901d01363bb403584bf099a46dc81840c9815a3ddc01f809b1dda010480e934113fe40c406488d1103e047c44584b71f79032615a82c3058202947a5851d1d1502b604d8eed007e010480e806b015a40a42d592d5206102b604d8eed015a3d2c02d82fd01ee010480e8333049e136c4ff813120760cac45f8ac3105a46fc8f880a50a3a2b142498ac90b724942056c05b0d1e026c7768041203a0b0420180a7103e032408f850d117e40a44ff903a8137010480e8031013640c435b81c3099e40a47e193411f7a3ddc08280ad1e95070e04d90310d1e00c402a8041203a00dc7a581051eee4d048148a75130a0c4c81d85010a160ad497a80a481371a3c02a8041203a1a9426887af0136166c05282f3058a40ea082c2fd00824074347810523e2081405282b50782026c81892f5038640ec81484cf14e9026e35284d10136047c6b541c38082070c80e43c18a0214744c29028820b0bf402a8e31103e209c08f9289117e09649bb903b0d3a12fc267902914de12d4880923d0a36158a056c03f05fa100c0538105103d010602080ad098a3bb2056c041097e02b4358803f0d1e130481481c920220f0441691bf267247c410287151e96029415a903f0a3a39cc88f43c1a66a046e0df8fbc807700ec0a283c0808302b408d8eed008240a42738b5b15c5046e05686b100c600c425e902902363d2c01b88f90d1229d417980a5259a40ea25ec031015a1ac4031931320761fd435987dd0fb646fc08f91f104b2029417982d4823700c4347811b0fb6207c43c937723e2483c1038f77014a0ad4280896882371ac4031811f04b214ec1798f77024e02bc08e931100da4aa2056d0310d06046c0568eed0062149a056d03102361ac40209029097a02b208dc4c3206102b681884c31e961a0c35880631c5e38cc6958eed006235ac08f851101363ddc1798127015e046c03680ad1f7935ae34192aa9a571a0c35892ab0cb3047c99d91d91eed01068a48f770aaa3d2c020933b0246207c43c86589867447c81f4b5b826204ac7a58f770582495a571c1bf03923ef41278ae3202129d63fa9227288d25a64b481270e0a509c078400d801a46ca537c0b30a2e41c2484c5fb0e76242443b4a67888645c252dc6930d221e5a4b9c20b0412177c4b94a51869a4ea247bc1d9019a47521d7c73911ed0c9e22e82a7064e09ac22083af019a07646ff43af8882117415391d5239a0eba525c42123d9292631f8a459b82232a51cc3dd12c50c061808f5088bf2564528437f88a2117a01cc03906fd28de0b092f0942f00f493a4a13899a363a44ec6cb1139264e117899287c311541f04a0d887a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c05d801b013a0504659854b0c82188c4ca402d8036256401689871279046e0b7811b03f624f208dc16f003608ac114811b03f6263c42e809d03860a5c14d83f114120f544e889ef027e0d5c07b93a50b7a28920fdc01b036b00b421981b482df009400d846912aa05bc4be811904322174538892f14820fc4304830314be0f545268335005505be4aa816f0387006c4ae416f80362554234822b045205bc42e809d05362744a06416f92aa18d4233801b125e19cc33686770e3a493c3da4025804a006c0e1816f0892263449d416f803600b40fd8a0908a205bc4c741fb947a262a0e1c1c3003600b44ae893c83871134491899e82df4c744aa4025838600940e1816f0036256451782b5088e19b43328677045e00ac70e87ff25d21a9a0e1c01b088e280a012c2b502de070c00d8959045608a4012922d07d624a404e8296804b0ad40b781c30036256451784470cda1994009822d004a19dc1178a09089e11444e9898f1ec21fdc0eb941911821b3c51286a70e9a1dac3ad873b2169070e00d8a27127a0efc520844f07d628220b7c01b12b211a44be811902de217410c821e82df006c4ac811908d20ad40158d76825710f43a8409b8876063200dc95506a22554339866d0cca19dc00d812b114e026c9cc8443070d026e515895512fa10841a386650cee19b4339812b114e026c00d8a551456255419989e7089611dc435911520c6267c3db89fa8257026c52a8a2b066604ac0e189e7089605ba0e1c34712a905be4be85fd084234ca095c01b146a27144aa8a550136006c51a84430f8a267c223861d14560ccc831911510d6370c29989c68137006c515809b14da1e9410b8a3508ce267a04dc12b0037006c339866d12aa0d1c38e8a2b01ea417495481250f7e04640dd8918803725541a389e70cca19cc1a6870114e6295451583330cda006c33b8021133e04840818135042e084c04d88a712fa50443a68a631f2904d650091c881370b2c4cf86650ce61c04109809b12fa157c90e412b8c5a255433686770f6e503451d813513a216f43b583eb152104a64aa811b8ce619b433b92a9263a47140d2871d1b69041622189f8817f0c147a1409b938e29b41b9899f042e0854515917912f9025621693cd0dd2471a041c465135901de48d8921109e21d49ea406f886a075409440698876275a033c3dd149901962fd89ce80bb09046cf40478c321e7a022c29f008a0a62020c14500b21f0201bc059014e1f22000c037206200042688eed099a40a4261901d13fe40ec25f8269008240440238fe9050a400c02e882f11e61dcc821903f00ca029413a8ff505fe02fa032c64f13fe1e3c3df866324a1017601b90310002134477684cd2052130c80e80471fd20a1480189ff00ba16b47de888b04ea3fd202ec037206200042688eed0986407425f9250808f01048088001097e00dc81884c3203a09a42688eed037e07147de8fa123f6207c08f93350255010601b9031000213441894001806e40c40008eed00660104801805d2052019c80880470fba46244448ca31f8214040528f4b20860b74382878f0135011e01b8001008e017427590291dda00cc818926d1eee01c403480551fea1b14032406980024ae47764067800201048018eed00ce238c944806880cf00dc0209003012a4c1c818405d80023bb4019805d203a015c04180372062017480e86a326d9017626b8046808301047fa80011dda00cc03b88e325124ddc7bb806f008e00dc02e84eb0d8a019a056ce2323d101760008eed00ee238c944804700ba00cca1e407780823fd401b9031260640ec35f833300023bb401980470d021b24351901d09ae01dc814806501021f748c48fc11e9602b409f80372062011c26b902900023bb4019806501021f748c49201233e16ec4d940ad80ee1afc191846d015e467ca0f812080cf0204032c053015a467a02ec4d72039010601b903100023bb401982208003011c0828001014a0834801805d1fea01047f48045045200dc81886a50b1e046c2d58f4b203a3ddc09180af022e0b8c035928724be147c0b74001806e40c402e8ff50d4a083480180470d021b2492088e111be3ddc8c48065106a3d2c99d8123015e407426d9029256e00041ef806680bb011c01b903100ba1a8c0e1405d84fe011c01b90310d021b243e388df0a0248440fd90290a16163c0528f4b09be407402e8f77262e4a1c1718fe884ff00fc13a8fe883f7139402341c389be4072082c4e5205101a601b903103862a8a023c0471dda00dc818868100d24624442857d03f6407408282690d92238c9448cd920863ef43278e9284d300dc1349030820b041482142698d4a04aa082c0471dda00dc81890290d0209a481d869f020a1b22134c0471dda00cc0349189006e40c481492b7014a07ec80e86810daa0b4c7bb903f00a22c0c3b9813f2022025495241fb806e40c40238eed006601a48c488890a021a040fd85dd2052461c82141fb80ae496a03fc78f00fd070e02a81c2812b00dc162903080d323843ee803720621a0436486a30d3e407481d80471dda00cc36a93771eed011e0238ff503f640741069003037e00dc81886a304ea3fa43d780a504fe40440348773207e410c34b878f012a23848a39303205240ec32786bf018e459c3d487bf0e52417c33e4095a31246fc1038095040a) (q (ReplayFast.packedGroup 6 0x17cc2d2d3eb0c6216fc0e385a70b4a071480490151dce131464b8c5d1cd648e41e748358de64dec533482f914607aa36ec6dd016e13fa3d7c7af205520463128bdc8fff188c2d547f7a4c632bc39c8ca68feb03448b5430395422a5c1818a948fcb2c1c2a78b0c8fbf2bdc57e923b15a10f4e5508a99039a2a9a13cc2ef05d6104c1e9827907991f6e2fd85f7162d161e39c85868af3284c792421188c6084200fc01f0af23ac23e3c2a7067e45040478d790f8d023e1f8833f047a023c8cb474d91a621d470440e383561d32068c0d101c51dd620e87750c811f261b08e448f8f0344012430588920c123e2c40f1b1225220d8c63308c6083c8f481b102511e962fb85f917bd0c0e1eb873f0605199633287a50f87085454647af8b7e15b23d2d1c515491e4e39c873b17711dc62a991e68e9b068401246658e9a19943b8817507de26447d780d1004a06ac04781ca8ee31d349c2874d0a122c5458f8add101e1dc43b9c87d16111dc691d891f11324714552862523cd1d764a484188ea7188c2a791e68e9b471457d8731842e2a92396c6230a9e2862394c54f15e91c4e2e989268583034405c85e30581005621f80148dcf156c99f83928d9f08f48a082eb0f1e22d2364c26d11191b162fb85f91a8d038e07180248d83097c7e246a78df21bcc01446a586ae0f6471d46a3902a4454435869f884637e44df42f985f21cb46e840ad833a05a40564689884e0792341c3c304191a066d18cba8cfb188c6ad46578896195a1e1c43f0785196e32d929c8cf3392c106467787e60d2c99645e78c4a179a1a0c3411ee513e627c88bc8ceb202c889467392360d5c9f94671a2fe418a336c42d0b5519ae334866f251519960b980e32461198e2268bf48bbb11342ee465b91da22ea32cd0270b1a1c22166d1190efa392490985d10599195e2248c608c2f17f45c445e78c462fa22eec449178916ee12f81b301ee240a257d0f1183510de23381d7086e1e4c3dc84af063e49f495f40678e76019a142d3eb050a45aa2d8cd871f5e02bc0b745ada22a139229fc5fb0a7d16ae871918312d5163e8ac88ca8aab2324593453fa79a460c534453987b6258a293c44d066a427427245218c12202448a934b13b50e76a0685c70abe0e7228dc6c10a35147e33a88d28a3b185403487968a37467c2d8807124d5144630a879b0f2e101c37b86f1023209d492681488a1f108410981910c5217ba273c5770e611396109906281cb10746f840d381a60394012422f8f4208ba270c0bb1f9d137e39d8302841307c47e78407080a035c065820888bf45cc06f861b1c9605a422f44db87ae0c0a26bc43f25d912f6311916e896f4f3419a8e54893f067c0d48220841325e4246816f04111246246897288bf07cc202848d041225d40d1845f02dd123608681090049122e1f4853688db0434a0a446b8bf6361443b40cd819a417222fc5e905c5033608680cc888f05648b94403a55245ac9f5828520b90f7e6d486cc878350343db9406819b04240669172877f1d2432a43a984260dfa1cec7b7281a03d495f86bb0ace485c36b80f50dba19bc23392a9257e18bc0eb860f28521e5c89f85af0b1215ea1c4c46504590e1e39e899686e70d6c1f2859880270d0c0094371884626fa1acc7391b750c9e4328dbe862711841164309886248ca10ec3ab04390c163118962842304a4108419588ba0652181c4230ea632c2180c07112150b8e110929b01710b7689a830085a705a411042078d621a3c019875d24ca1f743ed9189237e047c9088207040a08e4892821b1d7e041c2ff8425054a0d5c1d4830885971e0c1b3873b0e12403a162c1a52836072c084810d02090a3e22d84370c320a3a160c43f03e50af6232834322c50a6e990940f1ce64f5a009c013064d0a6600988f6851f004c290428d802625da145c01313050a260098988850b004c4bf427f8026143a13ac013145909a600983888483004c4f8422f802625c2116c013129d08ae009866a8453004c33842218026123210fc0130921022e009808a800b004c002420d802625820fdc01312bd070e009895a836b004c45441af80262c120b8c013035d05be00987128293004c3f24129802622b208cc0130fbd0416009895681d7004c4a840cd802605c2037c013019901a6009893e805b004c2454029802619e2012c0130051008602f846a803717ec311855125fd004e009802500de006c01087bf130e2552012c105004a07c420286650cee01a43a685b902ee185c00d866d045608a473383eb0ed61ec42f38592804b199433b80690e9a006c3398229126e117c380910520fe009485b402b8aba0502012c2c30055008600d81491469004e00d81b5004a00b40098955003608ac114809d053627440a04013803604644ac8013004203cc075811b8abe5032016c025005a25b408d8229145e10bc09480bb037a2044490914b1c82438c3538733143e0fc45b74129803604a41f8816e825328bc00d86650cee08a44f7874d0e7640047f38f49058200aa012c129023600944b6898f03860f541f583f1141227bc1ab88171c7628942dc8a1e8387006c0b7ca4112790096094811b004a006c3368665045608a4733897d07aa05bc4cd8421003608ac116847510d644544da8a5313c218ac10080f7274505be1ea8955084211d443988990bfa) (ReplayFast.packedGroup 6 0x1f9a06ac54f01a90f8e1ad846107c61504075876704ce472a0b8c171255125ce15689729317104c2048390931344642118d2d0f16258c39986e307aa26024c3caaf093a2a020dcc45901ba14cc1a792310bbe4cb40dc91e8930b4f34627498386a20cf24bfc23d03ea07841c9452190d614846e148118c4620424bec41f083a30324bcc8cb127d0fb61f6848292ef2e743748bfc92eb2754811497388ba48ca37fc43f01ba0d0c8a886ff087e0a9c06e81b092e3153c5f5496d821625a6087802490bb2f542bf8bc8905f11042328343054e259441785e50006475437180d9221e1e7c0f582490e860522417c46506860a9c42e9333221e0364124882e92c3107c590495f897a2eda434c5f90c7d14562fc889910d214524aec54f16f9256e30e828c92b3188c3364957963e4f3455c495597fa4f345ce42a9885e0aa24a4cffb204a0bfc7f842eb86a24442155c5632055092e03786a705da0bac1558949049600a24a8ca8d093a2ae249fc623127d0b1e3dc82c6929f0ccc09e40d192920342293c2130a4d143e228850e927f17e4534425d807a4bca02fc05f04b91ebe2a787ae927b10e49e0401587e20052184c455061124ee00f8b18926f11744fb468b8d16285a49ac219196524c623389f4925f0f744f945ef889a17ba12ec6af04b924a610b9222845710e411541af888606ba485c44b089a2e92481c44b089a2eb247cc5fb0846258a47bc5fd0842258a479c10328b1238e24e8c2891c310f4075879a91bf344c2a78d1891a317e43e6c5f71a91126e2fe85f91691126624d84990f99230e3118ba69153112c45448c190ea222a45ec62317d522ee67193cd183122d68318d18915b188c3128bce81ab114c06a4233846611d2454c3350dd2019233ac4390ce9229e1ea88a5866619d2446c57f18c9222e22583351b85222620f8df0910f0f5c1ab8e58910b107c4e1487d87b612de21184b690cb07348c18752849b01bc8a0404b8e522bca024c24d0096012451841678006059c8ea4675a23219d2428c42f0c4a16aa41ac0f7030e07f2242c455090919d69af86748ebb39843ae48298d721a9a3d7c62325cd1cde1ba8fac82cf1b8c0b346fb8e7a2fc2373c911091d0d2e3488dfa85df18c462e401f803e10cc1a582ef277d1a662ad91408ccb08f43734633a4de18ca259c4b300f118ce16083818d6e0a7a160c29f05820a5a18bc29f062b1cdc14b42ef87e6007a154c42916a109e65fe89db165d08d632e92ea8423076441441f5847a22d48a041b185da1a6417340d1804a034405c41a190a2234a00fc01f15f50356081818080ff18cc0d38210803f007c0d08e650cca068400f82a91c6a01fc05f88a3054e10e415a867b04921bec17481b105de03547f584bf1c6a0d9c2ca8317062a22947fb84b3203e486c44391bf046906c621c9136803f068415486370f7e1ebc31b82a9087206840d887bf03ea1194153801f23ea19942b487731c4a19047228eab1196234c405887510ba377413c85bf106a45b488580bb0b0a0bbc1c0902690bb18c437986f9114609048eb41b1855206840d882470872119415381d7106e4aa431b905d0f7e16bc3f3814906321be417441a18cca007c8fa82a9238a07d431f88d310ea0dcc43281978afe2a3205fc6371436065a03fc01f23ea0aa433286370b7216fc0d0856d21f2190c1b988cb11a6202c43a8279106a442c8b685850176409c03f80bf161120d6542849315051ebe32a87470e8617b23b4c61903f5151e31184ef0a9e151a3b2c96b16291d8640588cb12d51a6e2fb8df71016232c31f873d0ba6265a2f6c14905110aa62df801f0cca47d41548af115a22a0457a85510c461904465880b1bee16e457b42a99436007c8fa86650bda1894226864111a621d470491f50c4a1904469887513d603dc22681f714fa2b5c1548a21020621f41998abd054e0ae22f6c01f23ea19942f6869b0ec207d432088cb101637dc2dc8aa08ec31a6c332801f0bda16e400f86650c86232c469880b10ea37dca0f82788d37199400f85ed152a190c46988750afe507c56745eda3ea29f453b8a87083a0f743118963089247fa2d2d1171c1115de2fe85f71701103e2fd85fd16d10c0e2fe85f716c5039e073852485af17b483b42c18d2a1b32154ce090afe29f20d0c637034109e657b8a890afe2ba20d0d0f91b49007e2dc81a106e606b423088b70ed218c462e843f03aa199431b87bf0c3a20d42df8a1b0ad6221400f82a90e3a0a9c8e680290d4e299c34d8279270e217406842a9835a1afc1e781c708f107d63128623153d06860d0928f0b7e1eba0d0c5bf238a199450d83030c86233446987d310ea21f40d087550ec21d943538a670e661ddc1ed8afa8343075433291c5060620d4318861d0c6e15ac442801f1436068421f82a90be615dc1b287a9023a0b5c3da840f058216940fa47a9854e4b0216bc835087e075438e941d14ce132c3d482d6855313fc15480b70581221607486fd0a4921f65708acf152e1f7e2268e0886071f6c18186250c7e1f6c46588d3223221d43ef844d10fa382456f487da44a32c20fac43f004a03440b981f48f5f18dc40790f90cca1efc3d7430395320c0c553486595ce2b8455f8a97020626c23facb110a9e2c2a10ec43f08f10606312818083571abc347821c834306ac0d087f490bb))) (q (ReplayFast.packedGroup 6 0x140404a44b383ee322c1c38d58892308bc3d84049888618749ee804888e30cd4629438794020e1a209c40d07fb104c1af83c6877b13bc4a243718212027444e81ca858b02741f582c48533267c831428b86d20af20c4c3e50311025604a8d5084c30d1c4f040d181ba123424881a301a105ae1f8816a849710fc1e180dd03da250c0b4896c83df05cc0f74249893e072a0b5c08f02d624f20fdc3eb069a110411e835b0a820e343a1816b0495025604a8d2683d7110415382e922a211944b2824903d61c6c38c88a30bca07ea11fc4271c21066e2138e5f0e7a37a20a7ca33079102560a78095051608fc98e8bf91aea18140cd423f8dc608fc15e8bf8847f08fc67f8d750c0a0a645c58261191d08fe64783eb069a248c5fc8d750c0a08fc4839119196221dc399898119a50da60f48111033a068c03789428623084c5fc428b9aea1814145931d17f2066e045819b1716084c1b8408b813a0d34045428b857a2fe46ba86051c92246c48f89210fa61f5c43a828a857b1efc0e9428b991e112c1a68d750c0a0a2c67f82991716084c4e180e50176199466942999cea10fc1d980dd1ad2221c669428b991e08fe3df823f171609861098470847f14cc73a83b324ce35a411f8cd2833710fc1d986ff131a0374337863b03d9022e25583eb04be50b40cd82c10d96022a11fc755260102560a78dd90e0a314c04a931d17f235d43df9039068e42cc23790cf07d60fc467f81b319a502560a78c53191e02545fc892319fe21f46ba409598a6323c0a78d751bb207441528335089618143be841f096e273c72480950426245448e8b8b10be20f41b48f57047e334a126c089004908fe05d8fae83a718d42338e0283130c841ad912b02ea10ec4889266829f053c9908b8b03124c745fc8213002633fc232824d077906269908b8b03a62fe48e2905d2552248c6b7810d021206740b78cff00de0624669889d0d31062604981891ad204140f0c23f0099074e9908b8b03ee084c0f041898eb64c049e58188811f0d0c153808e802711941a182a70882004c08782990d864734125826d0e360af20c4c161105d053e6af8189263a2fe4315844d08ca314c20f814f1716181c0618213093a0a2c404880b222a21b47378da71be20ccc1ea89da829f4c745fc861d22d64fac06b80cb225620ec0ac82d319a635a4044810f0e7a1a7c0a78cff13da212c42986e1092635bc69f80e304c1053e1f5814e8313323c6af8c5303122e2c2938bf90c6a471482e92a9224635bc084818702de33fc3ad83db03a6334c21e85a70896214c1d883551341074e463885710de22120c4cc53191e0a9419a844b1abe13bc20f8a6b0c3a100c8b593eb225620ec5fc80bb02b20b4c6698d6903a218ac081804f0bfe1cf41fe8cff13da0d5c425885f222a20fc0e9877f0f02080c18881890e1e12621fec61d2256334c41d8d690e7a0f749f5815922d602ec6298c8f066a22141fe886d0dc61f84533910d1c56507438e82ef1add098613084b2928702741a38136913b05ac0bc8024905f1cf44f646c18c3a44ac41d869fa7ae4f3c265437188ca35d41a1824d1b2e0dc421c8cd288e3357c6ba860720c6445443588152232392409a84bb0d3e1b8c19983d52376334a1dec44d084211d44e9886d1ade202c4178cd31bee16e46b441e197f211346af8607191e418c0818815222a202c43589c312ce02ec0ac81e10d32334c1ee8df7077a35a467f8357274a16e46b743bd888210841ee8df708e235a419986150f3a1e6c04e83eb0de61be43a0827512864b3414f41e197f21134220842108ee0e1c19983d507ba0784669424d86860a9c64e8965011f023c126428b893a202488a9063191e1194315844d03fe061c10080f70d8233fc37a83db1ade0ef473283330e320a2c2dc8d690d4a124c669889d1a7d1b064f383d507ba1b0466949e7877a0ccc4f0c3eb1c19276e2dd8cfe8d330d3411e83f10d31275e63189d317551e3e220834d07e20782346c3930f1e1a324e9c3db0a1d0e1e4df847508962eaa113c571070d0896112822710bd161e2b88586864f15c419349d1848e00924e3c1cd230244e2498c91710d620fc4298930928b189c61c46cf86660502281c1d10c5215c428145a790d622122a2c7b30f6203f435d80430ed6169ca14422d887a08b2142c62709de15342a241b3889a07441ab892e829f4fac8b583470366043c1428221029e0eea1b8ccab06e1199652786650dc60f5429a4665847a45040fa89450ab5078636781e10cc91c0e1a1915085730d1c15c46d78c1e0754221862d06261edc57f93d70d2e1c0c36b86d90b6617cc2d3890e938b0f5c28749c38c0e45b23cfc4410df21a4c3cf47c9a36241d474a46c3854e11743e440c7818e1b0c2d942fb828a0bea4c6c1d5087e1ea2484c44911ed0ace3ad890881df0acc971898c816302c407749b58bf639224d9c5fb1aa526b631e918522710e16228875b0709267e88b899b883e112c65b48e391c62d824cbc83d05a126564458b9c931f04948b543e388820f8a35fc6150f1e164a1f1c35b13760f8a1f0c0430e3a1afc1f049138c6a119c48948638a9e356a281c50310c521a69e6891f113221a2241c45b068a16ec24143b7a42a35b214dc43508b607543dc93d727d645ac8e1853705360b5496f86a908320edc9f3498d921e) (q (ReplayFast.packedGroup 6 0x5a42f180d080cb0194128868d0cde055c1b8849b16922d1422483db238a41749548b4d169603dc0c386210eb6153c31e88c9119a234c44d8853116617643e988750a8e03141d885a30eee1de425483f70cfe166c239468d81362d3c337c21906e2471433788d310ea223233ec0fd0dba35f2337c5fd0c7e0e6c3118c7c84a301942338635238a055c491905d25523624084819d113a0944337806f0d3119be95481870d750946128863508ce362482e8109113a4aa40b7819d03a618dc23482bd238a112c2fe8219084219bc03782470d1a0f5423a887311323a9c1f18d4d10c61902128d2a920ba067431b8469057a471433e86fd1bba09442e4467da38a055c33e92a9030e248c35dc5eb08962df428c8b41170e0f8c1ed875b083e11cc43588b30a0e168c5c0869f8b8a2db233ed2a9033a18d42338d89043e4174084889d0d3219be10c8923238a112c1f185ed11ee0cd41ed8c2288db18845c34371a8360f940d2846d06e1199610c91ae8bdb08642d345eb866a2d021f1c6210cf90d6619a8c5684a31574086851c82af44ac7d780d70196055a032cacb00ca2b720a3c75b1b590196032928f028e0c341284147a51e11a49c88147061b08645464147a51e112c0a38623161d094600f8b190c424a3c8fa81d70c7e234c43a8a8d0afe119c1f18aec828f47d42d391ed083e29e2032c9e300c9003e007925280cb112c0eb8b1f0846019410c814714f2007c21c8b1908ce18d449192a9122624cc53f818708320f6c3ad83550762214c435891508e626d41999102828f086423484230c6e0cd44918a7f07b61efc4984065963e47d42258065127618842f583330bd901969c68b1f084647d4225847714ba21cc44c83590e6a3a9c58c81a724d60dcc07b80650b722a22032c423089611dc436880b10d6297403286850efa073c480916d006a16e455b8ae9054a1b9405e830d10be051c128465b866a47b22f6cea71312232a2f5c621084647d48f645e5897a2b1a2f0c8cb114a47b22ead3191b963eba2d3c5fd14951646368865a86f70dec11882a185421b1c3bd45739c9645cc0c68169080e366c2b942c58c121df421280c3058a4f3448a891f10be1f5c2ea452b86ae113c1b7852a8aeb1cec3bb8905120e22cc88c8dd68973114c9ca40cd86ae109443680cd109a389a1c3c6e110b638da18ecfcf02ee0922162c6e901860c749e640cd8efa21ac436885f22321e1a04ac3511a4e334c04a80fb1ae902561a68387263a0e1c04a8333019a0f5c4918cfe819b0b14647844b141e0332162c0fb058a300c59f844b18aa019a162c77d083a323c5c5844b122e0a940e78a0f10d6217c6b48357058a33fa066c0cd1ad10e1e04a8333068e0f741c388fb141e12e21c3c8fb083a11dc436911924760e1c1d38d68870f107447d847710da0e1c6fc8b8a8ae700940858dd4870f10741c344b997f235a410983a7171512ce3008326859b0b344364491880e1fea04bc12d20b902561a88094811b025c0468024870f323c1c38bf886230d3438241f999924342092c12520b900a66ca834d047a11043ce879903f20e0c2ef85e50e8626ec3d987b10d7600a2117c5e50bd6124447841e783ce0564105c1cb02c7027c2e440fb841603ec11781630f72349a105c22f058e02520dac34f261903ee07d857320ba4aa40ce848d0c6a08bc2338d890dfa14740968e1482af05bc2f085df23d2082c206810d091a06d40ab40fb862215cc5fc857504261084117844101c21bf4381850110920ad42c88c7f13be318c4eb862b07b615fc25985ef10d621b488a880b040203ec2dc8c850c0645b40f1815f008212e22c8c22f01c21bf45278590870f0e1c6af4591842608bc22080e10dfa1c0c2d34575a81e2e2a188c92306210bbe17783730b721642188c5750ae60c445fc822f0026323c11780130dfa038452785a78842357c72983868b2350749bd871c8aeb2e2c990822e8ae711a404a4361821650920b6c36102da15d228ec21f0a490a1624e894d050908be11781851a4d144604e83eb0b22072a238c7a122ea052221bc43720b90abe1a8930c814302842ae813a845f11c42d38d51045e33fc15783db281e2e2c10984bb10d6445437a8d6f051216e466986a51ad108be238822f055f4c745fc422f8b4e35442388d5f18a6107c315940f023208bc5c58cd3030e084c1ee85ee84eb0abc28886f10dee1d040a4827488e3169c6a88c53191e11c42b98cff0a3a2fe41ed844b083e471446a92a9030e417407b846703ae33fc64784710896314c41f885324c21c2c3f38755121e0ec446387ed06aa4c3c669451d87b6503c5c582130a3a266a2d6c5ad10d515ce2b9892317f115ce6298c8f08e2112c2d38d51281e2e2c1098e4d0b4e3544a078b8b042623bc647451d842623d208cc61907ca04648cc8605126d046621e84650e8e0462273ca37116208fa187c2431d69093e230883f11660c3c1278fc516d6472a157c70d0a2214743a2871b04e90a2614486f10dee17b4120874309cd0a2630c91990e1a1da43a3871b051109b61f881ca82331d0c08c814923960abc13680ea845f0fac117429f9416186438c871b029201a42b98592845f0eec203809d04be0d1c61b829f052e1a5408cc619045e0abc08c4607830e4642302c6f10dee04622ffc2a5111621c46f145a788d2) (ReplayFast.packedGroup 6 0xa41aa828f042a0fbc4048b09100a2dd2404c2152632123c5464745951e1d14544428f8052123c14745e39196202c46491150856178c0f14805932205d47d780cb01ae0884071808903950a3e1478b088ff70bec0ff428f80520d543fd828f0cfd1d163368a78851f18c414785b9151a1d144288b148e8b114c3a287988ff7007c98c928f0fdb1c1431b87730f8b15a44ba4799a8b21cbe2fe8b8e86ab00a4032835517c60fbc29b85b926322cbc5fe85bf02022fbc5f587390c461cba3c7c09304990d5624783548f0f4a3c2848be5103616ac5ef435597c618c41479319003e2ff45f585b90c460d54590877f17310d5621686230b562fba168c915123a217c41e8355128e0b423c0c3d503950c26217862528b20c24757477f885e16aa3bdc3b312751da6557866d15ed1d762bf83731781178647b83d50bc11d160818b108e83103c229862528b218fc757810311962d8468d8a1d10163ae417d47358bf617f459843d390da44641e9472f8aa2482a09ec13d255a0502386c42d115a16aa37fd1ed0bda258237bc5fd0bee2caa30bc5fb0c2d1b964ae8b748cdf17ec2fb8d6c871f026c136430f8bf617dc5f8426da6323a8a014c0650cde00a4187821717ea0c3c10c821704da2cba187cbd51a4608541368b66805319bc33f86e50dee1894229838f1a462e1c53285fd084200a41878d72805317f422986250b4e18fc19a88cb0052313a1c7c67f0dee19bc372870d071e1bfa387d11520c62df21c7c4530c4a1c3c2fe85a713620cd40818d63071e311a387cb8f11f20f6c1b985188dff19fc69485fb0dfd1c3637b867f0cde1b94387870c8333066440291db06e62842387c72f16fa1c3c0818b750bf226c2397c4530c4a17f42d389b10c7e0cd408188cb188e00a640580288e1f2df48318103222a26c443585f711162e041df8b408e1b1bdc33f866f0dca2d9c2fe86ff88a61b7a37bc06517ea019433f866f0dca16e437b8bef165e17dc2108beb0896188c4b183db06e62f2237bc06517a91bc62a88bea8dcb0ecc136928f1a464c646b98c4f1152353236fd4590dbb040c68c426d932205d47d780d701960884071808904d91aee5ea8335173919be032863716321aec751928f263219ba35dc67f1632007c9c8868d163216e457d8b1508a617dc4d881030c4a007c8f6841f156919be3df866e8d1b0194552467f83ce3162015c09f0055178e0ac85e28bc3108c21c85fb0bc22c9a329c1751f5e127c8c846078bfa113431288c911964454405860683074cac0c146078c8a0804885916d02be056c01b45e5958a179455441e783ce2b2c247c45b05d50ac61a7928283cf079c03282b1091e085c10c8b2306424c645d48ba510ca2e9a247cba3042a2d1c560843b031a0ecc6358bff097a31b21c7c4390846113431285fb0c7e1d3c47b88a711950ac603281e7175a18942fd82b113ca31c45a7844d08460c3e2aa85ab222a1914100830985f6202c4658b2685f7016417d81e285632b2c5d686250f0618dc3df843b02ea0c8495883b3061e1c1421190390b5648520f3c1e71bca324a138c4310f72116c117830906b60fbc964848f1f8a1d9c132827126120e3c44e82b101d5178e1f785c18c0e07fa0f3c06503ce170410b821518e64a3c5a345c197462ebc10c85e283f70f544b141e780ca17045d68c930c4a18dc565928f18e232345a7844d0bfa274c210839b0bda23dc4d88eaf18ca232c19983d501ee061c506880b03ce3f1404e80bb04ca099c09d81fb0b9230142ae80c318f5170603285c10ca6324a337c637003e4e441a985bf0ada43e485646538b7219bc63c83730c4a18fc4698875251e31c4632857f169d00a61f8809d0f1e0d344bf93bb0ca600a43a188288cdf0dcc2dc862518e2321c632844d0bee0f6c47b8963169e107c4078c048b8317045d745e3a51e2c8a2e0cba306e62e8422483db251e2c8c46188f6861f2e8c312830e878717ec2e0430f98de31cc73e85aa80cb0194187866f08ce4aa41e18cad03a61ee42f18cc319ae305425e8cbc878719bc1878065078632b22f1c34f0866070424043c388be0f0c5a843e38c6a119c6c4821f0aba187a1e1c5fd0c6a119c6c492a9033a087c82e810902de024c0c38923238a330c66783e3193e1d6c1a881410a96157431e85e3196902b60eb83c3087e02b48918d891b921f143ae81ed08321f9c07e863a8cdf0c3c56e459b8e5e0d92187c30f0b35176628d91ab0fcd0c3e1b8905d11ce4aa4084816f0126398c092830e863f417431a84670fda0c7c23d87e68b37119c2cd8d7b0bb1166e8e285d91632119c88892a9030e417421b892307de18d40eb894112661fe405b859b0c6e17142b58a1b02fa188433785fd0c7a2324459867f15da1d6c2d0856f0be6184c38289d51eba077e0ef8fb28cff16345b782871f2d19be28c875b0c422e3c5be8b6d0bf60fdc2f1d1850b45166e5468aed0eb62c542cd8b1e8bb3019457d459b9cee433229ccb6916c22cd44ac8b6289af2e042c38b8e87c30f8436f8308895322ec66d449ba4c22d021fbc6230aa218f2128d119101610bc0de8d910f1602ec0ac86e31bb503462278d8080cb019462c806508d218dc8e28923057a100c5a8844b0bfa086421080d10c4614e464f414787b6051a068c2191982326431083db11ed031626b85330786)))) (q (q (ReplayFast.packedGroup 6 0x2840c4807f140a1c345eb41fba08e072a0c4c625012205d431b81fb048211340c4841f077644ac2fa85c91d5e258c04f81870f010eee12080a1031202440ba843b07760fb20c4c24108d207ec31280910c6e028416f87bf0c7e232446591152232062415586f51892073462842ab984a073460f42418c4a02440ba82ab014209049ed917311be344c4678d2887770fc41bbc35b122224da155c3bb04830244947837683f71894048837305561134120841f251e0fb489588050bea07ea1f6c7db083e189431f88d310ea37c40a54241855611a4318837308ca1894048863701420b7c3df863f1cca1ec446588cd0e321d5488c87d304820fb439983f1048a4f421f6ccb1184a0f6c3bb42ab812205d431b80a106ee4f6c8b987bf11be16fc15543bba7b630ba1bbc625140a0be2176c3e50ca50b7e2fd85f7189902869478091812201fc0508b9c82332cf405ec385166502460508b410c4a17f431f88d310ea232c40582df087a02f422684211362442c4df91ed01ee05641ea833302320d6c6cd8377261236f43a180908233234c43a80a10afe308a05ec0a105be0fb461740a180fe028459780bd00fe028437b82df05da2f241b98119077613d67538bf48777232c405849d17c50bb603f828988920f6c47b847f0c0a0a245f140bd81420b7c03f83ed17a9028605080bd170217dc0ccc44d083e189431f874f1362258c75788d3066603dc1ea818710ea38346f88518817b0b7c1f680a116c6028416f85f70c4a18fc465880b05da4f6c5b340a189ea0284226842b0bfa189431f874f1362258c75788d3066603dc1ea818710ea15fc7068cf6814313d4226842b0bfa189431f874f1362258c75788c91196234c19980f700b20f540c388b3101621d4894919d093a02ec06080bd02b616046f88637033202846a683bb19d5028605085c8833316540cc45819c1a15fc57644f585be13d441483ed15ed13d6312896b05be13d42c088cb101612749ed8d131a4604641bf8ce08b03232c405849d09ea4f6c1448d1289eb18943b082ed87da0bb4144811916320dfc57043ed8f720fb216fc07f0bce0b7c5cc807f173e1dec03f877f16410b7e3ae86250bce0b7c53c8b3b27b62cd475985aa85bf1d742f3885118950106226842f0efa18940e8863f13623abc465880b223227640f181e505f61e243c5860702be029c342858100820b7c47484f509de1bba3aec5e715764f6c618844d16863ae43128eb70f321d3c757896301ee0ccc0c383d507b6383461245e780fe204c2f38b2b166210b43ff8b288bcf01fc409881b154a4f6c2f3870c8bab3adc31f91830ba9179e2158bef21c616ac49086210bce188c43a875c9037204c03f8bfc9027204c5c788131d6e2c7c40d86250c7e234c43a88c9222a26c432280f7030e15fc1308d0290374f6c69448139d6e189421688130c4a18fc4659119085a1e2c405934b0e9e206c58a8829a7b6347a40dc42d0c4a2922409c5ab1701202612180248fdb189431f88cb03a21df421785ab13b20c223c6cb9916422e7c217877b0b550eee1ad89370f1a0eea3b4c39b13fa2cea364c5fb0bfa2d0a2adc5b916321bd45764251a2320944399855a8d432f443368b928bab2fbc8668b2e8ab739048e78b2088c706442f7431b86b6366c0db889c8123052423280910d920caa0dbc1db12e500467d79319002237840db42f98ed22bf203fd31d00fe098e0df92a881d710f431a84631b52264c075407f8c6a2814231863720ba277403f928f087607c48e291230baa3aa44a5407f924618dc50282f9129618d423189dd20ba01fc10682530e4a1dac6d4826280ff16e403f824304a6463450a91ad0d410be682e81150226227431a846313ba075c21e87ed063620241c683930ab60d7c3a381490fce0be4487899305392026121820c86370d6c18d47eda0ba0454089889d051203c47ff807e8f8b1dcc2b483fd93aa43ca12ec68b231e097203fc99100fd0bb64c38af2836311944b28439068603840d891d50f5106c621c82a706860384087848505da06c41fe80248e1b2e4c3868bd08f1b061c44f477b8c462e5a354cb5307223062087c2ad021613f406780b8811b1574046813f0282043c10f43fd821e0ff230bcb890dea2d72302c6210bcd178e6f688ca8b9b36c42c94391885617f40f140eb88c6075c40980eb0721098e131911a87db10c41f6448586860a9c21c9454870b1bd40c8911511923a9c2e6838487c310c4242422f88b610c430c87b9045e4fec1f086050d510ac62a88d18851f0a3c014867f00ca178c58c82b117ea085422981d108620fbc6f28c4f1ae62e1c3be931902ea3ebc6a680bb0fd9178e01485e3056224ea2f1c67f00ca00a41478bf508a6074421885e307de37946278d73054a1df45218b8702ea3ebc05d87c48bc7019433f8029051e2fd46a684530c4a1dec6f28b190c2e313c5c385e30c7d1dee8bc8b18851f00a433f8065051e1dec247878d042a2a341f78537003e114c0e8843102ea3ebc05d8b1f15721df43f6c2a50f891e361f78431154a1e341a793be8f1b379455283ef100a116c88883330b722e742fc82a5165e030c5fe878d17dd1f169e6842d0dd20b423bdc28f0052116c6f2877b05d6007c4ab915d12a11dee014828f1bca14041f7877b100a1fb21aac5010e0a18dc4b887c4851f) (q (ReplayFast.packedGroup 6 0x2e0488321001617f42fd80c1017a0d9c03f81e7081e1b24445886b222a418c5bf400b81220c841b3807f051e188431f88d310ea232c40581e708a63abc0c588c928b203fc07c8103018202f4048857d0416114c1b38b391d7204640f181e51396002a105c88b0e8103061b384310122142405e807f051e165406085fb0bfa0cc415791f481830d9c1f7809100fe079c229817d1d5e061c8c8836700fe0a3c310863f119644640f3845328b2040c21880910a1202f42be80c10f0a1ccc10591cf1621082e55d8a79125a0c22060c4531d5e0644577828912720c2205ec0c106ce024419080bf1bba1b8c5068749087a01fc0f3845303a205f414785950b9e17f413d80bd054a222c19a841f0bfe21ac42f8231072903061b38091064202fc506807f03ce114c2be828f0c421654a2c863f1d5e03e446488cb11a6064488a880b10ea082c4458b530d5244a40608244841702441908a0d045e2cca05fd2bd01230d9c03f828f0c4201940f380bf06be0244187863f11a621d410582ab04e2112c741888b15260bb41e942ab891e0d9c03f8065051e188405f835f0122082c98c83550f0d082e5958b210cda2cc2048c35f072e0244105836700fe079c229835f017e0a3c310863f1d5e232c4698191223221d417c817522e60bb4254888b05550be617c888b0a710be65a18b3b039a2cd2048c35f0fb60d9c03f81e7051e082c04883e506b60d7c05f86210c7e234c3a282f910ea150c44587331b262aea105c37706ce0d7c1cb807f03ce114c05f828f0c4218fc75788cb030e1f8431b8367051e1654105817502b20e5c26b437786be0ddc1cbc9bd1d6d0dde1b383ef00fe079c229835f017e0a3c31085950c6e1d140ba81fb014617221afc0bf06ce01fc147862100ca079c1af8de5251e1bdc5928b2108960cd437f435f817e0d9c03f81e71bca4a3c1af85f706062cec445886b222a418c5bc435f86ce01fc14780bf251e37940f384530c42516431f810311a621d41af888b16c10d7e1b3807f017e4a3c0f3845328b2040c59c4091812217dc1c28ae88123114c3108eaf0c7e02440c888d311822b82144c4531d5e064453f42718d422f5a05fc36700fe0a3c03280bf04e2077431085d517f909c61b3807f051e019405f839b11a621d40f38271111637945ea427186ce01fc147839b11a621d403281e71bca26545c940bf86ce09c42fe807f051e0e6c465880b233a056431b8595017e079c2298eaf030e082c469887511161b7a105c3ef041509c61b3807f03ce114c2fe87eb28b108be1b3807f051e079c22985fd1d5e0644a2c8103183902fe0ee836700fe0a3c3108065017e08bc138842b154216ac553427186ce01fc032878c845f02fc2fe836700fe0a3c31081e708a608bc1ad83e504e20e6c75788cb11a6061c4058875233a222c0ac82f908621b9a138c1dd0ed2232c55b9413157508be22985fd07363abc465819122322bbc8668ae8817f07741b3807f051e01940f380bf04e20e6c46588d3101621d4128888b153208bc3ec427186ce01fc147862103ce114c13893910b4e2bea138c0bf06ce01fc0f384530bfa3abc0c38270817f0d9c03f828f00ca079c05f8aa484a30d9c03f8065173902fe2fe8453070a51640818ae68123114c7578191155901fe05f809100fe0c8459780910b720d7c14485fd064202fc03f8bfd14862f8c12888cb09e90d7e144835f0bfa024419080bf00fe2e7c2dc8b9b1d4e232c405825122da1fbc5ca428980fe02fc1af8091141a16e41b0828917910d865cd8e8517221884484435f817e01fc1af93db17a90d7e05f807f15490d7695e8b9286632d741c28b888333245448f91150fae066215cc80b02310ab61988d2484f72d4c1c28b64848b08040ff8059028a05943fe87c1140e0644511419983fe046688a877d03a2080411282fa817f0d9c04880bf06424f6c31282f306ee0914085835d023206645938625065a21ac88a88ff0c2d066622688cb11a6202c88c88751b860cb42fd8e492696066208cc6250d9218fc469887504f6010408c410b868e0fc41ad825f1c0e366c731802502160ab415c435d881e189431f88c9222a338437a8d22848b0d1c1f8817d0e9237741e2839716de262c206835f06ba09140a483c706c225a21bbc5b901210cb65c7857f1a0509ee5a1857f184902fe13d8625012202fc0bf832d06ee0eec20f85b916323a9c2fd8d0303220f6c2f743bb812209ec05f817f065a16e458c8ea70bf60e1461243778a1216e458c8ea70bf60cc61c28ce2817f0cb41f8827b012205f431b80bf0f7e10c42dc8b1906624c240db835b1c0e366c40443319d4e17ec2fe838516b902fe05f8090865b232488a83f104f61894048863706620cb43df80bf8b8a02fa198c8c9222a156c048432d8862120a13dc09123f21d24312817d07e20f145b7898b081a091412088c906ee445422686450402061c23880f703960cb413d833086ef02442dc8b19141a232488a86f5257a2b82120c6430313171450d40a18ee6190a048c09106ee02841208469031201fc31b87bf07760bb41f890131d0a22240a543bb82ea45cc436911912aa2f8a1bbc0a1012205d421d83f106ee0eea1e9cb9f17323a1474743bb80fe06245e4807f031202841208469173a0f4c444417f87e210ec1ad8e07036e366c0bf80248483) (ReplayFast.packedGroup 6 0x34c49191c503460c7c0f48b192552061c82e80f708ce100c31a81d7012224cc0f184352462106431d81510cd507a631b81a3003a100c954819d20ba12340b984670c6a362411092310579078e31080650bee09c40f481ef05122c4455a81e315cd07be5858ae51d42395a0f4c5e51599068e31b801d01a6100c048931d0e1218dc0d1873d0e0a15a43b989d521dd034e954819d08ce18d46c491c50806075c22f861b0cf220e406985f322ee1cac4a541a381222aac56b8ad5097a2b7a07fc0ff0c7905e60ac892681ff201c71540bf801207a408885df0bd2068c0ce822105c607bc012401d817e007458a40bf803a02fc0bc822f04a21a6c07f4251845e007405f825084db024460a425188420aac6fb880d1016213c43683dd08ea0fec11f422f803a2a320cdc73d04d905e605f801d163227f4465880b01222a346fb8adc81ff02442568ad0803b471407f81790336359423485fd238a4c74128801c833703fc8e28d6502f203fc98e8065238a248c05f8149263a01944918c870896188467b83d711ed05e65c080ffa63a01948e28923017e03fc6fb8e1b101621b446589fd02f2066c21b82511aba24fc17c419ba63a01946fb880b10da248c8e288cb13fa05e469140ff8bee471498e80bf08da03fc21b819b04f62cf45bd8b890a7e2dca0cdc0ff086e17dc82e8109255205bc049819d08ce18d46c4931d00ca471410f822e82f30394630888b184102fe0cd80bf156e05e407886370566086458387e515ee030c21b85690e0a27547ae42b383362a2405fd2a9030e417407b91c51246066c0bc8b71017e086458c82b304e31884579828915e902fe9548187238a248c0cd817916e202fc21b8b190dca09c205fd1c508da248c05f8b192552061c3ad86e51359012e025863c833705e45b8931d12464714032819b059e073c10c82ed003a33d46248d1d1906113c21b82a5058a359a00ec06505da4aa40c389231a3e10dc1848621003a0914677401d8a9e0072184c6211aae33e4644854f06ae113c1ec875b0c7a27241d842ed9246343c6a38ce7086e09146a542cf9702066e98e8065238a248c0bc8b71059e086417682f91a4610dc0cd8fb50e5a31120cdcc5119fa030c1ab83d903350be64918d1119d210dc1ab8d4f07b237d2176d31d00ca0584954905d030e03dc49186210ae2249c176828905f210dc08c8cf285f3046466e42ed80ca05842b8892712460bb421b811919d90bb6032811919b50b3e98e91c502f22dc45c3827b88da4aa40c3905d01ee0194491827b059e0a245b08b57086e09145bf42cf92462d7c5aa8437048a2dda13dd2a9030e417407b827b16fa0a262a784ef0c7a232444d88b30a9228a4283427b80ca11a459b827b10e62264372863c84f710945a48b5f16aa0cd41eb891682f302440bc827b0432248c8e28b1905122b6457b8ae9086e091458b428982f209ec10c91c51632248c0488289056710dc2b882ab02c2249c08c8d028557024456e428996322b4408c8ae084f705e454642718c42024431e88c91166141c5a88a190eb62d72136c3d91c6d05e60bc8251a5524174084816f012612b40ce863707c61722122c3d9056508be2368b8f2476247c44c863d0a96187a105c33500cd078e19a8e5683171f9c07e8dc482f34c7403280ff0432248c8e281499a46347c670811986ae0f6427340ffa63a417407b8b6700ca2d3c2f5841d08960f74239886f0fa621ac41f8b8126021d543f3870b093502f62f58b4e812302442fa912b23ea02442fa912b0bfa17ec1b380bd00ca03fc08c8149257a2e3a0a4c0910bea44ac2fe8b6682333adc6f2830281ff002c04885f5225611a404c40bd812217d489585fd27b62d9c005809127b64c742fa912b0133085c0754091812202641b3931d00c9024605e8faf26324a3c0488b9d17c602ec5fe93cd0dd2247c4b88514817b02f4005809101d503e65948219179d03ae597821917a903465eb8219166102fe570821914fd026605e800b06ce18dc04c806506a64e44751826d251e1c143df89d52165026605e863701324a3c98c87bf0e0a1f1204cc00b0c6e3a8c491820d08ca506412980990f7e252c07a872519a90266106809907e2090c1298179255218d423287430e8e05243f3847b01d614c414e40bd88620d9c05e916500c902f62478aa50123002c10b80bf01220c8468f800b042e024405f81f7071e189405e8c2f11be10b4522863c817b002c04880bf017a085c57e82ed19c6085c0fb838f1a2a0c8469080d11b5e45f446687531a3503461c78d150642348469285bf09260402048c00b012202fe22d82eb017d030610a8b8e817f02fc98c8175246202ec05e89d508b6444419980c1157210b43c5891d107a0b3c1b382a5140a079a060c0bd163d02fe3e1800a817b4a3c0058de50123085403fc21716cd002e0488321017e0d9c03f8065017a002c39a828f03ce3a9c469887511162f5421880d1055e0302068c36700fe01940058b2f017e10ac0e7836707de10c403f828f00ca02f400587351d4e232c0f382a517fa1df420a80d1179103061b3807f00ca002c55240bf8016094205ec091064202f42fe800b06ce01fc0328b2e817b024419080bd06ce002c03f828f0c4201940f3863f11a621d405f888b17a902f61b38091141a002c03f828f0b2a0194590836106b9))) (q (ReplayFast.packedGroup 6 0xb3e2fc80d485672ed449f8bb68307368c63b4135866a04d2034c5b90c0900d601a81830566189403482cf0bfa18fc4649115116a31c201ac2cf0bfa060c159862500d218fc465880b006a30bc13dc49d1a2500d616785fd03060acc312863f119644640348035012232b413a93ff1a5109d62fe86250c7e232442991150b72348c3708ce104f609d2167c06916cd09ee232834704f5060e159806903050b1600e8bd4856700740348bd484e3368c5c740bf8bf22dd2034c15100d209c422680bf0bfa02f45a78b411b861c3c43540bf82a202fc138c06902a200740bd8b2f120622f42d3406982a200d40488271017e17f45a08b5100d2190c34f85fd0aa22df205fc44d0c4a18fc46988751c1202445a880bf182909c601a815104e2007414fc5c517b109c600e86f10c86234c43a84bf003a02445dd80e5179202741a382708513114c0818551030109ee1f585ba84e3097ca1683eb062a0caa131c6a320c509463128a38845f0f5c2314069889a2324469911510ea19140728dc3030e01a20f7c93f17c5078e00e8059120624040b08bee82f71aec5d6403583c605ec01a8b71003a02445ea86250c7e232c40581ef041b08346158df71811083624e83911a1e058465241ef82f62d9a0f1c17b003a2f540c1c21516cd05ee0a8803516e205ec312844d0c7e234c43a8e0916e218fc465880b012207bc0f18c1482f7054401a8b71003a05ec02c80a70c7e190c4b88810806b00d41818183003a2f54312863f1196202c106804d0be2347a0c1c183042a083601a8b668307007401a8bd482270074075403582a200d40c1844d0c4a044c0efc3dd11ed044e2bb81128307054401a801d00b21a6c5f740a79196202c6fb8bee80b300745974035831211343128501012207bc2fe89b10c7e3abc46580591016442c8b68145006a029c05f89ab030502fe31285fd089a3abc0c388f7017e19fc13081a587b6327a0c4c01d02f702445dd4151803a0262089c44d0c4a10743a78eaf12c6061c1eb8068816b02ec4a74069817a098428c404d812232b200ec1d7003a013431a8069016a142421b84ad1632417423381510ff202dc31b85690ee6162c0894151816a01342568b1900d2007428484370c6e08342b4877302f6044e38280f1012208bc4ea8f5d03be408a07ec8e31a1902d60268069003a171405a86370aca1dcc38287bf07f902d600e85b90c6e024402680690b8a159458c84030ee603f41a993910226146c05a41138c6a119c4ee90990b8a41743f386d51246427c64b84a7250103f600e804d04c641742e2863508ce277420180fd003a16e482e81150bb201a40268773012202d62dc8923105602d207ec7e70646381418b4069a55200742338635009a075c31b85c5037601a441c89330b1a15ac914406980d24aa40dd863508ce277400e85c504c612b4026905d124610dc30980910c6e15ac07e847b10560ee438085cc81fb1f9c1918319062d01a600e804d0c6a119c07e85b900d103f67e78679126501a6026801d0312044c07e809100d2111402692a908ce075c0a88c3a822702440268b1900d203f48fa8621003a417431e8113022a232408288b325521d543098187034a1684415856f0772164a07ec06905b64afa034c04d003a0624954804d00d2146c00e8091034a20ac0d280b5816a119c31a863704c617144ee856b201245842bc8c96816b18dc13185c51d7615ac8b0857880d3007402680910c6e4afc3f384670c6a4aa4491819d00d21fe407e8365016901a695f87e70c26083438d871902f601a414f85c50b261e542b582d6845f47d43108a7d25fe2a3a107c3331c1902d627e81d7041e24cc05a92931c7907be0488b50834743041619098809b07bc491801d0b7233ec00e81ef263a0194954818720ba03dc2dc820906ae01341ec8251089e068c21b8b871ae6073c213877d27fe245444d885310be0eb41528307187e1ebc62241a3970e313c691821908fe3532026d31d00ca00740f792a920ba04240b7809308ce18d46c481050b720674104821f009a08c41ec8251034610dc5c384271ae61cec33993fe83472e1c62781cf089e0d5c11785d70c460dbc0d18d16845f08bc6914251803a07bc2dc931d191907be00e8209263a0944032892303de09c413d84370b8a3e1401c862125fe340a13dcc230c42146467080bf889602fa138c1ef263a248c63242518c424aa482e810902de024c23386351b124c74032819d0c6e087c12887830bf60af41a881410a964bfa128c01d1246119c31a8d8925520674310931d20ba0424082816f0126087c026823103de319428c825119c210dc6814251984608be22582190bfa0cd42ff86650dc6152c28e41efa63a0194122801d04124c74954818700ca07bc1178c2f086e315a117c22f039e4c74954818700ca094422783570c420f643ad852b0762176c8bd4251803a082498e92a9030e01940f78c71086e324a117c01d04124c74954818700ca07bc5b38437171d07be310844907ae07bc10c88f683df2d041eb8b4f110a4edc43541e9a50a21620f1c219093a32f20d1c86d01a7086407240bf866a17b200ec1e3003a471405f8b190c42100c31b80d31d02068c58b877325fd078e05f81a301222b6205fc01d2552067482e848d02e6119c31a8d89044248c405f863708060af20d1c637003a) (q (ReplayFast.packedGroup 6 0x1cf480783eb0b7e2f2c5ed8df123d60942135c16d003a09ac14f85b9058a09ec00d8be6858b038c048816d0b721c24105829f0dd2013431b873905631c143df9104853f00740718bfc84d7038c01a820b02da00740488bbd279a1ba448f826b04f716fc080426b8aa6124c5dc84e10a2909462a98642849b2ef49e6891f11320aca071c035041605b420f8091009220ec9f5942722d6032c16980e3049a16fc12885f903f9094622682170c4a17e420f825113621d3c4b180f706660cd41ea83db0cfe383464d4251889a085c31285f9083e124c3a7896306660cbc64b424d806a05b441d820b003a16fc107cbef09262f62106ccbf0b5632e2105c16d0b72082c02688d10122083465e420b809a05ee00e8be282db107c0268035003a02440b6817702f617e4107820b22ae02ec1268625042e11341178a3919a109365fb8ff3279a247444b858317d1082e107817b0122082c2fc841f089a085c310822f19ae09063108a38845f085c434420b812200740bd820f041618842fc8bfd12e24bfa105c95f177905ee026801d0122083c105817b17c1082e107816d083e013401a801d01221884120890b0416085c126822f04a209ac053817722ae09d6110808907d60c72126c621083e32fc33f85fb0cb5082e4858e9f176a2f941058ba48483083c01a816d009a00740488241049a2b54135cda3161509466d18cec849b00d40b6817722ae035c0f88091003a01341078241042e188420f86370e0a1efc81c888f045e33ac053849f044225b4044826b092201e42e2852c848305dc74f8bb517ca09144cc8a9d177e1d540f89157014e127c110826b0921083e01a883b02d903562fc80d51989065666885ab198d05ee3408d4e82db05b422682170c4a107c048817b0bf2065451c8cce832b05ec2fc841f02da06540fe841f0cfe0cd43a7419582f617e40b681950bf2083620f81fd889a085c1284195889a085c312841f012226c43a78eaf12c603dc0c3819107aa083c64f417b82da113410b8625083e0134048817b0d8a28e465d417b806a013422682170c4a107c0bd819508ee47b443585f718f244548318d42832b013419a8c7a82f707743e6844d042e26c475780f7030e064428c8261161105b600e804d17c62fd40b6804d003a024431b87090e0a2ff43df8bef0e72295a0b6c04d003a1e9401a809112e24fac0ac86210c7a232c0b686210c7a232c3f08e2b17dd05b63f0889522d602ec9f58159177244ec3998a670dc6160c5db41218892481a03bc6e91ae50136026807715f5044e048816c81fb38246074077824203f403b804d02260902090c0fd00ee013408986250ec9044e226809111a621d47048adc81fb00740268aa480ef01dc0268afa80ef013400e8730809b013401a940f074e01dc890801d115a024468f8d29195a1f4491d404d806a503c1d38077003a22b48b981691c96037c30d809101fa34a468f804d195a044c90e852309fa13ec0128701011201c434884eb05620402089c035074e01dc68f801d115a2862026c54b1432013207ec077003a00d4456818d081245cc0b48e4b281e037c1d381130a9601346948a191a3d01de01a818d0812106c8b981691c96503c06f83a70c36007403b80fd0c4a11340bd82df032a03dc4b68201030244542a5886b08ee0ccc0a08089277204820bdc18d0812106c8b981691c96503c06f83a7089a18940bd85fb032a03dc4b68201102a445488c886b0f12222c643873f0cfd05ee226862502f619bc0ca80f704024454435888b192506569158113004a152c04491ef066604da0bdc10f12da009408980890a9604dc199866f125103f600e8035074e503c187807722e605a472580df01fa05ec5fe809117de2eec39f89031b7503f64b6894280ef00d400e83a7281e085c187818d0812106c8b9816902b2392c06f8091032a25b40bd81fd01fa2fbc5dd873f07ba01da0fec21717f9065600e8217061e0244089854b17fa03f448f889917de479c2e98623124e2eda089d22b049a04e207ec0910f261e2202ccca9070a325201ac113032a17f40e78059006a03dc00e8091115a0a7c13a88df030219040fe83ff1192232c44d880b01fa083413d8c2709de151c2dc88610b2e30b213ac2750226065402c8091195a34646948e1b1a3e0b1402c8113032a024465682751a52007445685fd0b1e190213ac05915f60a7c02c801d115a044c0ca803501ee02446568d1904ea1544684869b05b7171468f42758bfa06043208453119631c44058df704ea347a162c5510b8a342214fc0590589044e0ca82150225065602c8b66811b02741a383eb1c0e097c046806985821c6c0ca405980d201642fe803501ee26c20a8c01d173901a616b8059006a054403441e39882153c623416d92d630420a8c0f70bfa26c2053c19f02d901a602c801d014e05ec0538189043217f400e81e300d227a471f40a7843217f400e80911776029c4368873101622646fb815117ce3a9c2dc8be8814f00745f582190bfa188c31f8219012200745dd80d3014e17145e48bd907ba16e404e834707d618cc5fa84a7200d06563b3819482a3188c3208551053e2fba02cc15100b2189401a80f7089a080488a886b012238245a841df8ee61dd201ac03515f6007401a8ea3151a0b5c048844d0c4a077c56e42d7803a2a9206ac0d50cfd) (ReplayFast.packedGroup 6 0xe6c46491150dea03fc62b846b182903fe2458c22803b030400e80c3042a2e72061c0c1000e00bc2848b40818300bc2e28089018608540608625012203fc2fe8add0fa2452a07fc0c100462c7a078c2dd0109030e00380c1005e142454640c1800e0224312835107e6027406085fd042a030c2a5814101761c1a061c2150bfa189432088cb10160e4489481590176072c41a81368183001c017850916da001c060802f0a1202445c78b5100362df2060c185000d022600e8aa5005e171400e800701222eec5ec8ed70f7200d65fe801b17d500be0178c4b005e00d455c4049885216aa01ac035005e001c8bc80c10092315c620872d188d012601a8049000d00d601a802f01120306017826c811301345a04035803a2e74017c035162a030c04880ff0c4a07440038089005e00d42df8b1901822b72061c0f1006a2c7a060c5f70ae224ac50c81590186030207fc03505ad03c6003808927d6071c29b4089806a007415580890d362a32072c7131431038e2fb862101fd00be048802f006a00745528add0c4a039458f402f800e00bc31b895b0b9100be0178035003a024407181130856054431280f1042a16ac56f4151952a2a9c00d8a9e8227024453e8a8f00362a1a071c5f715062a6c569842b01c503c62fb80e382c2038a017c0070bee00d400e80910c6e044c3dc828d0c3215b487c80f11ebe3ab4312863d1196202c01785f1151900be0178a7c822718dc2e440e594362862060d2c5161100be54a802f15a902263e18aa4806b001c22d900b018210b42fd800708b600d400e835107e6027424084070b32039439d93ff1236247c42787d31132022408986250c7e085428c411388b6120420385991791039601a800707e6116c1a88481080e1664060842d0bf602440c4862516a208543f685ab08a2326a060c00708b6402c01a800701820fa42cc8407055d030600e80070046024466b8bfd1d6e0d441f9809d01823adc21288cb119a213407287d308a2022439e8b83042a038c0ac81fa81fb1cf46b640e5901614642f88cf881831894060863e81c7189410a85e30c7d02261ec835706f5013610a869a806b001c01a845b201500d60118035003a0244026808903a218940178b810bf22e3c46780c30ae22e1a061d3cd122a1df496d4089965e2ff47da8bee809b2eec5a8802f8c4a17e4061802e806b001c01a9179009a02246a6800722f202440718d49000e45e4089814b067a0fa46a9892b02b248c4097824881c745e465e4089800e00d48bc817a809b001c01a804981220a6a01ac09100463adc003801d0c6e012421280890c4a038c10a863f0d36232c4059119072207948a581590176352c6b3881719f20fa402680351911038e5c08b87003a001c0118091009202243128eb7022614641f48351013a2e3c5ba92ff1256152c0ac8079028102265f78b2f17ea05844958bfc80f309a40e540499d6e2eec3128b51085608540ca863f041a0e14465880b22320e440f28159017601248718cca80933adc31b8ca107d20124026c34900561722024c67f006b114c0b181fa8047008c003c007185e00d40038afa806b01e42dc8091003a01340038049006a01e441d80891d2e05dc8ab80e30c7e232c88c93cd17ae0ab4053827481133a5c5e68ca5095e345203cc049000e024431b80790e121fdc3df904080f3022400380790b7e347c2498d0880f303940444049800e2bec003804d012218dc024878301121ba403c85b90e121fdc1584079803a001c024808900f21e0c02680910e0a1e0c31b87bf0dd232b42e2873b0e12441203cc0e31d3a0402024c00700f20224024804d012218dc38287bf010e16e407e4079811201240038035003a20ec2df807902010226003804d1a250126024808882271cf41ec83868093024400e8035009a001c024863701ca1c143df80870b8a03f638487f72209039600380351076347c048801d000e00d49f58159009a038c65688df0bf218f446587e11c56348a044c01d020200740038091006a013402485530c6e022438287bf010e4f8a044c007006a20ec03cc4931a3d012631b8bcd194a3454688804910764fac8b5915b1a1e05641698e2b011222ac42986e119b6127c19783eb04ca263c14e807909ba1722071c6210c4a2f4a043c6e91a51001e08980e3010e085c00380e501fa113410b874c81cb038c00380e48227038c003804d156503f649f8ab481cb024455540e3810e001c02680350122038c07e85f9042e18944f480e5012249a422682170c4a305c2d58c1102ee455c2dc8c13070a301c47c80a707aa0884044831c81fb30346d18c4281c700d40438007009a20ec0a885f901c610740fe40e3809a001c0438035107605442fc93eb22d602ec0ac844d042e189404881131822038c46588d30b7e22543f08875182644ec3998a670dc6160c07e4151812225f46068c3d0bee07f2071c0911822124c605408782a2001e10580870bf2001c026809101c62b72072c44d042e3822071c44d042e18940ef4087803a2a94003c20b0122038c0038625010e08bc20f821707ba26fc4398899127e358a043c625045e335a003c0e3041605b42ca804d003a0244135824d04f64f3448f8921113221d449f80e5035a16e4384809d17ce1ce41288fbb1dd6021c43d8006835b06b45e0427b883e0f742dc8bf10e12))))) (q (q (q (ReplayFast.packedGroup 6 0x224229808f1a16341423585b91a0d023e6d182411a7216e469e4089830631a2014c01b000e00a41a7818527fa2f640038023238a339469d82451a8100a600d80070052008c5ec40298052006c0448d09003a109c2fe8c5b04822f648e28d3a8113248c5ec40298036007410c8d08803700a4003876d003600a4232808901d6007410a85fd0c4a18fc4698875000e023c06840eb8052022c00340898036022400e82150bfa189431f88d310ea232c88c914b0fbe34a2044c0290036007410a85fd0c4a18fc4698875000e004c0c4808901a332b42bf8c9e8113001c22082a706860624009801d042a17f4312863f11a621d4465884d10161194213804d0d12477405d815923aa1c0c1738e45046205543ef803599c2347c9ef86150d7e39b200dc00700520da41a1801b27fa0d0401a8bba8037001c0148369003a006c044808b03ba2eec0758bc917d62f545fe84490c46178200dc00700520da400e85fd03ba022408680d100361cec07c8bcf09b62f02068c4270bfa07740688bd717da2f2c1ee8304821b18dc3df80c5800e0da400e81dd116e024e0758bfd08d62fd2044c00700520da4009801d03ba03ac0494029805201be003845b233500a6044806f06ce00a40b1801d0736232c40585fd018a0a24073c07f1a31031600e839b1196202c003836700462f5403fc007003a17f48b6910b0176056434c406f81120074003806f00fe03140738cad003a17f4312863f119644648a58d2881cf17f4312863f11a621d421089bf089a0f743f68cd6818b2f545fe8903018a2eea03fc01d011201fc08680e70bfa189431f88d310ea10844df857f07ba327a086c07f000e0224037801d0127024c469887510b9024e00e85fd07ee2faa03fc08900fe024c073c01d0bfa31c41448d18812700742fe86250c7e234c43a8421137e0f7433f8289198501fe003808900de2f545dd83dd003a10842fe800700fe195417786051206258a03fc6390c86234c43a89031c1101be31b905d25520434084819d02de01bc049807f0ac6079a03fd05d02124aa40b782bd0dfa01fc0734089811207860f0801c811300740ee80070c6e0af482e92a901120434084819d02de158c037809303cf0d340a041e58c424bfa0f0c1dd042a03aa072cdef12f1034e8f580d2818b382489693fe81330f74024c2171d1100be1f2822a803b001c00e834f08660124003801d030a14640178433069e2e3c3be845b22222d441548357048a1cec9ff8b87122a246c48e84ad109e225c59793df03a21144118885f05460b9c17480bb01c21b8c5ba858316f9012606e81ed08b6071c996402f800e0b1c00ec007003a00bc06283b32642469404c8bd50c4a347c65680491a510266017800701ba14cc2fa880f234a4c8412583b3013a007404c81e1089a07940f382cf1ac63554072873f0a961b3c6dd41e79902324c6439017127d079663d8d531a923514338923a83c319fc65e80bf859e330a04cc02f000e037421f81ed02b214cc2fa93210766031400e8bbb0e462ff2017cb67013200bc59780bf04e103962fd877d089a18940e8841d13d624a432082f71196234c3f4911910ea32c41b589be817f00bc5978099003a001c22080e50bf22dd407086fd0e0602fa072c00701ca02fe5a7844d16fa1694831402f8132078401780bf03c907860f0800683cb001c1b48b4f0896026420e801d238a09045c340e5889a189420e8343054e24941ee86e5046500be1b3802e81330074072809916ea079c5a8816b000d023e4b2808e81330074072844d01322e3c5a88625000e03840d8816d1b2623e41e1873307aa0ccc0fa409996a2001c0f28b750132079e33f82cf16f9079621c80e10dfa0efc38181630aee23cc5be40e5800e008c59740998312001a00ec007003a026499080dd076610fc0f691a502b2039465681e50c4a347c6948d13247624ac48f8d2311321dc42df8d0883cb07945ea80e58132001c06e843f03da05648d283b32642079400e8637042e079c5fe8bef17c61cfc3df870901ca14347b241e7842e2eea04ccb6703ca02620c4c34308ca06244b281eb12da1b8c37c8413000644ca0f2c007018a2d9c00e8007018a1b9401192a9238a248c0c3846d16ea2e1c28c85f903c71d6c0f488c6803b001c4078b67003a001c4078098803b1404003880f003a1e0c0f0c6370515077e1f2831a83b3189c2d141b58c02161a063c669018d06b630093b2824310740904195842612ea0c4c0d90909061621981b482f7076436140c1856a03020b6c367051d05560aa859a82c70d9c0f341519c4a1962089c4650b7503fe26282068187108449a401d803a086468982150432001c31b808905162f5a044c21501d6001c37e80e120ba4aa4084816f0a4a01fe04b8e14803b00745ba8b8f00fe03ac017c0070dfa038422087030caa00bc82e92a9021204340b7810501260782017d37b08ce50748e289230c6a1c748de87b4803b001c1b38023156200745b4821701a1008e1b48064803b038421c83670dfa1c0c032807f01d5001e0448625005e007406080070a12030c07f80910046305443b891f1132078c32040238046030462b40ff8bfa17e459b40c38112189406185fd003a030404880ff18ae18fc465911910ee305207fc0ff000e00bc30980c1051a313a07fc089000e030c00e80c10122) (q (ReplayFast.packedGroup 6 0x2c3a024c0130095002e407800a808b004c0228049061a012a022c0450092004c20184430c3a11e40bb8731008a110c30e847902b245ac0378af7000e007c0748b1915e61ca407140498026001c022807100922c6402583dd083a016402691f51d4e023c12088cb11a61124405887507ea0ccc565861523ea268c22081d706ce1ea4044851902aa4774344815901761afc8a84089854e28fc220846703ae41740bd91cd022a1a9c114407180260164038407f97022df41de8b7480e32a3434d8b1480b301342018044809b004c026805900962a943ef887311320282026c0491632012c20e91f504821134552404b80de2bea024c01f000d01160378013000e007c0228b19009a01c421f81f106ce10a40258217101e012412289c112462ba4572872d15cd012e407843f03e2004c00f8b190c4217ec3fb8789123e2264025407180de004c31b8a8b124601c410c824514fd01c61228ae0809b004c0264045800e0114037801315fa004c00f8b190c42085c10c8aa7151e4aa4491880f030e2bbc3fa8f7b03c5011603f80890d061cbc03f808900e20f740378013003e2c6475388d310ea0fd4199863712961d5446687d30ef21b1c9808683065a0e7c6b6905d014e1c6419181c307d60112044c07f08ce18d40098367015a004c8fa8013003e2c64038841d011e324a03fc071002601fc2fc872f101e2c2a03fc01f16321074120844d17f901c6037801315f901861a283e727c24c3202cc80f000d0136003893b08d62c7a024c5fb03c9010622d8676807317ec3f640358d720f3a017cb150d4a2bb2015d40f26421b02011c1bb1ba5007692891b3003701c409b4013803a00bc00380230036004c0c28341005616fc10a8c9f070a333a015c035000e008c009801b005610cc017801d042a0d0c02680d11ada35240728d54806b001c011801306864ff2009c013006a00bc312801d042a006c694842f0b560b6a01ac007004600d40b5801d0036027c017800700460d0c01c4035800e022c0114013803a00bc10a80070046006c0c48013008200d42df8058806b007401782150bfa1894011800706860a9c492804111be1904465884d1016004c0c48441084e013434491dd017605648ea82e70e061ea411881550069010600380230026006c1a18189005e007404f8039889a00e40d280c2805f001c011802f06820da45dd800700460d0c01793fd0036027c1b4804120be0f540c2801d01a204345e4862306ae02645f7402f800e008c1b4801b003a01240178bb300c22f5c0d888ad11be291c2e28bd0805f0124003802306d20d0c00e821908420344044807f087206c401780930afe21b46f78bfc81272f0c5e58bc110ca2efa044c01d04320124003802306d20a9c1a1892500260624159851f176100be1a1802e80c30124003802306d206245dd40498092001c011836917a90126003802306d200742fe863704320f7434d80490f7e03140308bf109be2f0a030c0230092001c1b4801b003a07742db809280930074003802306d20a9c1a18925002608645f58bc901a607ba011c0490cfe008c229801d042a006c04f800700c20d3c22d802b27fa444405f80890c4a08542fe8201030220542a5880b11b6050205fc0d5197d0186024867f0046114c312801d042a17f4030833328b2169c36e40898206330a030c0490cfe008c030816d08a6189400e82150036027c0038089197a03842ae813b01ee02fc10091150aaa335a05fc01b0aba001c37e93308113007410a80be80c3007410a84530bfa51640818cc31d4e232c40580e680470124003802300c20d3c22d9111177501fe5db8bbd0ffe2ee2030c04900c2001c0118bd5000e008c03f816d177501fe0038023003a17f475388cb101601fc5dd4061800e008c0f04049803a0184026801b000e0224024834f00564ff406085c51aa9030610a9063059e20548ac8d5280930184044801d009a109c0688d1f0092040c6aa408980c2007402680d1190d00e6226803880c3001c00d8061069e4ff400e809f0bfa022402080c101f100ae1a780e1005504365e08bed1f3a2f9a07cc5bf17e9030631092ff17f902261a784331c25018600e80610112030434d8bef01a3171400d40c180c202240f04099a3ce068411f4089803600748e285c501121a6c6b24089803a0864691406180c20d340034061803a109c2fe806103c22eb40478bd480c3188400e84270036027c2fe800720ba4aa44918109030e05bc06c81410a9618f446587e1146e01842e280891a3e023e22582408113007410c8d1e80c3007431085fd0c7a232c3f08a370036171463781e318bd01062a58971028203845f1403987ba030a014c16f00c1006e00d80290072001c3b68089011e3424003836902020bcc00e85fd018201046a0408f8112342400e804d084e001c1b481010bfa11340474039803600a40448625000e0da408082a7068600742fe80130312249401c864111a621d49fe8c97032a3422044c00706d22f62024c625089a0262014c029003a006c024806f011219fc22982150bfa1fb40684049800e0b1c014801b0092342407c816d196903e600e82150bfa3a9c465880b00fe32d2024c01b18ea34240148453003a01342138625042a006c2fe83dd048201240818d310b7234ba075c2b910d903464798d34811308542fe8427009a) (ReplayFast.packedGroup 6 0x982072cbfb138a3402068c00707ba03ec06280d117f6324410982991ac1034600388fb0c12382c0338213066a2eaa062c0071715023603f82b5011a02b69168f6125520c7c0ce80ad073a1112056d05d08ce075c20c8e610315023603f80ad011a03140688bfd281a157c2b085c3041e2f8a068c62d0426089c40b85c31ada33dca0687b708c2157c2b087b31aaa352469b870b050903161ee80c4811b02345c7940d0abe15842e180bf96ea2db42498b80811b02b41ee82b5165e11342e185c7017e2e045b68a0f092602f45ba810f011902b60568cd7281a157c2b085c3197a32d42498cca815b2d445dd80070f06107c22686290426148452191150e2207fc0c78cbd0abe170c3848ccb0e72023c420902701560cd429785568147084c131407f815a028c03f8d73000e35bc3be83dd083a2e1c0e7914b122a24844298875032a2fd49168f61255233ec32b8c8d030e0d5c66f82f5024101fe00380a300fe03446ba40e38c52418c27784a70a9a040c40c40d180fe02b40518b8f01a248b468192a902321d6c6b181871ada231c42c85c5117207646a040d197fa084c11385c31ad901fe05680a300fe034406980d5a63a0af2069c00707ba452c4908875032a2fe2049c00701262f1a068c07f2296246c1728a37122a214c068922d0b8633dc954875b1c9d03461ee807f018b452c4908875032a246c1728a370b862fba03fc007171601fc91680c38b8602fe5c081470a31024e3ad899880ff10742e1807f0abe2dd45978b7d01262e0203fcb41165e10740e8877d170218040e6808f122a13b405f807e81831ce43279040817f183427140ad8146335c6678007015a334a058c213089a182421081950bde03ac43540ad81462d44056922d193e051c2e18cca815b02b45dd82130b860ebc66540ad8c1210840e78c15177618b410985c30c521df4665873921c60c9c48f84ed0c9e0544281809d14a232f2051c0a3000e03ec2e1802d800e110407d83890882183c3db879d0f361bcca0e802d05aa16ca053c09d14a1028e00380fb014650342e185c70abe304460584931819028e00380fb0236028c003839d01f5028e5ce800701f6170c00380fb0b8e028c61f8c3509263122051cb410426089c62540a181422ee439c8bbc81431cec37d409f866638349c84099800e1c240fc40718b7a2c62026c00f002b2c64008c5bd003d003e0268011001e10ec8b24011809a504404c8011001e05fc0038af900e2005204cd28f009b013456e409389de023a026c04d27f2007a045c35707b20df4370404d803e170c00f8013009a2c7c049809915d21d6c0454099828e052a049c01f009a004c58f8af70852438c48d87d303362b82048c73d038e4342047c62903a21df4259404d803e48b4552808f003e2bec02683b50b861d54045c3dd1b5a2c52026c01f15f6023c314841d001e0f74045861103e211e40268b1481171024203844d07d64f840458333222a2352047c01f00262c7a045c45d04be0fac1e483cb030e1e848a782028113001c629406f800e35d2032ce711c1e0eb202cc42908e629342e880cc8073001c5fc400f801e504401c8adc808322bc0da4011800e2c72007c01120ba4aa402093191f5e16c40074041800e00e456d4011802200e402c8015800e0c845894011807216542be8015008201640ba806f00e2004403283ef0b92028c0e54041802a00e40ea8059087605d475583e526124c647d782430161005601c806f002a01c4020806480e3001c0a38aea802b001c669835b002901be003803900b24a3c58e4065800e2be202cc00715b5012e0038cd28073165401c801f25520674233905d0c2218bc0ea89330ff23f3c05b85f30e5619ac2bd4039803e170c032801f0c22012c01c8bef12060162032c01f0b86007c308804b089a00e458a805987ba11a44958a0f02b208749c8404d82b224aa025c01f27f22bea024c00719fd00e601c8b1e808b001c6474039803e0d9c009c7b70025007e0038b1a802745ac41d84cb27ae1a5c30e81d50c5a5034a0e937b0ea206bc8fe8a6f0b65002e69380078016001c048801308ce01140328965263a01bc82e81291b0e0c3457d40138026002c0038091087201bc31b801f151607c458c880f251e1cc457e8af715e61dcc1fc40078026011403780490072001c022868300c900e6022806f0071012653e821915a100e656882171529002e037863700161194024809112ca10e41538013003e012c026805900de002c024809108ca2594009893b009a012c5768071008a02240508449101e00e45524071887223244659115223208f43e38d9f0dea1b8c13c404d801601240488465054e10e402680490122002c009807081130e145ea405983ae20dc02c404d83ae20dc0264071854e10e4232823d067e45040268d9f06521ab441b40598f7e252c66a80f4809b10e411e84ab0d4e367a025c43907ca06dc0ef835b2612366c4e840498026011456e400b8026011434680450cfe012422580070016012c4078039963e00e4546404b800e24ec0258ea70bf226ca025c67f000e24ec56e844b1192445437a8b1f15da00e46c983e506b62674546400b800e0134022804b0bfa002c4078b508017002c8fa404d808a001c49d804b0bfa17e465e88d1151a28341c2814a8097011433f800712763a9c464911520c6))) (q (ReplayFast.packedGroup 6 0x35401c402b802a007c038864f0ac2157c01580be80e3007ca068014803f00540fb801f171e5044308804b07ba170c6b6873d0b8e350403883870a3211842498d53031a037c8b984070a4607140e381bb09fa04e42b9814e80e335046b6855f005f124c6a9401f802a007c01783d507b6146403885c3170101c6234859500b2042c5a7809d12f6108c314844d0ae2073404789151236445417281b502b247040e58b41017a171c0c382a516da271c10184b9049e124c24b87570eb202ac36984f8805f11a42ca8059084618a422680c307ca0d6c2e18b810ae207340478dad122a1d5488a88b308c20f340c382030b3e14f45be401f802a50442e193990846012c1ee801f0e0a1844384802f1256051c6d681590a321d5448c8479093e101c20283eb079900be39d83dd1a92312c90a81b321960fac28c401f80961cec2af818d074e45cc20384050e1205640e285c7038e06ec495808b1e2634dc862851909920f3429690bc802b18a40e880c501f601bc3be8423002a44ac98c83210bea039c072832709de03a200ac0fb00de108c23487bf01f2012c1ee873b0022039404c8709125636b40ae808f01221d5c3ac91730382039c7ee84f309e2063c24c401181f601bc211844d03a20e9c73a81771f9e039c086870501123edc05d93cd125e2474200836d132d003e07d806e800b001458f800f154a007c3db8b01151a119c116804b002a055458a8119245a2bb2002c00515f6004457683db001e2a949548187005e012c39d807116321d6c2ba85cb0a0901c60078aa5003e4aa40088aed0226001457d800f154a051c0d38b18805f001457d801115da0f6c2248155162a051c74781151631004600789231549001600281630095001600f800f154a48b457684ad16320014546811902d9003e00f800f013e004458c8629003e003c03889cd0eaa170c2e38b15160615c451b88ab116616742538b0e801f003c58c8afb089a01c40fb801f009a2a341708e0b163e1edc45b85b9005d003e00f807103ee003c54682e1044e05b62e18b14813f4fe45464071809607dc00f816d00e2045404f8afb0f7627341f08725253d027e00f846902e101c6025801f2806504457d8a8d013e007c025816d087a1d241898b1515da0dfc038409f813e2c7a0b6c04b02da058c57d416d803e012c0b78b1f03ee11a40b68171a8220b820b7c60f135d05b6025801f013e5044546416b8c1e26920b1d403003d045600f811528062bea08ac01f08d250448e282e0822716d458a409f889a10bc089809f08ee21b4405886b222a18244a98163163218a408a81ff10820bea0b1c01f0b6a210458a4113889a382a04fc609085e012c04f880b223206f46c88e410f1602ec16481590e661b8c40e8ab8813f012c22684690226077440a886d02aa065458a83d502c607fc100818701ee05ac94b8d7f02b2470404f416b916e065c57641638c562c3a0aac5c3003d044e304842f003e1eec57d8d970096058c199816b102a21b46f8819515da0f541ad8599163218a4089939102aa47040be8b1482d7058c199801f0c121eec57d8d97009610bc4059119037a1e2c86682c9162a2ae42da867516320f5431480b082c7007c30487bb15f6365c226842f12a6210423b8b1510d621b42da911510162c6438b86290ff5055670d804b003e1eec57d8d7f089a3a3c0ac83d507b64704576413b82a2417408491c51ec218bc0e985c30275054682e8109255206743c78f610052471413f855f0576117c10f85c300b214940a882471d6905468da825282771934094d2a9033a417423381d7025219f43f3412983ae11ec3958eb08237193c80f4115889a23f2088c159035903be4bb8be281af2d048588b74800b12b4002800f1631001621a8005023607cc2ef9122800b417400281b90222035c065848d01de0452002c459086a07b40f985df1b6647a408481730009046e06b80cb02e1045622c843503aa468422c84350bbe08447d1410f80720314109800a81a312d42588380815b011483180e8812b133c087404b95ba025465680d1015a012a04acadd1e6e012a003c007012903ee00380fa821f001c2ac410d800e3762083c007232503e60038a6a81d7001c6b740e9800e357a073c0071aa103960038d6881a7001c69f40d1800e334c9fc8013000e2b7466980d1195a170c0038cd719a618442998c15199629ec39c860112360b9404e80d3199e051c89d8c9f02b20fac124891881a7001c2de8cd281a32b740038cad19a602b62de805881533a4488f409388ca224a040c6270ae2129c2cf40579dc63f7c7f780570062131405484c50d1e1ac402b80311c42387c049811f2422096489281072436113c313808105e21f741529189237e128411c857104e610941ab88668127131402b803123a101fe98e800701f60af2032c191222a214c0324059800e01fc02c809301f633345c28d7107ba452c4908875032a22145f9931d1915024e02c807f056a02b4049940d0abe15842e18d4d1aca124c69d4093970e333c6b986631c16084c5fa4059800e01fc04680fb01aa001c07d804b01a20164072800710921824705821301250166003884907ba396c20f8b8d165a2d643be873b0dc20d5c02c8e4710a9034600380fb009603441ee80c501a62fec1098629089a107c0ca85ef10d6061c88a871701ee) (q (ReplayFast.packedGroup 6 0x1c631789dc80df4fbc05d406589d6027c0224049892601160228d09009201862de80068093001c024922d020201843de806506ce170c384879120810126032800719ca170c4e6875527260d9c3c883d900922db469d811927ca34e2032c007280632d2030c7bb000d01260228d0927f2001a022c005000e16f400385c3013100e6a0680068023170c0034009a0ba04243178009238a1844104845f0251003e8d980170032269a005c0c10095001e002800700de002c0258061009201140328e2d007211440078469002203140878e0a802303ec23487bf0016012c02280651c5a00e4007800707aa0184024824b0022022407281b3035a111c015400b808a01942328631001e03ec00383d507de002c3df87b10eaa36b400383ef00160d9c02280651c5a00e4074862b001e0f5407280b106420312032c0fb000e018402480eb00ca0fbc005807300e1019600380eb00ca01be1f9800a80cb11a40404045808a001c03280610092003c07d800707aa1cec1f9800b01aa00e40e8806f011203a405180d3018901be22780cd110901961f8804a800f01940028007068e0112003c061009201bc0058449000a0194003807f0072074405680c50876026c04540ad800a0194037834d01120184024800b07b6084c14c80e880e70f6c287801480df01941a8800480cb01bc00280fb00ca002c03080490f7e26e2032c065009601840568467263a18d4954905d00e604247318028815b003c05680c50c120194025806f0016108c03080490892043c0688df10a6a369c43682c90cea0222068c06f001601841ed8048815b019402580fb00de002c0ee880502ae03ac00f803880cb01bc005800f08461df4030804908920d5c1eb80d1018a034c04480ad122a246c490884f10ea0484442804508ca4c7401c81d110be0a8c15b80650e7e03ac2dc80e481a7003c030804901ba39d421f81ed02220392068c00b06ce003c0ee860900b2471401c810f1b2d01be030804908b64b24996806f018a10bc00291110096452c39d83d91236213c3e993df0462027415040ad801e4f3491d802b074e0392030c00501f2003c07180c507d602b422a8061008a039c02580070e7612242408407081616648a580eb122a246c88a82e5146e03942e280d3013a034407481030972129c0c392d3079a14440e582650f463e2408280b70b15039e056845505d5038e4c180ad81f602b400587bf01c600e4109801f01ed038e005941f01d600540ee8371015a002c02c941f021d02b600280e7018a02b4491803901c6012c1f5800f01f6002c3df83dd00220b2a073c00f124600e4056800b089a038c705804a815b038c0258005001e0fac22a8007265a0314491803900c202b48a540e3800a003c1f58653018a1824491803906e603ac31480e300161134211835b06ce004c2be81991c821ccc0858541008a022409a80e881c70d6c00783eb01c610c449186530072039c06240f9924600e207bc8b701d502b648a91150159039e20a88150159038e1a488a100c1030639d80fc80c30fa41a4845701820184007875514b24cb402580c50e764f92030c34907aa018424440c38c1e03ea060c3e908ba4fb4203825f079502fe35587e280af015c80340bd852a0a0c84140bba172131478840b588960a9416688848157183c3cf409f9426027a053c44d0846084c4d4409f8af2133c2608f188133004c69d40918a5a45342d9408d80b21fda045c00f0efa03ec0158faf02ea0ecc05d810d01120a949e6842d05a100de2de802f96ce00545c3402b81ce00bc0028d130056004c01b402f81ce00bca01804a810301640ee8014805f0d9c0178d13020e3b5c002402f81ce00140178015006f16f46a6402f88d2077402c85bd01cd00ae2e180e6802b004c00a802b018a082401c402b8b86004a00ac0130b860052009c02b010211340fb801308d2031407d80e5021e01bc1d482271d1e21046bf804900960f540ac810b2382011419a808880570204009859508d218b4045808d0056084c04883a9005e1edc116865108c211946758cf101c63192017c02f0102004c01580910c060ea4210821308d21654046808b097e18a422681d1013e1df48718d7f122a247c04c815f02b6445411287d701821c440ff81bd1d2200dc25a84a70235027e649810b1a0500be0408629011600ac048809f005e10848718915222a13942498d44813f180c2108213089a157c04c90cd1ac616b423b80a706b102662108213089a245448f8921222a1f5c43a871122da11dc07b80b481230204009802b0842084c2348595011a0d9c0458629089a02446b68609016206644e983d51c8233dc399835b021615046438c4b0a4e3552048c62d0f6e08b43288465190e35240718d5481170204314844d00261654234808d0056084c21085c71a6e0ea4672846107ca08b46a090e31afe24540ac91150b810206040808b0b2a18bc7b0846903a64174084864d02a204a2040c01301162fbc31680811792051c5fe87b70b8e194404f4081965e10842348595011a11841168bfd21c6245448d88b305ca06d40ac8091030e171c5ec808117d502461f29190811711a4045401388d20244045809108d2171c009813b17dd004ea0880130ae250440258469013204ec04fcbd909262f8a04cc45f22e605e45fe409183ba00aa045c0fb00e3) (ReplayFast.packedGroup 6 0x401287c9013e027404a867b1e123bd4161803f1e8a032441182f311da237494e8f1c804b1a44365865d0a9600043e4809d003d008e3db92a0803f027c0618f1a8013002400f93f91a462fd40638d730c2214cc62780010046009401581b3029602742e38068804b00042af80df22e607140a0402387ba18442998c4f0002323419a80b5096e1b8c015855f01be03da00bc0ad0186435a009c0ad1fa100060118007000218342af940d0b8616f40148351069a004c5ea8d1f185e34a4216808f14f60104276891502b222cc8b98daf005e33840b08523002e012a011c0070002157ca0685c30b7a00a41a883331a462fd46b28d73089a2104300821300ce00dc00fd4110095005e09783e500f1003e04f80c31e45003607290d9015a3caa000c001000e02741f5800d2822003c00b806504fa171c3168fc508c2008c1ef4017801e001c2e185c7013a0d34099812d0c9e192c0128017003e03fa012c0070c96193c3238133001e170c2e3809d0b7a06a40dd819f00863ffc0ed802480870d3400380ff23160264087807f0db2054a00bc3eb000e02740e5801704ce099444e80ff231601fc36c86db0171005e1a6829d0716026407f400f800e171c04e85bd07d612c400790490a5a0f3a007c34d001d003600080070c5a00343d583b50b8602742de83eb068e005c02c81d50c2202840e5804302d203e200bc0070b8e000400683b50ec618b43d585c3013a16f41a380170c96024498588dd0112041403e4017800e171c2e1809d281a005a006c007013a16f43db800d0b8e170c3278016801b001c2e38007000201642e1861103aa118431683eb013a003413e83df06c6197c05081cb079205a4203857b0faa17cc06584fe814306ec24f8918801b001c02c85c30c2218b404e834d0c9e0034032409ba1d2030c798409781820314793401f821e025a000c01f0002001c2de85c306a201dc5b3835107e2043203bc3f100b1007e00081c70392001c2e185c70052504448c93eb02661c24148831100ee007c05090ef21f6026c79a401f800e171c2de8001038e4faca0881c9123204cc2e180170c2211e420d81dd07aa0d34199844d08e621b488c802b003e26146b94077800e171c2de8001038e4faca0881c9123204cc2e1801703ba00a41a680ef0056007c03b8c4e801f46cc4b780d08003001c2e38061001e000200bc709069a1c141a881050fee005a007c00f00af0244003400f800e02742e1834d0c9e003a000c061013a0d1c003834d0b8600043078027021e015c032809794b61b3202bc60f0c8e015c202840b0a89015e307810f0f3a4eac16a93cf0e861dac2d940278f6e001a000c0270052001c030809d0b860d34199810900ca0a1c13e80e301fe19240548113020a03bc06b80590206025c000844d072611dc02b815910da0444053880b074a259c6764113813a01940548351050e0d3438281190f6a46540468112823302740328347022b2374902411381ca43ba084c027000e027432780ff869a1c14014807d020a025c77780ad203d01f679c80ad21c9009e003834703aa184401381330c8e193c3ea84050a89009e00394110052018404e85c300ca0a1c13e80e3281a02a401381bb0226021408581090d1e028403e81d106ea3f3473c8f11217203fc8414027800e0194a0680a9069a43f4089808501aa009c0a58105111e1cdc1eb90c48227002c072411180520d34199810501de035c0818097089a11dc435886d222a202c71c81fe80031c1400080970149043e334865d1ce6022200bcf35018643ba007c6490c9a003600691b312de12d400b81390cd2199c07981d5001d042e01f808480fb13dc11c881f104e047c944807d1db63c0c78b88d91e21042674d8fd51e56436474c80ff211d039606180e4812f03bc10980d68053471404b812506a24c7408580070c5e448c04e827f0b8604e4086810907e222747ff8029039504360ee80590292012a085c007001247141a8802e820f189c259410586a20d34043cc2f010e00aa081c421083e2d0203ad0d500ea3f4a080d0a3015a3c3207ecf2f015a437207cc72b285103de472813c81d7101496b40e9a22210c42069195071a05f405440e7813e3c8206ad0db015a3cb2059c0b301a9039678f809f1e55038e415916080d30fac12f806881ab145c27f408181022a7a05dc64f000d02c606e80bb20aa038c04280b101363bcc82881c907a2413a05dc0d520a202ec77984e901c6027c04240e381c6001a05dc00701760214071c64f20b502ee06a9051017603762e3800681ab137406a852d20b1035692a8ef320de3efc26e80d50502411401982d881ab49bc14b40d3a4a225bc09f40d19f4a04e2020c04121c50336217842d1681031e01683c10dad011626a8044818b134402240c3899e0112060c4cd008902fe24a80448177132402240b1898e0112056c4c50089028e2618044813f1304022409b89a6011204ac03301290166234805880b7016c05f407f80fe238204cc16b000d022e0258981185d02263ce812b0f2d020657a8213150d00b604e80fb018611049d380fb0102157c061834d0882193c323879d0dc61bcc0018089005a17ca044c14d09fe02dc09b402d81f6020432780c308821e741a685890e4e00b435380c70fe50206a0680fa80df01bc022407f8c1e001a039c4a70089)))) (q (q (ReplayFast.packedGroup 6 0x18c40f8843023e017487b404585e62374876404385fe430a020c02500161b2c0204021804a002c365800700420106141926f01f900860058009004a1b2c010403ba102019c1498f02806700fc10281a30e2a42a416190ee80630214085800d0e2a00be85c8023815a3c42010c695010a1a4c33d9093219200fc11c881f023e010c01088dd05e6086c29690dc8043020c07a90f7023a016c7c9400b800a0274003864f00161b2c348926f00fa00142af802b0c9e002c13e800909121b2c349869124de1a5408080210a26008c78a8eff1dde11bc1ba802e8047011405681271eb5002e00486cb0cba0b04000856b0c9e197400486cb058200042b585670c1a1a543488693001641d4011802100663c8c78a8eff1e0e00fc38a881f023e236410d80311dbd00ce01d8033015a015485f906b25461c52005c0090d961a543498041001600860108f3e8017002c022c033015a3e2c85f906b0e2a20840c9400b9e463c5477f8ec91e0e00fc38a80690015010632e80090d960b04000856b0a5a010a01dd08b015a3c1a018c2f30fe1008e05b80af0a51008605690e680173c5479e8f3f1dfe016c01f911c8013002c00486cb26461a4401182810d2a1a4c7e49095209600ec0e38fa880171b2c34986910d2a0a5400480232646002c33d80310066008403b8fd8804319ec36586930d221a5414a800900464c8c005804b008e00c40198021094621e408f853b0d5e01d2010c6cb0d22002401193230b0a00840e38f9a8043161433d86cb0d261a4434a82950012008c991800b0062008402081c71f4d008640f811f004201d2020c0330cf61e9a018cef91dba3cd401f852d014a00844169189237e1e9c25140238096011c02080510062010401980090096012414086950d96001c3278023209a46a446e907c8083012414a869500821b1c00484a50d9600940228891121a41bc0258049052a0f547a2881f023e001c32780531dbe00843bc404780e200cc024800926820a0434886cb008e3e048378f6b00ef0b6403ac52d0149011e0388033009200249a0804b05021a540238f791e8a41bc41388251ecd011e0388033009646a400486cb264601c4024934100961a5434886930a5a011c46e8f7f1eda3e6416181aa80e30124004934100960a5434a86910d263b0c7628ec71e8a209c440800b0d16071c7604031806201c2034c81f023e0172004c04905021b2c00480ad00d2001c327908a80d3002436580ad0092012c34a86910176015401992a320d63d148724053852a0a04024864f1e0d0106003864f1dfd00260e3804b05020a5434a86910d261b2c029803d0012010478f8f051e6a47c491a881f023e086c45f82f311ba3cea029cecf1d9a3b2c7698063007e47c440f811f043622fc17988dd1da9002602985850092012c14a86950d221b2c77a8f1b06f20b0c004823a80a7161401e804b05020a5434a867b0016128c43c8883023e1f3c03d8ef100c6086c45f82f311ba3bea004c5010012159a024c04b05020a5401286950d221b2c042810b00a600dc8f8881f023e01243658025052a012c34a8085038e014c349800d02161a4401b91f1104e22040568fb100161a2a029c4a5038e1a5401280850d221a4c365865d00a643bc03a803b1f65014e012828120de01a40298695021602140258071a54647c2029c05500a63f1a034c1c70d2a009414a808500961a443498f271e563b4416183790b0a08ec005c00b000d019e056908480933c5c781804900bb086c17988dc80970a4414a80250d2a1a4c36580b1009642a402c906f1f9600ec0e38faa8077161401d404b8d221a4c365804b240614b42d4804711ba0174327856b01f611f202ec6cb0d261a44025804711ba14b44db9202808f480c2d4852d26820a04148802301d6011c23287b107e61efa025c291052a1b2c003864f0201011e07d80470ad9008e327852d0125002e004850105020a4414a80250d2a1a443658567010a008c15a81670696081440f811f0016019c025804911ba119402e843f01d603b4038924a8097197c32e804a80cf197c32e8f0b015a427c025d2032362491c880400b8d96009414a82910012008c055834b0a02159c32e86110c1603b48d880590d96140400485670d260a5432e8291069603b48d8800d0d2a009404282b5040a207c08f82810d22012446e805d0872002a024c0491e2e3c0c9938f28809302b400b94472109008e34a85010ace012434886930cba012c011850113a9016678580ad213d012e01b9203236216d46f080f1156d00de86a80ad1e4d005677380ad202900260038f3707d600dc3658295004a1a44349865d0cc2012c030876b000e008c00380930012348c670875b0c9e0352004d31d000e0f5400a800917ea2e1c6b985dd0426019a00ac01503ba01da025c0370d261b2c14a80490096003400386910046170c02c40678a6a144c192405987e2002a025c0070a02193c46e82950d221b2c03e80070d221a4c95086950c5a1ecc3d68383105616d41db40438b66024c46e4041a0d202b477e40378d96197403084b4804b1a5434886930d9619742a5802500560014000850b013e143405f87c900024284833801f21c23d6414a82830246406485d90891f0e11bc38a82fd1e9a208a017c2c30115009601280048053362c00340258a96140434a86cb0cba) (q (ReplayFast.packedGroup 5 0x75c01180bb090e1e7402e80d901ae03bc11b808680bb004400085f30816105c0ed81d5004603cc17480bb0f3a102c00084110176121c030823d03aa02343848ebc80b702b4799405581a60192016c005005a015405d809d00c9015605d8061096a00e411a402d805a0092029c001057e0c0409f40378d6e0092003c037000d012e7f08006809316cc003404789b2001a022cf37000d010e32380068083192c003402d9ce600b411a4031800e18b4232803080371af48d8800100d6006a01fc00101a500d604f8ed880130fac004803b006a1b3201dc00922c100de01b800f21b900de3238f23018a437c019c031001211948b081150f5900c600483de803f007c01b402f8d66009600486cc8047157c0034021800e193c87f40158ac2001a005c0010281002634a80250016021434986cb004649bc141800d001200bc1ba8691006e09f402c82c30042001c3dd808b08de005200bc0171e51008e0108695004a002c04280090d221a4c365865d00464304877908d007e1c5440f811f006209bc83a8f271f1a4b1c02a87a1014900c6004802500161a4401190c10d2643bc34a8085007e1c5440f811f211a1b2c01b90d50526018c10d804b117e0112011c0210016002401286950d261b2c020803311ba1e841798043004600c401d4023a13242e414980228063011c02482930062035440f83a30d5e095a024c76f2155011e85482930019010e01988dd05e600843d08695004a002c04280090d261b2c32e867b04de41d490191b12646042c2ca804f008e010c4168831106646fc4629289047201248628fcd218e1abc39083ab0ebd010e12a82590d5e431c1d08fd68067010434a80250016021400486930d96197433d803304de41d4991810b00a6010c02a8f831f1e29847b44043a106423c296804280ab016c79490c3258e14b487a4053905a46fc11c883325120124862908321863e0c7e686d10616017c29690c680930dd479581931f2100ce34a8025010a002434886930d96012441691bf00620a4c019404980120094365804b05260144024802e80a3019c781404980a23c5c86b8055258e1aac12d80d5266a0e640248fd080a3018c46c912524860e6406a882b0b5e02b476d404ba132420484f806311b244949218fcb073242ac024c5af1055011e841908f00871dbc84840418d261a44012800900161a540428333058600cc4118847103e047c32e86cb052e09bc01080410672252499e80430179010646e87a105e60cdc020908308de3fc2020c21b21b642e43b790d880431a54012800b010a002434886930d961974010800100820a5c13790f3212642b486e80330586) (ReplayFast.packedGroup 4 0x7a005c0dd0006018400080d300060274005802d0a020374061809f001e003400d8ecf007a1a2c2c2887f1002010c0e08ed9028a05941b38379022e3bd2021cecf0002000c09f800b0a02072c787806d04ba050c10f401b8006037404e800f001a030c04f81c71e1e000c032869122c21dbc00d400f813a0374001802d0016038400891b5001d00b606e802d0182030c0308003013a3ccc029800e80830004001806101ba015406e8003000204fc9a880dd013e00bc00f86870186142c78e80030016007c000803b004a00ac00d869d0d72507499880db1e020034a0b82230e4200542c84039813e030c7844021800600e200fc021003e000c0024021806e010405d8f39018a0082020c037012e026a014c003007d007606a801b8186039a00cc69500c900567848f1b05863bd2001c019002a02ec001809d005e001a001c003002a006a00cc003002a000400c80610039006605d801500320274003401980ba1ad405d80488007010c02080030166199c0148018806740cc0628eee8033000c05d80b30cce04c400a805d000d000e0018015017600ca001c0030262005405d80190cd200a4003401980c2004405d8131002a15ec00c91b3000f001c051805a80bb0054012402380e6001a001c0010be6000c37180010be6000c20581d50822))) (q (ReplayFast.packedGroup 3 0x4aa400a401f8036019406e8061007e001200ac0bb002a01340308b190102015c011401b813a001200cc03b005e012200ac0450009001e06e8006802700540098eda802b030c01a400f837e1f2c032400b8022002c00781c907e20102007c0030016006c02584ed0a4a033c998921d001e037403080110052030c04f8001013a007c03280391dca0104787802f06ce11bc78e86d10032005402380e880331b447728f0f08de1a1c0018065003209dc78082230d560bfc401833b009e211444e88eb11ae010c375871f001a1e0c3a540159b42367477a801504761bb46168c29019a041a00dc02b001f0374005850b013a) (q (ReplayFast.packedGroup 2 0xdc054801d00de1dbc00640078002037400180bb001d000e00480030036001a004c0dd0031000e00080dd0f95000600180dd004a1ae401b803b005e002400d8011003200c401380bb1d220014000800b00b2004c00e8051001a005c1d582ff18be1ce463340038036037400f80bb0066007c001801b01ba) (ReplayFast.packedGroup 0 0x2008400240018002037400180bb0036070400880070076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40864 : (runProg 6 (evenMask 217) (s40864,get4 s40864 0) p40864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h34 h56 h60 h64 h76 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7431 u80 80),(R u1 Z3 1)⟩,⟨Z748,(R (R Z4456 u56 56) u120 120),Z748,Z748⟩,⟨(R u29 Z1477 29),Z5422,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3639,Z7570,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1024 84),(R Z4757 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6526,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z318,Z3854,Z7844,Z318⟩,⟨Z1157,(R (R Z4860 u8 8) u103 103),Z1157,Z1157⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z6809,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z503,Z4184,Z503,Z503⟩,⟨Z1342,(R (R Z5174 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2146,Z5923,Z2146,Z2146⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7102,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7462 u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4528,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5448,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R Z6307 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3688,Z7655,(R u84 Z186 84)⟩,⟨(R u84 Z1041 84),(R Z4777 u8 8),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5596,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2577 49),Z6658,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3879,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1191,Z5058,Z1191,Z1191⟩,⟨(R Z1971 u98 98),Z5736,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2895 49),Z6854,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4240 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1368,Z5223,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z5995,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3242 127),(R Z7200 u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z7487 u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),(R Z4592 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1535 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2459 u64 64),Z6370,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z264,Z3738,Z7707,Z264⟩,⟨Z1107,(R Z4815 u8 8),Z1107,Z1107⟩,⟨(R u34 Z1819 34),(R Z5626 u103 103),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2615 113),Z6731,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4010 u8 8),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,(R (R Z5098 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1995,(R (R Z5784 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2978,(R Z6935 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4340 u103 103),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1401,(R Z5250 u103 103),Z1401,Z1401⟩,⟨(R u108 Z2279 108),Z6066,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,Z7517,(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4668,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5526,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2508 113),(R Z6446 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3794,Z7788,Z289⟩,⟨Z1139,(R Z4838 u8 8),Z1139,Z1139⟩,⟨Z1854,(R (R Z5659 u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2731 u125 125),(R Z6779 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,⟨(R u93 Z1292 93),(R Z5140 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2074,(R Z5830 u103 103),Z2074,Z2074⟩,⟨(R u127 Z3037 127),Z7029,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z693,Z4402,Z693,Z693⟩,⟨Z1440,Z5279,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6138,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R Z7402 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7436 u80 80),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6258,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z172 76),Z3645,Z7600,(R u76 Z172 76)⟩,⟨(R u84 Z1029 84),(R Z4761 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1657 u80 80),Z5570,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),Z6582,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3860,Z328,Z328⟩,⟨Z1165,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1165,Z1165⟩,⟨(R u34 Z1935 34),(R (R Z5713 u56 56) u120 120),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R Z2786 u120 120),Z6820,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z524,Z4200,Z524,Z524⟩,⟨Z1351,Z5181,Z1351,Z1351⟩,⟨(R u108 Z2165 108),Z5947,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3181 u64 64),Z7142,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z7466 u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5456 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),(R Z6330 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3696,Z7664,(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),(R Z4799 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1783,Z5602,Z1783,Z1783⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z385,(R Z3982 u8 8),Z385,Z385⟩,⟨Z1196,(R Z5065 u103 103),Z1196,Z1196⟩,⟨(R Z1975 u98 98),(R (R Z5748 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2928 113),Z6859,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4316,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1377,Z5228,Z1377,Z1377⟩,⟨(R u108 Z2220 108),Z6014,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3246 127),Z7222,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,Z7493,(R u65 Z67 65)⟩,⟨Z927,(R (R Z4606 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1554 29),Z5488,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2467 108),Z6386,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,(R Z7711 u64 64),(R Z270 u8 8)⟩,⟨Z1111,(R Z4819 u8 8),Z1111,Z1111⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6747 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4016 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,Z5106,Z1235,Z1235⟩,⟨Z2001,(R (R Z5798 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2991,(R Z6943 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4356 u56 56) u120 120),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1407,(R (R Z5254 u56 56) u120 120),Z1407,Z1407⟩,⟨(R (R u108 Z2289 108) u124 124),Z6086,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3321,Z7327,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7536,(R u65 Z117 65)⟩,⟨(R u84 Z972 84),Z4688,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6470,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3810,Z7803,Z293⟩,⟨Z1143,(R Z4842 u8 8),Z1143,Z1143⟩,⟨(R u108 Z1864 108),Z5674,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,(R Z6787 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z486 76),Z4140,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1309,Z5146,Z1309,Z1309⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5843 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3044 127),Z7060,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z714,(R (R Z4408 u56 56) u120 120),Z714,Z714⟩,⟨(R u76 Z1445 76),(R Z5286 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2319 109),Z6162,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3365,(R Z7409 u80 80),Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7442 u80 80),(R u65 Z21 65)⟩,⟨Z776,(R (R Z4497 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1491 93),Z5436,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6278,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3656,Z7610,(R u84 Z177 84)⟩,⟨(R u84 Z1033 84),(R Z4769 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6598 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1172,(R (R Z4881 u8 8) u103 103),Z1172,Z1172⟩,⟨(R u34 Z1942 34),Z5719,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6831,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z531,Z4212,Z531,Z531⟩,⟨Z1356,Z5210,Z1356,Z1356⟩,⟨(R u108 Z2178 108),Z5966,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3196,Z7149,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R Z7477 u80 80),(R u1 Z38 1)⟩,⟨Z883,Z4548,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5462,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6342 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,Z7680,(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),(R Z4803 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1789 u33 33),Z5608,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2591 49),Z6683,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z392,(R Z3992 u8 8),Z392,Z392⟩,⟨Z1200,Z5071,Z1200,Z1200⟩,⟨Z1982,(R Z5762 u103 103),Z1982,Z1982⟩,⟨(R Z2942 u125 125),Z6869,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨Z1383,Z5235,Z1383,Z1383⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7257,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7503,(R u1 Z89 1)⟩,⟨Z953,(R Z4628 u103 103),Z953,Z953⟩,⟨(R u29 Z1565 29),Z5497,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z6406,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z281,Z3763,(R Z7731 u64 64),Z281⟩,⟨Z1120,(R Z4827 u8 8),Z1120,Z1120⟩,⟨(R u34 Z1834 34),Z5641,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2682 49),Z6756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1244 84),(R (R Z5123 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2035,(R (R Z5807 u56 56) u120 120),Z2035,Z2035⟩,⟨(R Z2996 u124 124),Z6974,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4374,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z5261,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z6102,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,Z7362,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7542,(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),Z4702,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,(R (R Z5538 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2516 113),Z6486,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3818,Z7810,Z297⟩,⟨Z1147,(R Z4849 u8 8),Z1147,Z1147⟩,⟨(R u45 Z1879 45),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,Z6793,Z2768,Z2768⟩⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,⟨Z1318,Z5158,Z1318,Z1318⟩,⟨(R u45 Z2084 45),Z5855,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3061 60),(R Z7070 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4428,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5296,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7415 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7456 u80 80),(R u65 Z25 65)⟩,⟨Z793,Z4508,Z793,Z793⟩,⟨(R (R u93 Z1499 93) u125 125),Z5443,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2363 109),(R Z6295 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3677,Z7635,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1037 84),(R Z4773 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 Z1729 34),(R Z5590 u103 103),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2555 113),Z6617,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3875,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1184,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1184,Z1184⟩,⟨Z1960,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1960,Z1960⟩,⟨(R u127 Z2828 127),Z6850,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4228,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1360,Z5215,Z1360,Z1360⟩,⟨Z2207,Z5982,Z2207,Z2207⟩,⟨(R Z3206 u125 125),Z7168,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3528,(R (R Z7482 u64 64) u80 80),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z907 u20 20),(R Z4560 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),Z5471,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2444,Z6354,Z2444,Z2444⟩⟩,⟨⟨Z244,Z3722,Z7697,Z244⟩,⟨Z1098,(R (R (R Z4809 u8 8) u56 56) u120 120),Z1098,Z1098⟩,⟨(R Z1814 u103 103),Z5618,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6698 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4001 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5094 u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1987,Z5772,Z1987,Z1987⟩,⟨(R u60 Z2958 60),(R Z6877 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4330,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,Z5240,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6046,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3294 127),(R Z7301 u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,Z7510,(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4656,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z285,Z3769,Z7773,Z285⟩,⟨Z1133,(R Z4831 u8 8),Z1133,Z1133⟩,⟨Z1850,Z5653,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6770,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R Z4042 u8 8),Z459,Z459⟩,⟨(R u29 Z1260 29),Z5133,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5823 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z3007 60),Z7004,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1417 60),(R (R Z5273 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z6118,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,Z7389,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7558,Z139⟩,⟨(R u84 Z1020 84),(R Z4753 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1631 u64 64),Z5552,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2521 113),Z6503,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z3830,(R Z7816 u64 64),Z314⟩,⟨Z1152,(R Z4854 u8 8),Z1152,Z1152⟩,⟨(R Z1894 u33 33),Z5691,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2778,Z6801,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z499 76),Z4172,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1327,(R Z5165 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5879,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7082,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z729,Z4446,Z729,Z729⟩,⟨(R u29 Z1471 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z6214,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R Z7423 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7432 u80 80),(R u1 Z5 1)⟩,⟨Z750,Z4462,Z750,Z750⟩,⟨(R u29 Z1483 29),Z5426,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z6242,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3641,Z7580,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1025 84),(R Z4758 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1654,Z5566,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z6530 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z3855,Z7846,Z320⟩,⟨Z1158,(R (R (R Z4864 u8 8) u56 56) u120 120),Z1158,Z1158⟩,⟨(R u34 Z1925 34),(R (R Z5703 u56 56) u120 120),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2783 u120 120),Z6810,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z505,Z4194,Z505,Z505⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R u34 Z2154 34),Z5931,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3158,Z7120,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7463 u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4529,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),(R Z6314 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3689,(R Z7659 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1042,(R Z4779 u8 8),Z1042,Z1042⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5598,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2578 49),Z6662,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨(R Z1972 u98 98),(R (R Z5739 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2916,(R Z6855 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z543 76),Z4246,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z5998,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3243 127),Z7206,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R (R Z7488 u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z923 84),Z4596,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1536 93),Z5479,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6371,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z267,Z3739,Z7708,Z267⟩,⟨Z1108,(R Z4816 u8 8),Z1108,Z1108⟩,⟨(R u34 Z1821 34),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,(R Z4012 u8 8),Z406,Z406⟩,⟨Z1230,Z5100,Z1230,Z1230⟩,⟨Z1996,(R Z5789 u103 103),Z1996,Z1996⟩,⟨Z2979,(R Z6938 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z605 76),Z4344,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1402,Z5251,Z1402,Z1402⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6070,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3318,Z7312,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7531,(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z4676,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6450,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3799,Z7789,Z290⟩,⟨Z1140,(R Z4839 u8 8),Z1140,Z1140⟩,⟨(R u108 Z1861 108),Z5661,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2734,(R Z6782 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z481 u12 12),Z4134,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3038 127),(R Z7030 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z694,Z4404,Z694,Z694⟩,⟨(R u84 Z1441 84),(R (R Z5281 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),Z6146,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7403 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3452,(R Z7438 u80 80),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z772 u80 80),Z4478,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5433,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3647,(R Z7604 u64 64),(R u84 Z173 84)⟩,⟨(R u84 Z1030 84),(R Z4763 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1658 u80 80),Z5572,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6586,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z329,Z3861,Z329,Z329⟩,⟨Z1167,(R Z4874 u8 8),Z1167,Z1167⟩,⟨(R u34 Z1936 34),Z5715,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2787,Z6821,Z2787,Z2787⟩⟩,⟨⟨Z525,Z4202,Z525,Z525⟩,⟨Z1353,(R (R Z5183 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2166 108),Z5954,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3182 u64 64),(R Z7144 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7467 u64 64) u80 80),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2397 45),(R Z6334 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3707,Z7665,(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R Z4800 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u33 33),Z5603,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2588 49),Z6678,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,(R Z3984 u8 8),Z386,Z386⟩,⟨Z1197,Z5066,Z1197,Z1197⟩,⟨(R Z1976 u98 98),(R Z5753 u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2933 113),Z6860,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4317,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z6018,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3254 127),Z7230,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7496,(R u65 Z69 65)⟩,⟨Z928,(R (R Z4608 u56 56) u120 120),Z928,Z928⟩,⟨(R u29 Z1555 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2472 108),Z6390,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z275,Z3759,Z7724,Z275⟩,⟨Z1114,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1114,Z1114⟩,⟨Z1828,(R (R Z5634 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u84 Z2670 84),Z6750,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4018 u8 8) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1238 84),(R Z5107 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R Z2993 u124 124),(R Z6944 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4361,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1408,Z5256,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6090,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z7335,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7538 u64 64),(R u65 Z118 65)⟩,⟨Z979,(R (R Z4693 u56 56) u120 120),Z979,Z979⟩,⟨Z1617,Z5533,Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z6474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3811,(R Z7807 u64 64),Z294⟩,⟨Z1144,(R Z4844 u8 8),Z1144,Z1144⟩,⟨(R Z1867 u98 98),(R (R Z5676 u56 56) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2755 u56 56),(R Z6790 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z488 76),Z4144,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1311,Z5148,Z1311,Z1311⟩,⟨(R (R Z2081 u103 103) u120 120),Z5845,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),Z7063,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z715,Z4414,Z715,Z715⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2321 109),(R Z6166 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3366,(R (R Z7410 u64 64) u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7443 u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z780,(R (R Z4498 u56 56) u120 120),Z780,Z780⟩,⟨(R u93 Z1493 93),Z5437,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6282,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3668,(R Z7611 u64 64),(R u76 Z178 76)⟩,⟨(R u84 Z1034 84),(R Z4770 u8 8),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 Z1723 34),(R (R Z5582 u56 56) u120 120),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2550 113),Z6606,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨Z1180,(R Z4884 u8 8),Z1180,Z1180⟩,⟨(R u34 Z1943 34),(R (R Z5721 u56 56) u120 120),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2810 u56 56),Z6836,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z533 u12 12),Z4220,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨(R Z2187 u98 98),(R Z5970 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3198,(R Z7151 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3505,(R (R Z7478 u64 64) u80 80),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z904 u20 20),Z4553,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5464,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R Z6343 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R Z7681 u64 64),(R u65 Z227 65)⟩,⟨Z1091,(R Z4804 u8 8),Z1091,Z1091⟩,⟨Z1800,Z5610,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z6686 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z395,(R Z3994 u8 8),Z395,Z395⟩,⟨Z1201,Z5090,Z1201,Z1201⟩,⟨Z1983,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1983,Z1983⟩,⟨Z2946,(R Z6873 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z555,Z4324,Z555,Z555⟩,⟨Z1384,Z5236,Z1384,Z1384⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7267,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7504,(R u1 Z90 1)⟩,⟨Z954,(R Z4630 u103 103),Z954,Z954⟩,⟨(R u29 Z1567 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z282,Z3764,Z7770,Z282⟩,⟨Z1125,(R Z4828 u8 8),Z1125,Z1125⟩,⟨Z1837,(R (R Z5643 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2693 49),Z6759,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4033 u8 8) u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u120 120),Z5127,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2041,(R (R Z5812 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2998 u124 124),Z6979,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4378,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6106,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z7372,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7543,(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),(R (R Z4714 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1628 u64 64),Z5540,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),(R Z6490 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3821,(R Z7811 u64 64),Z298⟩,⟨Z1148,(R Z4850 u8 8),Z1148,Z1148⟩,⟨(R u45 Z1880 45),(R Z5685 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2769,Z6794,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z496 76),Z4156,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3067 60),(R Z7076 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4436,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5298,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6198,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3373,(R Z7419 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7458 u80 80),(R u65 Z26 65)⟩,⟨(R (R Z798 u8 8) u12 12),Z4520,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨Z1500,Z5445,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z6298 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3680,Z7638,(R u84 Z183 84)⟩,⟨(R u84 Z1038 84),(R Z4774 u8 8),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u34 Z1730 34),Z5591,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2557 113),Z6619,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3876,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1186,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1186,Z1186⟩,⟨Z1965,(R Z5730 u103 103),Z1965,Z1965⟩,⟨(R u127 Z2831 127),Z6851,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z537 u12 12),Z4234,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1363,Z5216,Z1363,Z1363⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R Z3207 u125 125),Z7183,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,(R Z7484 u80 80),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4576 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1532 93),(R Z5473 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2450,Z6358,Z2450,Z2450⟩⟩,⟨⟨Z247,Z3733,Z7700,Z247⟩,⟨Z1099,(R Z4811 u8 8),Z1099,Z1099⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6702,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z402,(R Z4002 u8 8),Z402,Z402⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5095,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1989,(R (R Z5775 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u60 Z2959 60),Z6878,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4332,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1394,(R (R Z5243 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z6050,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3300 127),(R Z7304 u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R Z7511 u64 64),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R (R Z4658 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5522,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6434,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z286,Z3773,Z7774,Z286⟩,⟨Z1136,(R Z4833 u8 8),Z1136,Z1136⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z6771,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,(R Z4044 u8 8),Z466,Z466⟩,⟨(R u93 Z1281 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2067,Z2067⟩,⟨(R u60 Z3009 60),(R Z7008 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1420 60),Z5275,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2307 45),Z6122,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7559,Z141⟩,⟨(R u84 Z1021 84),(R Z4754 u8 8),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1632 u64 64),(R (R Z5555 u56 56) u120 120),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2522,Z6510,Z2522,Z2522⟩⟩,⟨⟨Z315,Z3833,Z7834,Z315⟩,⟨Z1153,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1153,Z1153⟩,⟨(R u109 Z1905 109),(R (R Z5694 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z6802,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4173 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1329,(R Z5166 u103 103),Z1329,Z1329⟩,⟨Z2133,Z5883,Z2133,Z2133⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7086,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z732,Z4450,Z732,Z732⟩,⟨(R u29 Z1473 29),Z5305,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3390,(R Z7426 u80 80),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R (R Z7433 u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z767,Z4464,Z767,Z767⟩,⟨(R u93 Z1484 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6246,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3642,Z7597,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1027 84),(R Z4759 u8 8),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1655 u80 80),Z5567,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),Z6570,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3858,(R Z7847 u64 64),(R Z321 u8 8)⟩,⟨Z1160,(R (R Z4868 u8 8) u103 103),Z1160,Z1160⟩,⟨(R u34 Z1930 34),Z5710,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2784 u120 120),Z6815,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z510,Z4196,Z510,Z510⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨(R u34 Z2156 34),Z5935,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3179 u64 64),(R Z7127 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7464 u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4530,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5452,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R Z6318 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3690,Z7661,Z194⟩,⟨(R u29 Z1044 29),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6666,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z382,(R Z3978 u8 8),Z382,Z382⟩,⟨Z1194,Z5062,Z1194,Z1194⟩,⟨(R Z1973 u98 98),Z5741,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2921 113),Z6857,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4248,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1370,Z5226,Z1370,Z1370⟩,⟨(R u108 Z2217 108),Z6006,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3244 127),Z7207,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7489,(R u65 Z64 65)⟩,⟨(R u84 Z924 84),Z4602,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1552,(R Z5482 u103 103),Z1552,Z1552⟩,⟨(R (R Z2461 u44 44) u64 64),Z6378,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),Z3741,Z7709,(R Z268 u8 8)⟩,⟨Z1109,(R Z4817 u8 8),Z1109,Z1109⟩,⟨(R u34 Z1822 34),(R Z5630 u103 103),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2617 113),Z6743,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4013 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1232 84),Z5103,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1998,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1998,Z1998⟩,⟨Z2989,(R Z6940 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4346,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6078,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7533,(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R (R Z4677 u56 56) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5528 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2510 113),Z6458,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3800,(R Z7790 u64 64),Z291⟩,⟨Z1141,(R Z4840 u8 8),Z1141,Z1141⟩,⟨(R u108 Z1862 108),(R (R Z5668 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2743,(R Z6784 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z483 u12 12),Z4136,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨(R Z2078 u103 103),(R (R Z5839 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u127 Z3042 127),(R Z7035 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z695,(R (R Z4405 u56 56) u120 120),Z695,Z695⟩,⟨(R u76 Z1442 76),Z5283,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2317 109),Z6150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7406 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R Z7440 u80 80),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4494,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6270,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3649,Z7607,Z174⟩,⟨(R u84 Z1031 84),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6590,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨Z1169,(R (R Z4876 u8 8) u103 103),Z1169,Z1169⟩,⟨(R u34 Z1937 34),(R Z5717 u103 103),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2803,(R Z6828 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z528,Z4206,Z528,Z528⟩,⟨Z1354,Z5185,Z1354,Z1354⟩,⟨(R u108 Z2174 108),Z5958,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3183,Z7147,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7474 u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5458,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6338 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z218,Z3708,(R Z7666 u64 64),Z218⟩,⟨(R u93 Z1082 93),(R Z4801 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1787 u33 33),(R (R Z5604 u56 56) u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2589 49),Z6681,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z389,(R Z3989 u8 8),Z389,Z389⟩,⟨Z1198,Z5068,Z1198,Z1198⟩,⟨Z1980,(R (R Z5757 u56 56) u120 120),Z1980,Z1980⟩,⟨(R u113 Z2934 113),Z6861,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4318,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1381,(R (R Z5231 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2224 108),Z6022,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7240,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3564,(R Z7500 u64 64),(R Z87 u98 98)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨(R u29 Z1556 29),Z5492,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2473 108),Z6394,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z276,Z3760,Z7725,Z276⟩,⟨Z1117,(R Z4824 u8 8),Z1117,Z1117⟩,⟨(R u34 Z1830 34),Z5638,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6751,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u8 8) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1239 84),Z5109,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2031,(R (R Z5803 u56 56) u120 120),Z2031,Z2031⟩,⟨(R Z2994 u124 124),Z6951,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1409,Z5259,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6094,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z7345,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7540,(R u65 Z125 65)⟩,⟨Z980,(R (R Z4694 u56 56) u120 120),Z980,Z980⟩,⟨Z1620,(R Z5534 u103 103),Z1620,Z1620⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3813,Z7808,Z295⟩,⟨Z1145,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1145,Z1145⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨(R Z2756 u56 56),(R Z6791 u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4146,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1315,(R (R Z5153 u56 56) u120 120),Z1315,Z1315⟩,⟨(R Z2082 u120 120),(R (R Z5848 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3054 60),Z7064,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4422,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1450 84),(R Z5290 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),Z6178,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3368,(R Z7411 u80 80),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7453 u80 80),(R u65 Z23 65)⟩,⟨Z781,(R (R Z4500 u56 56) u120 120),Z781,Z781⟩,⟨(R u93 Z1494 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6286,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3672,Z7624,(R u84 Z179 84)⟩,⟨(R u84 Z1035 84),(R Z4771 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1725 34),Z5587,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2552 113),Z6610,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3873,Z343,Z343⟩,⟨Z1181,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1181,Z1181⟩,⟨Z1948,Z5723,Z1948,Z1948⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z6838 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4222 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3199,Z7164,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7480 u80 80),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4556,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1529 93),Z5467,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6346 u64 64) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,Z7685,(R u65 Z232 65)⟩,⟨Z1095,(R (R Z4805 u8 8) u103 103),Z1095,Z1095⟩,⟨(R Z1812 u103 103),(R (R Z5613 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z398,(R Z3996 u8 8),Z398,Z398⟩,⟨Z1203,Z5091,Z1203,Z1203⟩,⟨Z1984,(R Z5766 u103 103),Z1984,Z1984⟩,⟨(R u60 Z2947 60),Z6875,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨(R u108 Z2269 108),Z6038,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7285,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7506,(R u1 Z91 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),Z5501,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6418,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z283,Z3765,Z7771,Z283⟩,⟨Z1128,(R Z4829 u8 8),Z1128,Z1128⟩,⟨(R Z1843 u44 44),Z5645,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2705,Z6760,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4034 u8 8) u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2999,Z6987,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4384,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R (R Z5264 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R Z6110 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z7374,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7544,(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),(R (R Z4716 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1629 u64 64),(R (R Z5547 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2518 113),Z6498,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3823,Z7813,Z299⟩,⟨Z1149,(R (R Z4851 u8 8) u103 103),Z1149,Z1149⟩,⟨(R u45 Z1885 45),Z5687,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2770,Z6797,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z497 76),Z4164,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1322,(R (R Z5161 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7078 u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z722,Z4442,Z722,Z722⟩,⟨(R u29 Z1468 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6202,Z2329,Z2329⟩,⟨Z3375,(R Z7421 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3471,(R Z7459 u80 80),(R u65 Z27 65)⟩,⟨(R (R Z799 u8 8) u12 12),(R Z4521 u103 103),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u29 Z1501 29),(R Z5446 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),(R Z6302 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3682,(R Z7642 u64 64),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1039 84),(R Z4775 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5593,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2575,Z6622,Z2575,Z2575⟩⟩,⟨⟨(R Z350 u103 103),Z3877,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1187,(R Z4896 u8 8),Z1187,Z1187⟩,⟨Z1966,Z5732,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z6852,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4236,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1365,(R (R Z5218 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2210 u44 44),Z5993,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3208 u125 125),(R Z7196 u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3531,(R (R Z7485 u64 64) u80 80),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z920 84),Z4584,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1533 93),Z5474,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6366,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z255,Z3735,Z7702,Z255⟩,⟨Z1102,(R Z4813 u8 8),Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R (R Z5621 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6706 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4006 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5096,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1990,Z5777,Z1990,Z1990⟩,⟨(R u60 Z2962 60),(R Z6880 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4334,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6054,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3306,(R Z7305 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,Z7513,(R u1 Z101 1)⟩,⟨Z962,(R (R Z4660 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1590 93),(R Z5524 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3774,(R Z7775 u64 64),Z287⟩,⟨Z1137,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1137,Z1137⟩,⟨(R u108 Z1852 108),(R Z5655 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),Z6774,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z4122,Z469,Z469⟩,⟨(R u93 Z1286 93),Z5136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,(R Z5826 u103 103),Z2069,Z2069⟩,⟨Z3015,Z7011,Z3015,Z3015⟩⟩,⟨⟨Z671,(R Z4392 u103 103),Z671,Z671⟩,⟨(R u60 Z1426 60),(R Z5277 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R Z7396 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3635,(R Z7563 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1022 84),(R Z4755 u8 8),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1639,(R Z5560 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6514,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z316,Z3837,Z7835,Z316⟩,⟨Z1154,(R Z4857 u8 8),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6803,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4174 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1330,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1330,Z1330⟩,⟨Z2136,Z5899,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7087,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z746,Z4452,Z746,Z746⟩,⟨(R u29 Z1474 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6222,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3412,(R Z7428 u80 80),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R Z7435 u80 80),(R u1 Z9 1)⟩,⟨Z768,Z4469,Z768,Z768⟩,⟨(R u93 Z1485 93),Z5431,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6250,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3644,Z7599,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z4760 u8 8) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1656 u80 80),(R (R Z5568 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6578,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3859,(R Z7848 u64 64),(R Z323 u8 8)⟩,⟨Z1161,(R Z4869 u8 8),Z1161,Z1161⟩,⟨(R u34 Z1931 34),Z5711,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2785,(R Z6817 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨Z1349,(R (R Z5179 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5939,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3180 u64 64),Z7140,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7465 u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5455,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R Z6326 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,Z7662,(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z4782 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1770,Z5601,Z1770,Z1770⟩,⟨(R u49 Z2586 49),(R Z6670 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z383,(R Z3980 u8 8),Z383,Z383⟩,⟨Z1195,Z5064,Z1195,Z1195⟩,⟨Z1974,(R (R Z5743 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2927 113),Z6858,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4314,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1374,(R Z5227 u103 103),Z1374,Z1374⟩,⟨(R u108 Z2218 108),Z6010,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3245 127),Z7210,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7492,(R u65 Z66 65)⟩,⟨Z926,Z4604,Z926,Z926⟩,⟨Z1553,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2466 108),Z6382,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z269 u8 8),Z3756,Z7710,(R Z269 u8 8)⟩,⟨Z1110,(R (R Z4818 u8 8) u103 103),Z1110,Z1110⟩,⟨Z1824,Z5632,Z1824,Z1824⟩,⟨Z2628,Z6745,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),(R Z4014 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1233 84),Z5104,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1999,Z5796,Z1999,Z1999⟩,⟨Z2990,(R Z6941 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4354 u56 56) u120 120),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6082,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3320,Z7324,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7534,(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R (R Z4678 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5530,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2511 113),Z6462,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3801,(R Z7795 u64 64),Z292⟩,⟨Z1142,(R (R Z4841 u8 8) u103 103),Z1142,Z1142⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨Z2744,(R Z6785 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z485 u12 12),Z4138,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1307,(R (R Z5144 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R Z2079 u103 103) u120 120),Z5841,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),Z7055,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z696,(R (R Z4406 u56 56) u120 120),Z696,Z696⟩,⟨(R u84 Z1444 84),(R Z5285 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3361,(R Z7408 u80 80),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7441 u80 80),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4496,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5435 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6274,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3651,Z7609,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1032 84),(R Z4766 u8 8),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6594,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z332,Z3864,Z332,Z332⟩,⟨Z1170,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1170,Z1170⟩,⟨Z1940,Z5718,Z1940,Z1940⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨Z530,Z4210,Z530,Z530⟩,⟨Z1355,(R (R Z5188 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u108 Z2175 108),Z5962,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3195,Z7148,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7475 u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R Z6341 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7679,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R Z4802 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u33 33),Z5606,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2590 49),Z6682,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z391,(R Z3990 u8 8),Z391,Z391⟩,⟨Z1199,(R (R Z5069 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1981,(R Z5761 u103 103),Z1981,Z1981⟩,⟨(R u113 Z2939 113),(R Z6862 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,Z4320,Z550,Z550⟩,⟨Z1382,Z5233,Z1382,Z1382⟩,⟨(R u108 Z2225 108),(R Z6026 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7247 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7501,Z88⟩,⟨Z936,(R Z4624 u103 103),Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2478 108),Z6402,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z277,Z3762,(R Z7726 u64 64),Z277⟩,⟨Z1119,(R Z4826 u8 8),Z1119,Z1119⟩,⟨(R u34 Z1831 34),(R (R Z5639 u56 56) u120 120),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2681,Z6755,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),(R Z4030 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,(R (R Z5111 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2032,Z5805,Z2032,Z2032⟩,⟨(R Z2995 u124 124),Z6956,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4372,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,(R Z5260 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z6098 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R Z7352 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7541,(R u65 Z126 65)⟩,⟨Z988,(R (R Z4696 u56 56) u120 120),Z988,Z988⟩,⟨Z1623,Z5535,Z1623,Z1623⟩,⟨(R u113 Z2515 113),Z6482,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3816,Z7809,Z296⟩,⟨Z1146,(R Z4847 u8 8),Z1146,Z1146⟩,⟨(R u45 Z1873 45),(R Z5680 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2757 u56 56),(R (R Z6792 u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,⟨Z1316,(R Z5157 u103 103),Z1316,Z1316⟩,⟨Z2083,(R (R Z5853 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u60 Z3056 60),(R Z7069 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4426,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u76 Z1451 76),(R (R Z5294 u56 56) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3370,(R Z7412 u80 80),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7455 u80 80),(R u65 Z24 65)⟩,⟨Z787,Z4506,Z787,Z787⟩,⟨(R u93 Z1496 93),Z5441,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R Z6294 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z180,Z3675,Z7625,Z180⟩,⟨(R u84 Z1036 84),(R Z4772 u8 8),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1726 34),Z5588,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨Z1183,(R Z4887 u8 8),Z1183,Z1183⟩,⟨Z1954,(R Z5726 u103 103),Z1954,Z1954⟩,⟨(R (R Z2812 u56 56) u63 63),Z6848,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4224 u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1359,(R Z5214 u103 103),Z1359,Z1359⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R Z3205 u125 125),Z7165,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R Z7481 u80 80),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R Z4558 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6350,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z7686 u64 64),(R u65 Z233 65)⟩,⟨Z1096,(R Z4806 u8 8),Z1096,Z1096⟩,⟨(R Z1813 u103 103),Z5615,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z3998 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5093,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1985,(R (R Z5770 u56 56) u120 120),Z1985,Z1985⟩,⟨Z2956,Z6876,Z2956,Z2956⟩⟩,⟨⟨Z564,Z4328,Z564,Z564⟩,⟨Z1390,(R Z5239 u103 103),Z1390,Z1390⟩,⟨(R u108 Z2270 108),(R Z6042 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u127 Z3293 127),(R Z7286 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7509,(R u1 Z92 1)⟩,⟨(R Z958 u20 20),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6426,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z284,Z3767,Z7772,Z284⟩,⟨Z1131,(R (R Z4830 u8 8) u103 103),Z1131,Z1131⟩,⟨(R u108 Z1849 108),(R (R Z5648 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R (R (R Z4036 u8 8) u56 56) u120 120),Z455,Z455⟩,⟨(R u29 Z1255 29),(R Z5130 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5821 u103 103),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u60 Z3002 60),(R Z6991 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4386,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨(R u45 Z2304 45),Z6114,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,Z7375,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7545 u64 64),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R Z4751 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1630 u64 64),Z5549,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2519 113),Z6502,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3825,(R Z7814 u64 64),Z300⟩,⟨Z1151,(R Z4852 u8 8),Z1151,Z1151⟩,⟨(R u45 Z1886 45),(R (R Z5689 u56 56) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2777,Z6798,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z498 76),Z4170,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1323,Z5163,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5875,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7080 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,Z4444,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5301,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R (R Z7422 u64 64) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7460 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z802 u8 8) u12 12),Z4526,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u29 Z1502 29),Z5447,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6305 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u76 Z185 76),Z3684,Z7652,(R u76 Z185 76)⟩,⟨(R u84 Z1040 84),(R (R Z4776 u8 8) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5594 u56 56) u120 120),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3878,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1190,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1190,Z1190⟩,⟨Z1970,(R (R Z5734 u56 56) u120 120),Z1970,Z1970⟩,⟨Z2893,Z6853,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4238 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1366,Z5220,Z1366,Z1366⟩,⟨(R Z2211 u44 44),Z5994,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3209 u125 125),(R Z7197 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3536,(R Z7486 u80 80),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z921 84),(R Z4590 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1534 93),Z5475,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6369,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z257,Z3737,(R Z7704 u64 64),Z257⟩,⟨Z1106,(R Z4814 u8 8),Z1106,Z1106⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z6710 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4008 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1228 84),Z5097,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1994,(R (R Z5779 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2965,(R Z6882 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4336,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6058,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7308,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7514,(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z4666,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5525,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3793,(R Z7786 u64 64),Z288⟩,⟨Z1138,(R Z4836 u8 8),Z1138,Z1138⟩,⟨(R u108 Z1853 108),Z5658,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),(R Z6778 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,Z4124,Z477,Z477⟩,⟨(R u93 Z1287 93),Z5139,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2071,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2071,Z2071⟩,⟨(R Z3025 u63 63),(R Z7015 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z682,Z4401,Z682,Z682⟩,⟨(R (R Z1434 u12 12) u20 20),Z5278,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),Z6134,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z7400 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3637,(R Z7565 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1023 84),(R Z4756 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1641,(R Z5561 u103 103),Z1641,Z1641⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3841,(R Z7836 u64 64),Z317⟩,⟨Z1155,(R Z4859 u8 8),Z1155,Z1155⟩,⟨(R Z1920 u103 103),(R (R Z5698 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),(R Z6805 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z502,(R (R Z4176 u56 56) u120 120),Z502,Z502⟩,⟨Z1337,(R Z5170 u103 103),Z1337,Z1337⟩,⟨(R u34 Z2145 34),Z5903,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7091,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z747,(R (R Z4454 u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1476 29),Z5420,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),(R Z6234 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R Z7430 u80 80),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40864 ok40864)
